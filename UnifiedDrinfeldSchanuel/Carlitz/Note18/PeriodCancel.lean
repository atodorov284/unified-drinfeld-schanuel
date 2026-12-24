module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodAux
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Weights
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Translate

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Cancellation of early errors against the low period coefficients ([P, §5.3])

Three ingredients:

* the exponential matrix entries are `K_{W,r}(n) X_r^a b_r^b θ^{μ q^r}` (`matEntry_exp`);
* any `r`-independent combination of exponential rows is annihilated by the cofactor vector
  (`sum_cof_exp_comb`);
* a twisted fraction times `f(θ)^{q^r}` is an `r`-independent combination of the
  `θ^{μ q^r}` (`TwFrac.exists_mul_expand`).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem theta_pow_mul_u_pow (k : ℕ) : (theta : KInf F) ^ k * (u : KInf F) ^ k = 1 := by
  have hu : (u : KInf F) ≠ 0 := by
    intro hz
    have h := w_u (F := F)
    rw [hz, map_zero] at h
    exact exp_ne_zero h.symm
  rw [← mul_pow, theta, inv_mul_cancel₀ hu, one_pow]

/-- `polynomialMap(Ψ(θ^{q^r})) = ∑_μ polynomialMap(Ψ_μ) θ^{μ q^r}`. -/
theorem polynomialMap_twEval (r : ℕ) (Ψ : Polynomial (A F)) {T : ℕ} (hT : Ψ.natDegree ≤ T) :
    polynomialMap (twEval r Ψ) = ∑ μ ∈ Finset.range (T + 1),
      polynomialMap (Ψ.coeff μ) * periodCoeffMap r (X ^ μ) := by
  rw [twEval, eval_eq_sum_range' (Nat.lt_succ_of_le hT), map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [map_mul, periodCoeffMap_eq_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm (q F ^ r)]

/-- A twisted fraction times `f(θ)^{q^r}` is an `r`-independent combination of the
`θ^{μ q^r}`, `μ ≤ T + deg f`. -/
theorem TwFrac.exists_mul_expand {T H : ℕ} {v : ℕ → KInf F} (hv : TwFrac T H v) (f : A F) :
    ∃ κ : ℕ → KInf F, ∀ r, v r * periodCoeffMap r f =
      ∑ μ ∈ Finset.range (T + f.natDegree + 1), κ μ * periodCoeffMap r (X ^ μ) := by
  obtain ⟨Φ, b, hb, -, hΦd, -, hv⟩ := hv
  let Ψ := Φ * f.map (algebraMap F (A F))
  have hΨ : Ψ.natDegree ≤ T + f.natDegree := by
    refine (natDegree_mul_le).trans (Nat.add_le_add hΦd ?_)
    rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]
  refine ⟨fun μ => polynomialMap (Ψ.coeff μ) / polynomialMap b, fun r => ?_⟩
  have hf : periodCoeffMap r f = polynomialMap (twEval r (f.map (algebraMap F (A F)))) := by
    rw [periodCoeffMap_eq_pow, ← map_pow, twEval, pow_q_pow_eq_eval]
  rw [hv, hf, div_mul_eq_mul_div, ← map_mul, ← twEval_mul, polynomialMap_twEval r Ψ hΨ,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro μ _
  ring

/-- `TwFrac.exists_mul_expand` with a prescribed bound `deg f ≤ Lf`. -/
theorem TwFrac.exists_mul_expand_le {T H : ℕ} {v : ℕ → KInf F} (hv : TwFrac T H v) (f : A F)
    {Lf : ℕ} (hf : f.natDegree ≤ Lf) :
    ∃ κ : ℕ → KInf F, ∀ r, v r * periodCoeffMap r f =
      ∑ μ ∈ Finset.range (T + Lf + 1), κ μ * periodCoeffMap r (X ^ μ) := by
  obtain ⟨Φ, b, hb, -, hΦd, -, hv⟩ := hv
  let Ψ := Φ * f.map (algebraMap F (A F))
  have hΨ : Ψ.natDegree ≤ T + Lf := by
    refine (natDegree_mul_le).trans (Nat.add_le_add hΦd ?_)
    rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]
    exact hf
  refine ⟨fun μ => polynomialMap (Ψ.coeff μ) / polynomialMap b, fun r => ?_⟩
  have hf' : periodCoeffMap r f = polynomialMap (twEval r (f.map (algebraMap F (A F)))) := by
    rw [periodCoeffMap_eq_pow, ← map_pow, twEval, pow_q_pow_eq_eval]
  rw [hv, hf', div_mul_eq_mul_div, ← map_mul, ← twEval_mul, polynomialMap_twEval r Ψ hΨ,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro μ _
  ring

namespace KernelRel

variable (R : KernelRel F) (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The exponential matrix entries. -/
theorem matEntry_exp (n r : ℕ) (W : {W // W ∈ Γ}) (a : R.LowMono D) (b : Fin (B + 1))
    (μ : Fin (T + 1)) :
    R.matEntry L ν D g Γ B T n (Sum.inr ⟨W, a, b, μ⟩) r =
      polynomialMap (Kcan r n W.1) * R.mono a (R.approx r n) * prefixPow n r ^ (b : ℕ) *
        periodCoeffMap r (X ^ (μ : ℕ)) := by
  simp only [matEntry, BlockSystem.entry, rowBlock, id, normEntry]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, theta_pow_mul_u_pow, one_mul]

/-- `r`-independent combinations of exponential rows are annihilated. -/
theorem sum_cof_exp_comb (n : ℕ) (κ : R.ERow Γ D B T → KInf F)
    (Z : ℕ → KInf F) (hZ : ∀ r : Fin (R.dim L D Γ B T + 1),
      Z r.val = ∑ y, κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val) :
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r * Z r.val = 0 := by
  simp_rw [hZ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have h := R.sum_matEntry_mul_cof L ν D g Γ B T (Sum.inr y) (by simp) n
  calc ∑ r : Fin (R.dim L D Γ B T + 1),
        R.cof L ν D g Γ B T n r * (κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val)
      = κ y * ∑ r : Fin (R.dim L D Γ B T + 1),
          (R.matEntry L ν D g Γ B T n (Sum.inr y) r.val * R.cof L ν D g Γ B T n r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
    _ = 0 := by rw [h, mul_zero]

/-- (B) Evaluating the twisted polynomial in `S` at `S₀` is twisted evaluation at the
values `E_i(S₀)`. -/
theorem eval_eval₂_twistCoeff (r : ℕ) (E : Fin R.t → Polynomial (KInf F)) (S₀ : KInf F)
    (p : MvPolynomial (Fin R.t) (A F)) :
    (MvPolynomial.eval₂ (twistCoeff r) E p).eval S₀ = R.evalTw r (fun i => (E i).eval S₀) p := by
  change Polynomial.evalRingHom S₀ (MvPolynomial.eval₂ (twistCoeff r) E p) = _
  rw [MvPolynomial.hom_eval₂ (p := p) (f := twistCoeff r) (g := E)
    (φ := Polynomial.evalRingHom S₀), evalTw]
  congr 1
  refine RingHom.ext fun c => ?_
  simp [twistCoeff, twHom]

omit [Fintype F] in
/-- (C) A polynomial supported in `s` is the sum of its coefficients over `s`. -/
theorem eval_eq_sum_of_suppIn {s : Finset ℕ} {G : Polynomial (KInf F)} (hG : SuppIn s G)
    (S₀ : KInf F) : G.eval S₀ = ∑ W ∈ s, G.coeff W * S₀ ^ W := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_subset
  · intro W hW
    exact hG W (mem_support_iff.mp hW)
  · intro W _ hW
    rw [notMem_support_iff.mp hW, zero_mul]

/-- (D) Only exponent vectors of total degree `< D` carry nonzero translation coefficients,
so the translation sum is a sum over `LowMono D`. -/
theorem sum_transIdx_eq_sum_lowMono {D : ℕ} (p : MvPolynomial (Fin R.t) (A F))
    (hp : p.totalDegree ≤ D) (φ : (Fin R.t → ℕ) → MvPolynomial (Fin R.t) (A F) → KInf F)
    (hφ : ∀ f, φ f 0 = 0) :
    ∑ f ∈ R.transIdx p, φ f (R.transCoeff p f) =
      ∑ a : R.LowMono D, φ (fun i => (a.1 i : ℕ)) (R.transCoeff p fun i => (a.1 i : ℕ)) := by
  classical
  -- terms with `F_f = 0` vanish on both sides
  have hzero (f : Fin R.t → ℕ) (hf : f ∉ R.transIdx p) : R.transCoeff p f = 0 := by
    rw [transCoeff]
    apply Finset.sum_eq_zero
    intro m hm
    exfalso
    obtain ⟨hmem, hle, -⟩ := Finset.mem_filter.mp hm
    apply hf
    simp only [transIdx, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨m, hmem, fun i => Nat.lt_succ_of_le (hle i)⟩
  let e : R.LowMono D → (Fin R.t → ℕ) := fun a i => (a.1 i : ℕ)
  have he : Function.Injective e := by
    intro a a' h
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun h i)
  symm
  apply Finset.sum_bij_ne_zero (fun a _ _ => e a)
  · intro a _ ha
    by_contra hf
    exact ha (by rw [hzero _ hf, hφ])
  · intro a _ _ a' _ _ h
    exact he h
  · intro f hf hne
    have hF : R.transCoeff p f ≠ 0 := fun h => hne (by rw [h, hφ])
    have hlt := (R.sum_lt_of_transCoeff_ne_zero p f hF).trans_le hp
    have hfi (i : Fin R.t) : f i < D :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)) hlt
    refine ⟨⟨fun i => ⟨f i, hfi i⟩, by simpa using hlt⟩, Finset.mem_univ _, ?_, ?_⟩
    · simpa [e] using hne
    · rfl
  · intro a _ _
    rfl

omit [Field F] [Fintype F] in
theorem sum_fin_ite_mem {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (B : ℕ)
    (hs : ∀ b ∈ s, b ≤ B) (f : ℕ → M) :
    ∑ b : Fin (B + 1), (if (b : ℕ) ∈ s then f b else 0) = ∑ b ∈ s, f b := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun b => if b ∈ s then f b else 0), ← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hb
  exact Nat.lt_succ_of_le (hs b hb)

omit [Field F] [Fintype F] in
theorem sum_fin_ite_lt {M : Type*} [AddCommMonoid M] (K T : ℕ) (hK : K ≤ T + 1) (f : ℕ → M) :
    ∑ μ : Fin (T + 1), (if (μ : ℕ) < K then f μ else 0) = ∑ μ ∈ Finset.range K, f μ := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun μ => if μ < K then f μ else 0), ← Finset.sum_filter]
  congr 1
  ext μ
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

omit [Field F] [Fintype F] in
theorem sum_reorder5 {α β γ δ ε M : Type*} [AddCommMonoid M] (sb : Finset α) (sa : Finset β)
    (sW : Finset γ) (sμ : Finset δ) (sl : Finset ε) (f : α → β → γ → δ → ε → M) :
    ∑ b ∈ sb, ∑ a ∈ sa, ∑ W ∈ sW, ∑ μ ∈ sμ, ∑ l ∈ sl, f b a W μ l =
      ∑ W ∈ sW, ∑ a ∈ sa, ∑ b ∈ sb, ∑ μ ∈ sμ, ∑ l ∈ sl, f b a W μ l := by
  calc _ = ∑ a ∈ sa, ∑ b ∈ sb, ∑ W ∈ sW, ∑ μ ∈ sμ, ∑ l ∈ sl, f b a W μ l := Finset.sum_comm
    _ = ∑ a ∈ sa, ∑ W ∈ sW, ∑ b ∈ sb, ∑ μ ∈ sμ, ∑ l ∈ sl, f b a W μ l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The early error vector at `S = 1/D_n`. -/
def early (n g r : ℕ) (i : Fin R.t) : KInf F :=
  (errPoly (R.N i) R.Q n g r).eval (polynomialMap (Carlitz.D (Fq := F) n))⁻¹

/-- **Cancellation of the early errors against the low period coefficients**
([P, §5.3], second paragraph). Given the coefficient expansion of Lemma 3.2 for every
translation coefficient (`hkt`, supplied by `exists_expansion`), the cofactor vector
annihilates `C_r (P_b^{(r)}(X_r + E_r) - P_b^{(r)}(X_r)) b_r^b ∑_{l < ν} f_{b,l}(θ)^{q^r} θ^{-lM}`. -/
theorem early_low_eq_zero (n : ℕ) {T₃ H : ℕ}
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (hB : R.P.natDegree ≤ B)
    (hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L)
    (hT : T₃ + L ≤ T)
    (hkt : ∀ (b : ℕ) (a : R.LowMono D), IsKT n (R.dim L D (wts F D g) B T) D T₃ H
      (D * q F ^ g) (Qtot R.Q n g) (fun r => MvPolynomial.eval₂ (twistCoeff r)
        (fun i => errPoly (R.N i) R.Q n g r) (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ)))) :
    ∑ r : Fin (R.dim L D (wts F D g) B T + 1), R.cof L ν D g (wts F D g) B T n r *
      (R.colMul D g n r.val * ∑ b ∈ R.P.support,
        (R.evalTw r.val (fun i => R.approx r.val n i + R.early n g r.val i) (R.P.coeff b) -
          R.evalTw r.val (R.approx r.val n) (R.P.coeff b)) * prefixPow n r.val ^ b *
            ∑ l ∈ Finset.range ν, periodTerm b r.val n l) = 0 := by
  classical
  let Γ := wts F D g
  let S₀ : KInf F := (polynomialMap (Carlitz.D (Fq := F) n))⁻¹
  let Λ := D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)
  let K := T₃ + L + 1
  unfold IsKT at hkt
  choose hz v hv using hkt
  have hexp : ∀ (b : ℕ) (a : R.LowMono D) (W l : ℕ), ∃ κ : ℕ → KInf F,
      W ≤ D * q F ^ g → (periodCoeff F b l).natDegree ≤ L → ∀ r,
        v b a W r * periodCoeffMap r (periodCoeff F b l) =
          ∑ μ ∈ Finset.range K, κ μ * periodCoeffMap r (X ^ μ) := by
    intro b a W l
    by_cases h : W ≤ D * q F ^ g ∧ (periodCoeff F b l).natDegree ≤ L
    · obtain ⟨κ, hκ⟩ := TwFrac.exists_mul_expand_le (hv b a W h.1).1 (periodCoeff F b l) h.2
      exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hexp
  -- the term of the common normal form
  let term (r b : ℕ) (a : R.LowMono D) (W μ l : ℕ) : KInf F :=
    (u : KInf F) ^ Λ * ((u : KInf F) ^ (scale F n * l) * (S₀ ^ W * c b a W l μ)) *
      (polynomialMap (Kcan r n W) * R.mono a (R.approx r n) * prefixPow n r ^ b *
        periodCoeffMap r (X ^ μ))
  let κ : R.ERow Γ D B T → KInf F := fun y =>
    if (y.2.2.1 : ℕ) ∈ R.P.support then
      ∑ l ∈ Finset.range ν, (u : KInf F) ^ Λ * ((u : KInf F) ^ (scale F n * l) *
        (S₀ ^ y.1.1 * (if (y.2.2.2 : ℕ) < K then c y.2.2.1 y.2.1 y.1.1 l y.2.2.2 else 0)))
    else 0
  let Z : ℕ → KInf F := fun r' => R.colMul D g n r' * ∑ b ∈ R.P.support,
    (R.evalTw r' (fun i => R.approx r' n i + R.early n g r' i) (R.P.coeff b) -
      R.evalTw r' (R.approx r' n) (R.P.coeff b)) * prefixPow n r' ^ b *
        ∑ l ∈ Finset.range ν, periodTerm b r' n l
  refine R.sum_cof_exp_comb L ν D g Γ B T n κ Z (fun r => ?_)
  have hr : r.val ≤ R.dim L D Γ B T := Nat.lt_succ_iff.mp r.isLt
  -- left side in normal form
  have hleft : Z r.val =
      ∑ b ∈ R.P.support, ∑ a : R.LowMono D, ∑ W ∈ Γ, ∑ μ ∈ Finset.range K,
        ∑ l ∈ Finset.range ν, term r.val b a W μ l := by
    simp only [Z]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hdiff : R.evalTw r.val (fun i => R.approx r.val n i + R.early n g r.val i)
        (R.P.coeff b) - R.evalTw r.val (R.approx r.val n) (R.P.coeff b) =
        ∑ a : R.LowMono D, (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) *
          ∑ W ∈ Γ, (MvPolynomial.eval₂ (twistCoeff r.val)
            (fun i => errPoly (R.N i) R.Q n g r.val)
            (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W * S₀ ^ W := by
      rw [R.evalTw_add_sub_trans, R.sum_transIdx_eq_sum_lowMono _ (hPdeg b)
        (fun f G => (∏ i, R.approx r.val n i ^ f i) * R.evalTw r.val (R.early n g r.val) G)
        (fun f => by simp [evalTw])]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [show R.early n g r.val = fun i => (errPoly (R.N i) R.Q n g r.val).eval S₀ from rfl,
        ← R.eval_eval₂_twistCoeff]
      exact eval_eq_sum_of_suppIn (suppIn_eval₂_errPoly _ _ _ _ _ _ _
        ((R.totalDegree_transCoeff_le _ _).trans (hPdeg b)) (R.constantCoeff_transCoeff _ _)) S₀
    rw [hdiff]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro W hW
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    have hWle : W ≤ D * q F ^ g := le_of_mem_wts hW
    have hdeg : (periodCoeff F b l).natDegree ≤ L := hlow l (Finset.mem_range.mp hl) b hb
    have key := (hv b a W hWle).2 r.val hr
    have hcc := hc b a W l hWle hdeg r.val
    calc R.colMul D g n r.val * ((∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) *
          ((MvPolynomial.eval₂ (twistCoeff r.val) (fun i => errPoly (R.N i) R.Q n g r.val)
            (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W * S₀ ^ W) *
          prefixPow n r.val ^ b * periodTerm b r.val n l)
        = (u : KInf F) ^ Λ * (Qtw (Qtot R.Q n g) r.val ^ D *
            (MvPolynomial.eval₂ (twistCoeff r.val) (fun i => errPoly (R.N i) R.Q n g r.val)
              (R.transCoeff (R.P.coeff b) fun i => (a.1 i : ℕ))).coeff W) *
          (S₀ ^ W * (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) * prefixPow n r.val ^ b *
            (u : KInf F) ^ (scale F n * l) * periodCoeffMap r.val (periodCoeff F b l)) := by
          simp only [colMul, periodTerm]
          ring
      _ = (u : KInf F) ^ Λ * polynomialMap (Kcan r.val n W) *
          (S₀ ^ W * (∏ i, R.approx r.val n i ^ (a.1 i : ℕ)) * prefixPow n r.val ^ b *
            (u : KInf F) ^ (scale F n * l)) *
          (v b a W r.val * periodCoeffMap r.val (periodCoeff F b l)) := by
          rw [key]
          ring
      _ = ∑ μ ∈ Finset.range K, term r.val b a W μ l := by
          rw [hcc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro μ _
          simp only [term, mono]
          ring
  -- right side in normal form
  have hright : ∑ y, κ y * R.matEntry L ν D g Γ B T n (Sum.inr y) r.val =
      ∑ b ∈ R.P.support, ∑ a : R.LowMono D, ∑ W ∈ Γ, ∑ μ ∈ Finset.range K,
        ∑ l ∈ Finset.range ν, term r.val b a W μ l := by
    have hsupp : ∀ b ∈ R.P.support, b ≤ B := fun b hb =>
      (le_natDegree_of_mem_supp b hb).trans hB
    rw [sum_reorder5]
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_coe_sort Γ]
    apply Finset.sum_congr rfl
    intro W _
    apply Finset.sum_congr rfl
    intro a _
    rw [← sum_fin_ite_mem R.P.support B hsupp]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (b : ℕ) ∈ R.P.support
    · simp only [hb, ↓reduceIte]
      rw [← sum_fin_ite_lt K T (by omega)]
      apply Finset.sum_congr rfl
      intro μ _
      rw [matEntry_exp]
      by_cases hμ : (μ : ℕ) < K
      · simp only [κ, hb, hμ, ↓reduceIte, Finset.sum_mul, term]
      · simp only [κ, hb, hμ, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_mul]
    · simp only [κ, hb, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hleft, hright]

end KernelRel

end

end Carlitz
