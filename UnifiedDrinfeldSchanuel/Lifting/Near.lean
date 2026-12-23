module

public import UnifiedDrinfeldSchanuel.Lifting.Chain
public import UnifiedDrinfeldSchanuel.Varieties.DegreeFacts
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import UnifiedDrinfeldSchanuel.Lifting.NoetherTransport

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Split of L4 (`lem:near`)

Preprint `body.tex`, proof of Lemma `lem:near`. Per-`ℓ` geometric statements for an
`𝔽`-irreducible `V ⊆ M^m` with dominant marking, degree `≤ Δ` and dimension `v = d + ν`:
L4-2 a finite linear projection `Λ` over a finite field `𝔽' ⊆ M` with `|𝔽'| > Δ`, surjective on
the fibre `V_{δ₀}` with at most `Δ` points over each value; L4-4 a separating linear form `Λ_*`;
L4-5 the hypersurface equation `Ψ(δ, λ, T)`; L4-6 assembly (`exists_near`). "Coefficients in
`𝔽'`" is `c^{Q^k} = c` with `Q = |𝔽|`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

namespace FrobSystem

variable (S : FrobSystem 𝔽)

/-- Index of the `k`-th non-marking coordinate. -/
def nonMarkIdx (k : Fin (S.m - (S.h + 1))) : Fin S.m :=
  Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)

/-- Non-marking coordinates `s(x)`. -/
def nonMark (x : Fin S.m → M) : Fin (S.m - (S.h + 1)) → M := fun k => x (S.nonMarkIdx k)

/-- The fibre `V_{δ₀} = {x ∈ V : δ(x) = δ₀}`. -/
def fibre (V : Set (Fin S.m → M)) (δ₀ : Fin (S.h + 1) → M) : Set (Fin S.m → M) :=
  {x | x ∈ V ∧ ∀ i, x (S.mark i) = δ₀ i}

end FrobSystem

/-- Elements of the finite subfield `𝔽_{Q^k} ⊆ M`. -/
def InFin (k : ℕ) (c : M) : Prop := c ^ (Fintype.card 𝔽 ^ k) = c

/-- Global leading-coefficient form of the integrality relations of `lem:near` (owner
restatement 2026-12-23). As a polynomial in the last variable `T`, `Ψl` has degree `d > 0` and
its `T^d`-coefficient is the `δ`-only polynomial `cl`, which does not vanish at `δ₀`. (The
earlier pointwise form only controlled the leading coefficient after specializing `δ = δ₀`,
which does not give integrality: see README §8.) Source: Noether normalization of the generic
fibre over `𝔽(δ)` gives monic relations over `𝔽(δ)[λ]`; clearing denominators leaves a
`δ`-only leading coefficient, nonzero at the generic `δ₀`. -/
def l45StrongLead {h ν : ℕ} (δ₀ : Fin (h + 1) → M) (Ψl : MvPolynomial (Fin (h + 1 + ν + 1)) M)
    (cl : MvPolynomial (Fin (h + 1)) M) : Prop :=
  ∃ (d : ℕ) (R : MvPolynomial (Fin (h + 1 + ν + 1)) M), 0 < d ∧
    Ψl = MvPolynomial.rename (fun i : Fin (h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl *
      MvPolynomial.X (Fin.last (h + 1 + ν)) ^ d + R ∧
    (∀ μ ∈ R.support, μ (Fin.last (h + 1 + ν)) < d) ∧ MvPolynomial.eval δ₀ cl ≠ 0

/-- Degree of a monomial image: if `f j` has degree at most `1` and `f i` is constant for
`i ≠ j`, the product `∏ f i ^ μ i` has degree at most `μ j`. -/
private lemma l45_natDegree_prod_pow_le {σ : Type*} [DecidableEq σ] (f : σ → Polynomial M)
    (μ : σ →₀ ℕ) (j : σ) (hf : ∀ i, i ≠ j → (f i).natDegree = 0) (hfj : (f j).natDegree ≤ 1) :
    (∏ i ∈ μ.support, f i ^ μ i).natDegree ≤ μ j := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ μ.support, (f i ^ μ i).natDegree
      ≤ ∑ i ∈ μ.support, (if i = j then μ j else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hij : i = j
        · subst hij
          simp only [if_true]
          exact Polynomial.natDegree_pow_le.trans (by nlinarith [hfj])
        · rw [if_neg hij]
          exact Polynomial.natDegree_pow_le.trans (by simp [hf i hij])
    _ ≤ μ j := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp

/-- Evaluation of `R` with `T` sent to `X`, constants elsewhere, has degree `< d` when every
monomial of `R` has `j`-exponent `< d`. -/
private lemma l45_eval₂_natDegree_lt {σ : Type*} [DecidableEq σ] (f : σ → Polynomial M) (j : σ)
    (hf : ∀ i, i ≠ j → (f i).natDegree = 0) (hfj : (f j).natDegree ≤ 1)
    (R : MvPolynomial σ M) (d : ℕ) (hd : 0 < d) (hR : ∀ μ ∈ R.support, μ j < d) :
    (MvPolynomial.eval₂ Polynomial.C f R).natDegree < d := by
  rw [MvPolynomial.eval₂_eq]
  have hle : (∑ μ ∈ R.support, Polynomial.C (R.coeff μ) * ∏ i ∈ μ.support, f i ^ μ i).natDegree
      ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun μ hμ => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have := hR μ hμ
    exact (l45_natDegree_prod_pow_le f μ j hf hfj).trans (by omega)
  omega

/-- The global leading-coefficient form implies the pointwise form used by the proved
`l45` helpers: after specializing `δ = δ₀`, `λ = lam`, the `T`-polynomial has positive degree
and leading coefficient `cl(δ₀)`. -/
theorem l45StrongLead.pointwise {h ν : ℕ} {δ₀ : Fin (h + 1) → M}
    {Ψl : MvPolynomial (Fin (h + 1 + ν + 1)) M} {cl : MvPolynomial (Fin (h + 1)) M}
    (H : l45StrongLead δ₀ Ψl cl) (lam : Fin ν → M) :
    let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψl
    0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ cl := by
  intro p
  obtain ⟨d, R, hd, hΨ, hR, hcl⟩ := H
  set f : Fin (h + 1 + ν + 1) → Polynomial M :=
    Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) with hfdef
  set j : Fin (h + 1 + ν + 1) := Fin.last (h + 1 + ν) with hjdef
  have hf : ∀ i, i ≠ j → (f i).natDegree = 0 := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · have hk : Fin.castSucc k = Fin.castAdd 1 k := rfl
      rw [hk, hfdef]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right, Fin.append_left]
    · exact absurd rfl hi
  have hfl : f j = Polynomial.X := by
    rw [hfdef, hjdef]
    exact Fin.append_right _ _ 0
  have hfj : (f j).natDegree ≤ 1 := by
    rw [hfl]; simp
  -- the constant part: `eval₂` of the rename of `cl` is `C (eval δ₀ cl)`
  have hcon : MvPolynomial.eval₂ Polynomial.C f
      (MvPolynomial.rename (fun i : Fin (h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) =
      Polynomial.C (eval δ₀ cl) := by
    rw [MvPolynomial.eval₂_rename]
    have hg : (f ∘ fun i : Fin (h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) =
        fun i => Polynomial.C (δ₀ i) := by
      funext i
      simp only [Function.comp, hfdef, Fin.append_left]
    rw [hg]
    have := MvPolynomial.eval₂_comp_left (Polynomial.C : M →+* Polynomial M) (RingHom.id M) δ₀ cl
    exact this.symm
  have hXd : MvPolynomial.eval₂ Polynomial.C f (MvPolynomial.X j ^ d) = Polynomial.X ^ d := by
    rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hfl]
  have hp0 : p = MvPolynomial.eval₂ Polynomial.C f Ψl := rfl
  have hp : p = Polynomial.C (eval δ₀ cl) * Polynomial.X ^ d +
      MvPolynomial.eval₂ Polynomial.C f R := by
    rw [hp0, hΨ, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, hcon, hXd]
  have hQ : (MvPolynomial.eval₂ Polynomial.C f R).natDegree < d :=
    l45_eval₂_natDegree_lt f j hf hfj R d hd hR
  have hCX : (Polynomial.C (eval δ₀ cl) * Polynomial.X ^ d : Polynomial M).natDegree = d :=
    Polynomial.natDegree_C_mul_X_pow d _ hcl
  have hlt : (MvPolynomial.eval₂ Polynomial.C f R).natDegree <
      (Polynomial.C (eval δ₀ cl) * Polynomial.X ^ d : Polynomial M).natDegree := by
    rw [hCX]; exact hQ
  constructor
  · rw [hp, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hCX]
    exact hd
  · rw [hp, Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X_pow]

private lemma l42_closedOver_baseChange {Z : Set (Fin n → M)}
    (hZ : Var.IsClosedOver 𝔽 M Z) : Var.IsClosedOver M M Z := by
  obtain ⟨I, hIZ⟩ := hZ
  refine ⟨Ideal.span (MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin n) 𝔽))), ?_⟩
  rw [hIZ]
  ext x
  have hmap_eval : ∀ f : MvPolynomial (Fin n) 𝔽,
      MvPolynomial.aeval (R := M) x (MvPolynomial.map (algebraMap 𝔽 M) f) =
        MvPolynomial.aeval (R := 𝔽) x f := by
    intro f
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.zeroLocus_span]
  change (∀ f ∈ I, MvPolynomial.aeval (R := 𝔽) x f = 0) ↔
    ∀ g ∈ MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin n) 𝔽)),
      MvPolynomial.aeval (R := M) x g = 0
  constructor
  · intro hx g hg
    obtain ⟨f, hf, rfl⟩ := hg
    rw [hmap_eval]
    exact hx f hf
  · intro hx f hf
    have h := hx (MvPolynomial.map (algebraMap 𝔽 M) f) ⟨f, hf, rfl⟩
    rwa [hmap_eval] at h

private lemma l42_one_le_deg_of_nonempty {Z : Set (Fin n → M)}
    (hZ : Var.IsClosedOver M M Z) (hne : Z.Nonempty) : (1 : ℕ∞) ≤ Var.deg Z := by
  classical
  obtain ⟨hcomp, hcover⟩ := Var.components_finite hZ
  obtain ⟨x, hx⟩ := hne
  rw [hcover] at hx
  obtain ⟨C, hC, _⟩ := Set.mem_sUnion.mp hx
  have hcomponents : (Var.components Z).Nonempty := ⟨C, hC⟩
  have hcard : 1 ≤ (Var.components Z).ncard := by
    have hpos : 0 < (Var.components Z).ncard := (Set.ncard_pos hcomp).2 hcomponents
    omega
  have hcard' : ((Var.components Z).ncard : ℕ∞) ≤ Var.deg Z := (Var.ncard_components_le hZ).1
  exact le_trans (by exact_mod_cast hcard) hcard'

private lemma card_rootSet_X_pow_sub_X {K : Type*} [Field K] [IsAlgClosed K]
    (Q : ℕ) (hQ2 : 1 < Q) (hQ0 : (Q : K) = 0) :
    Fintype.card ((Polynomial.X ^ Q - Polynomial.X : Polynomial K).rootSet K) = Q := by
  classical
  set p : Polynomial K := Polynomial.X ^ Q - Polynomial.X
  have hpne : p ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hderiv : p.derivative = -1 := by
    dsimp [p]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    simp [hQ0]
  have hsep : p.Separable := by
    rw [Polynomial.separable_def, hderiv]
    simpa using (isCoprime_one_right.neg_right (R := Polynomial K))
  have hsplit : (p.map (algebraMap K K)).Splits := by
    simpa using (IsAlgClosed.splits p)
  rw [Polynomial.card_rootSet_eq_natDegree (F := K) (K := K) hsep hsplit]
  exact Polynomial.natDegree_X_pow_sub_X hQ2

/-- A polynomial of total degree smaller than a finite coefficient set cannot vanish on its
entire Cartesian power. This is the finite-field avoidance step used to choose projection
coefficients (Schwartz–Zippel, as formalized in Mathlib). -/
theorem exists_eval_ne_zero_of_totalDegree_lt {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p ≠ 0)
    (A : Finset K) (hdeg : p.totalDegree < A.card) :
    ∃ f ∈ Fintype.piFinset (fun _ : Fin n => A), MvPolynomial.eval f p ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hall : ∀ f ∈ Fintype.piFinset (fun _ : Fin n => A), MvPolynomial.eval f p = 0 := by
    intro f hf
    by_contra hne
    exact False.elim (hne (h f hf))
  have hzero :
      {f ∈ Fintype.piFinset (fun _ : Fin n => A) | MvPolynomial.eval f p = 0} =
        Fintype.piFinset (fun _ : Fin n => A) := by
    ext f
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hf
    exact hall f hf
  have hcount :
      (({f ∈ Fintype.piFinset (fun _ : Fin n => A) |
        MvPolynomial.eval f p = 0}.card : ℕ) : ℚ≥0) = (A.card : ℚ≥0) ^ n := by
    rw [hzero]
    simp [Fintype.card_piFinset]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp A
  rw [hcount] at hsz
  have hApos : (0 : ℚ≥0) < A.card := by
    exact_mod_cast (Nat.zero_lt_of_lt hdeg)
  have hpowpos : (0 : ℚ≥0) < (A.card : ℚ≥0) ^ n := pow_pos hApos n
  rw [div_self hpowpos.ne'] at hsz
  have hdeg' : (p.totalDegree : ℚ≥0) < (A.card : ℚ≥0) := by
    exact_mod_cast hdeg
  have hratio : (p.totalDegree : ℚ≥0) / (A.card : ℚ≥0) < 1 :=
    (div_lt_one hApos).2 hdeg'
  exact (not_lt_of_ge hsz) hratio


private lemma norm_eq_one_of_pow_fixed {K : Type*} [NormedField K] {Q : ℕ} (hQ2 : 1 < Q)
    {x : K} (hx0 : x ≠ 0) (hx : x ^ Q = x) : ‖x‖ = 1 := by
  have hQne : Q - 1 ≠ 0 := by omega
  have hpow : x ^ (Q - 1) = 1 := by
    have hQeq : Q = (Q - 1) + 1 := by omega
    rw [hQeq, pow_succ] at hx
    exact mul_right_cancel₀ hx0 (by simpa using hx)
  have hnormpow : ‖x‖ ^ (Q - 1) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hQne).mp hnormpow

/-- L4-4. Separating form: for nonzero vectors `w_1..w_r ∈ M^N` with `r < Q^k`, some linear form
with coefficients in `𝔽_{Q^k}` satisfies `|Λ_*(w_i)| = ‖w_i‖` for all `i` (residue field
argument). -/
theorem exists_separating_form {N r : ℕ} (w : Fin r → Fin N → M) (hw : ∀ i, w i ≠ 0)
    (k : ℕ) (hk : r < Fintype.card 𝔽 ^ k) (h𝔽 : ∀ c : 𝔽, c ≠ 0 → ‖algebraMap 𝔽 M c‖ = 1) :
    ∃ Λ : Fin N → M, (∀ l, InFin (𝔽 := 𝔽) k (Λ l)) ∧
      ∀ i, ‖∑ l, Λ l * w i l‖ = ⨆ l, ‖w i l‖ := by
  classical
  let q : ℕ := Fintype.card 𝔽
  let Q : ℕ := q ^ k
  -- k = 0 is vacuous
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst k
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro l
      change (0 : M) ^ (q ^ 0) = 0
      simp
    · intro i
      have hr0 : r = 0 := by simpa [q, Q] using hk
      subst r
      exact Fin.elim0 i
  -- r = 0 is vacuous
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst r
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro l
      change (0 : M) ^ (q ^ k) = 0
      have hQpos : 0 < q ^ k := pow_pos (by have := Fintype.card_pos (α := 𝔽); omega) k
      exact zero_pow hQpos.ne'
    · intro i
      exact Fin.elim0 i
  have hNpos : 0 < N := by
    by_contra hN
    have hN0 : N = 0 := by omega
    subst N
    apply hw ⟨0, hrpos⟩
    funext l
    exact Fin.elim0 l
  haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  -- characteristic p and finite-field exponent conversion
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : q = p ^ s := by simpa [q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  have hq2 : 1 < q := by simpa [q] using Fintype.one_lt_card (α := 𝔽)
  have hQ2 : 1 < Q := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    change 1 < q ^ k
    rw [hm, pow_succ']
    have hpos : 0 < q ^ m := pow_pos (by omega) m
    have hqle : q ≤ q * q ^ m := Nat.le_mul_of_pos_right q hpos
    exact lt_of_lt_of_le hq2 hqle
  have hqM : (q : M) = 0 := by
    have h1 : ((q : ℕ) : 𝔽) = 0 := by
      change (Fintype.card 𝔽 : 𝔽) = 0
      exact Nat.cast_card_eq_zero 𝔽
    have h3 : algebraMap 𝔽 M ((q : ℕ) : 𝔽) = ((q : ℕ) : M) :=
      map_natCast (algebraMap 𝔽 M) q
    rw [← h3, h1, map_zero]
  have hQM : (Q : M) = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    change ((q ^ k : ℕ) : M) = 0
    rw [hm, pow_succ]
    norm_cast
    rw [Nat.cast_mul, hqM]
    simp
  have hQeq : Q = p ^ (s * k) := by
    change q ^ k = p ^ (s * k)
    rw [hqcard', ← pow_mul]
  have hQeqM : ∀ x : M, x ^ Q = x ^ p ^ (s * k) := fun x => by rw [hQeq]
  -- the coefficient field E = F_{q^k} inside M
  let E := {c : M // c ^ Q = c}
  let pM : Polynomial M := Polynomial.X ^ Q - Polynomial.X
  have hpM_ne : pM ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hrootcard : Fintype.card (pM.rootSet M) = Q := by
    dsimp [pM]
    exact card_rootSet_X_pow_sub_X Q hQ2 hQM
  let e : E ≃ pM.rootSet M :=
    { toFun := fun c =>
        ⟨c.1, (Polynomial.mem_rootSet_of_ne hpM_ne).mpr (by
          have hc : c.1 ^ Q = c.1 := c.2
          simp [pM, hc])⟩
      invFun := fun x =>
        ⟨x.1, by
          have hx := (Polynomial.mem_rootSet_of_ne hpM_ne).mp x.2
          have h : x.1 ^ Q - x.1 = 0 := by simpa [pM] using hx
          exact sub_eq_zero.mp h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype E := Fintype.ofEquiv (pM.rootSet M) e.symm
  have hcardE : Fintype.card E = Q := by
    rw [Fintype.card_congr e]
    exact hrootcard
  have hnormE_le_one : ∀ c : E, ‖c.1‖ ≤ 1 := by
    intro c
    by_cases hc0 : c.1 = 0
    · simp [hc0]
    · rw [norm_eq_one_of_pow_fixed hQ2 hc0 c.2]
  have hnorm_diff : ∀ a b : E, a ≠ b → ‖a.1 - b.1‖ = 1 := by
    intro a b hab
    have hne : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
    have haQpow : a.1 ^ p ^ (s * k) = a.1 := by
      rw [← hQeqM, a.2]
    have hbQpow : b.1 ^ p ^ (s * k) = b.1 := by
      rw [← hQeqM, b.2]
    have hfix : (a.1 - b.1) ^ Q = a.1 - b.1 := by
      calc (a.1 - b.1) ^ Q = (a.1 - b.1) ^ p ^ (s * k) := hQeqM _
        _ = a.1 ^ p ^ (s * k) - b.1 ^ p ^ (s * k) :=
            sub_pow_char_pow (x := a.1) (y := b.1) (n := s * k) (p := p)
        _ = a.1 - b.1 := by rw [haQpow, hbQpow]
    exact norm_eq_one_of_pow_fixed hQ2 hne hfix
  -- bad sets of coefficient vectors
  let bad : Fin r → Finset (Fin N → E) := fun i =>
    Finset.univ.filter fun Λ => ‖∑ l, (Λ l : M) * w i l‖ < ⨆ l, ‖w i l‖
  have hcard_bad : ∀ i : Fin r, (bad i).card ≤ Q ^ (N - 1) := by
    intro i
    let M0 : ℝ := ⨆ l, ‖w i l‖
    obtain ⟨l0, -, hl0⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Fin N))) Finset.univ_nonempty (fun l => ‖w i l‖)
    have hl0i : ‖w i l0‖ = M0 := by
      rw [Finset.sup'_univ_eq_ciSup] at hl0
      exact hl0.symm
    have huniq : ∀ Λ Λ' : Fin N → E,
        (∀ l, l ≠ l0 → Λ l = Λ' l) → Λ ∈ bad i → Λ' ∈ bad i → Λ = Λ' := by
      intro Λ Λ' hagree hΛ hΛ'
      have hΛlt : ‖∑ l, (Λ l : M) * w i l‖ < M0 := by
        exact (Finset.mem_filter.mp hΛ).2
      have hΛ'lt : ‖∑ l, (Λ' l : M) * w i l‖ < M0 := by
        exact (Finset.mem_filter.mp hΛ').2
      have hl0eq : Λ l0 = Λ' l0 := by
        by_contra hneq
        have hdne : (Λ l0 : M) - (Λ' l0 : M) ≠ 0 := by
          intro h0
          exact hneq (Subtype.ext (sub_eq_zero.mp h0))
        have hdnorm : ‖(Λ l0 : M) - (Λ' l0 : M)‖ = 1 := hnorm_diff (Λ l0) (Λ' l0) hneq
        have hdiff_sum :
            (∑ l, (Λ l : M) * w i l) - (∑ l, (Λ' l : M) * w i l)
              = ((Λ l0 : M) - (Λ' l0 : M)) * w i l0 := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single l0]
          · simp [sub_mul]
          · intro b _ hb
            have hb_eq : Λ b = Λ' b := hagree b hb
            simp [hb_eq]
          · intro h
            exact absurd (Finset.mem_univ l0) h
        have hdiff_lt :
            ‖(∑ l, (Λ l : M) * w i l) - (∑ l, (Λ' l : M) * w i l)‖ < M0 := by
          have hadd := IsUltrametricDist.norm_add_le_max
            (∑ l, (Λ l : M) * w i l) (-(∑ l, (Λ' l : M) * w i l))
          rw [norm_neg] at hadd
          rw [sub_eq_add_neg]
          exact lt_of_le_of_lt hadd (max_lt hΛlt hΛ'lt)
        rw [hdiff_sum, norm_mul, hdnorm, hl0i] at hdiff_lt
        simp at hdiff_lt
      funext l
      by_cases h : l = l0
      · subst l; exact hl0eq
      · exact hagree l h
    let proj : (Fin N → E) → ({l : Fin N // l ≠ l0} → E) := fun Λ l => Λ l.1
    have hinjOn : Set.InjOn proj (↑(bad i) : Set (Fin N → E)) := by
      intro Λ hΛ Λ' hΛ' h
      apply huniq Λ Λ' _ hΛ hΛ'
      intro l hl
      exact congrFun h ⟨l, hl⟩
    have hcard := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinjOn
    rw [Finset.card_univ] at hcard
    have hsub : Fintype.card {l : Fin N // l ≠ l0} = N - 1 := by
      have h := Fintype.card_subtype_compl (p := fun l : Fin N => l = l0)
      rw [Fintype.card_fin, Fintype.card_subtype_eq] at h
      simpa using h
    refine hcard.trans (le_of_eq ?_)
    rw [Fintype.card_fun, hcardE, hsub]
  let allbad : Finset (Fin N → E) := Finset.univ.biUnion bad
  have hallbad_card : allbad.card < Q ^ N := by
    have h1 : allbad.card ≤ ∑ i : Fin r, (bad i).card := Finset.card_biUnion_le
    have h2 : ∑ i : Fin r, (bad i).card ≤ ∑ _i : Fin r, Q ^ (N - 1) :=
      Finset.sum_le_sum fun i _ => hcard_bad i
    have h3 : (∑ _i : Fin r, Q ^ (N - 1)) = r * Q ^ (N - 1) := by simp
    have hpos : 0 < Q ^ (N - 1) := pow_pos (by omega) _
    have h4 : r * Q ^ (N - 1) < Q * Q ^ (N - 1) :=
      Nat.mul_lt_mul_of_pos_right (by simpa [Q] using hk) hpos
    have h5 : Q * Q ^ (N - 1) = Q ^ N := by
      have hN : N = (N - 1) + 1 := by omega
      calc Q * Q ^ (N - 1) = Q ^ ((N - 1) + 1) := (pow_succ' Q (N - 1)).symm
        _ = Q ^ N := congrArg (fun e => Q ^ e) hN.symm
    calc allbad.card ≤ ∑ i : Fin r, (bad i).card := h1
      _ ≤ ∑ _i : Fin r, Q ^ (N - 1) := h2
      _ = r * Q ^ (N - 1) := h3
      _ < Q * Q ^ (N - 1) := h4
      _ = Q ^ N := h5
  have hcard_univ : (Finset.univ : Finset (Fin N → E)).card = Q ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, hcardE, Fintype.card_fin]
  have hlt : allbad.card < (Finset.univ : Finset (Fin N → E)).card := by
    rwa [hcard_univ]
  obtain ⟨Λ, -, hΛnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hgood : ∀ i : Fin r, ¬ ‖∑ l, (Λ l : M) * w i l‖ < ⨆ l, ‖w i l‖ := by
    intro i hltbad
    apply hΛnot
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ Λ, hltbad⟩⟩
  refine ⟨fun l => (Λ l : M), ?_, ?_⟩
  · intro l
    exact (Λ l).2
  · intro i
    apply le_antisymm
    · let M0 : ℝ := ⨆ l, ‖w i l‖
      have hleM0 : ∀ l : Fin N, ‖w i l‖ ≤ M0 := by
        intro l
        have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin N)))
          (f := fun l => ‖w i l‖) (Finset.mem_univ l)
        rw [Finset.sup'_univ_eq_ciSup] at h
        exact h
      have hM0nonneg : 0 ≤ M0 := by
        obtain ⟨l0, -, hl0⟩ := Finset.exists_mem_eq_sup'
          (s := (Finset.univ : Finset (Fin N))) Finset.univ_nonempty (fun l => ‖w i l‖)
        rw [Finset.sup'_univ_eq_ciSup] at hl0
        rw [show M0 = ‖w i l0‖ from hl0]
        exact norm_nonneg _
      have hterm : ∀ l : Fin N, ‖(Λ l : M) * w i l‖ ≤ M0 := by
        intro l
        rw [norm_mul]
        have h1 : ‖(Λ l : M)‖ * ‖w i l‖ ≤ 1 * ‖w i l‖ :=
          mul_le_mul_of_nonneg_right (hnormE_le_one (Λ l)) (norm_nonneg _)
        have h2 : (1 : ℝ) * ‖w i l‖ ≤ M0 := by simpa using hleM0 l
        exact h1.trans h2
      have hsum_le : ‖∑ l : Fin N, (Λ l : M) * w i l‖ ≤ M0 := by
        classical
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty, norm_zero]
            exact hM0nonneg
        | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (hterm a) ih)
      exact hsum_le
    · exact le_of_not_gt (hgood i)

/-- The image of `V` under `x ↦ (δ(x), Λ(s x), Λ_*(s x))`, as a point of `M^{h+1+ν+1}`. -/
def l45Img (S : FrobSystem 𝔽) {ν : ℕ} (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M) : Fin (S.h + 1 + ν + 1) → M :=
  Fin.append (Fin.append (fun i => x (S.mark i)) (fun j => ∑ l, Λ j l * S.nonMark x l))
    (fun _ => ∑ l, Λs l * S.nonMark x l)

/-- `Ψ` is the equation of the image hypersurface: nonzero, vanishing on the image of `V`, and
dividing every polynomial that vanishes on the image (owner restatement 2026-12-22). -/
def l45ImageEq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) : Prop :=
  Ψ ≠ 0 ∧ (∀ x ∈ V, eval (l45Img S Λ Λs x) Ψ = 0) ∧
    ∀ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M, (∀ x ∈ V, eval (l45Img S Λ Λs x) R = 0) → Ψ ∣ R

/-! ### L4-5a helpers (haiku-probe35). Each is a sub-step of the route in the docstring of
`l45_hypersurface` below. Statements are fixed here; sorried ones are open. -/

/-- The image map `l45Img` is linear in `x`. -/
theorem l45a_affine (S : FrobSystem 𝔽) {ν : ℕ} (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) :
    ∃ A : (Fin S.m → M) →ᵃ[M] (Fin (S.h + 1 + ν + 1) → M), ∀ x, A x = l45Img S Λ Λs x := by
  refine ⟨LinearMap.toAffineMap
    { toFun := l45Img S Λ Λs
      map_add' := fun x y => ?_
      map_smul' := fun c x => ?_ }, fun x => rfl⟩
  · funext i
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · refine Fin.addCases (fun i'' => ?_) (fun i'' => ?_) i'
      · simp [l45Img]
      · simp [l45Img, FrobSystem.nonMark, Finset.sum_add_distrib, mul_add]
    · simp [l45Img, FrobSystem.nonMark, Finset.sum_add_distrib, mul_add]
  · funext i
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · refine Fin.addCases (fun i'' => ?_) (fun i'' => ?_) i'
      · simp [l45Img]
      · simp [l45Img, FrobSystem.nonMark, Finset.mul_sum, mul_left_comm, smul_eq_mul]
    · simp [l45Img, FrobSystem.nonMark, Finset.mul_sum, mul_left_comm, smul_eq_mul]

/-- A set closed over `𝔽` is closed over `M` (base change of the defining ideal). -/
theorem l45a_closed_M {m : ℕ} {V : Set (Fin m → M)} (hV : Var.IsClosedOver 𝔽 M V) :
    Var.IsClosedOver M M V := by
  obtain ⟨I, hZeq⟩ := hV
  refine ⟨Ideal.span (MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin m) 𝔽))), ?_⟩
  rw [hZeq]
  ext x
  have hmap_eval : ∀ f : MvPolynomial (Fin m) 𝔽,
      MvPolynomial.aeval (R := M) x (MvPolynomial.map (algebraMap 𝔽 M) f) =
        MvPolynomial.aeval (R := 𝔽) x f := by
    intro f
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.zeroLocus_span]
  change (∀ p ∈ I, MvPolynomial.aeval x p = 0) ↔
    ∀ g ∈ MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin m) 𝔽)),
      MvPolynomial.aeval (R := M) x g = 0
  constructor
  · intro hx g hg
    obtain ⟨f, hf, rfl⟩ := hg
    rw [hmap_eval]
    exact hx f hf
  · intro hx f hf
    have h := hx (MvPolynomial.map (algebraMap 𝔽 M) f) ⟨f, hf, rfl⟩
    rwa [hmap_eval] at h

/-- Degree bound for the image (V3 applied to the linear map `l45Img`): `deg` of the closure of
the image is at most `Δ`. -/
theorem l45a_deg_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} (hV : Var.IsIrredOver 𝔽 M V)
    {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) :
    Var.deg (zeroLocus M (vanishingIdeal M (l45Img S Λ Λs '' V))) ≤ (Δ : ℕ∞) := by
  obtain ⟨A, hA⟩ := l45a_affine S Λ Λs
  have himg : l45Img S Λ Λs '' V = A '' V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hA x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hA x).symm⟩
  rw [himg]
  exact (Var.deg_closure_image_le (l45a_closed_M hV.1) A).trans hdeg

/-- The vanishing ideal of a nonempty set is proper. -/
theorem l45a_top_ne {n : ℕ} {T : Set (Fin n → M)} (hT : T.Nonempty) :
    vanishingIdeal M T ≠ ⊤ := by
  intro htop
  obtain ⟨y, hy⟩ := hT
  have h1 : (1 : MvPolynomial (Fin n) M) ∈ vanishingIdeal M T := by
    rw [htop]; exact Submodule.mem_top
  have := (MvPolynomial.mem_vanishingIdeal_iff).1 h1 y hy
  simp at this

/-- The vanishing ideal of a set is radical. -/
theorem l45a_vanishing_radical {n : ℕ} (T : Set (Fin n → M)) :
    (vanishingIdeal M T).IsRadical := by
  intro f hf
  obtain ⟨n, hn⟩ := hf
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hn ⊢
  intro x hx
  have h := hn x hx
  rw [map_pow] at h
  exact (pow_eq_zero_iff'.mp h).1

/-- Small-degree nonzero equation of the image (V4 applied to the closure of the image). If the
image ideal is nonzero and the closure has degree `≤ Δ`, some nonzero element of degree `≤ Δ`
vanishes on the image. -/
theorem l45a_small_eq {n : ℕ} {img : Set (Fin n → M)} {Δ : ℕ}
    (hdeg : Var.deg (zeroLocus M (vanishingIdeal M img)) ≤ (Δ : ℕ∞))
    (hne : vanishingIdeal M img ≠ ⊥) :
    ∃ R ∈ vanishingIdeal M img, R ≠ 0 ∧ R.totalDegree ≤ Δ := by
  classical
  have hZcl : Var.IsClosedOver M M (zeroLocus M (vanishingIdeal M img)) :=
    ⟨vanishingIdeal M img, rfl⟩
  have hfin : Var.deg (zeroLocus M (vanishingIdeal M img)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hdeg
  have heq := Var.eq_zeroLocus_deg_le hZcl hfin
  by_contra hcon
  push_neg at hcon
  have hS : ∀ f ∈ {f ∈ vanishingIdeal M (zeroLocus M (vanishingIdeal M img)) |
      (f.totalDegree : ℕ∞) ≤ Var.deg (zeroLocus M (vanishingIdeal M img))}, f = 0 := by
    intro f hf
    by_contra hf0
    have hfI : f ∈ vanishingIdeal M img := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have hxZ : x ∈ zeroLocus M (vanishingIdeal M img) := by
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro p hp
        have := (MvPolynomial.mem_vanishingIdeal_iff.1 hp) x hx
        simpa [MvPolynomial.aeval_def] using this
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hf.1) x hxZ
      simpa using this
    have hdegf : f.totalDegree ≤ Δ := by
      have := hf.2.trans hdeg
      exact_mod_cast this
    have := hcon f hfI hf0
    omega
  have hspan : Ideal.span {f ∈ vanishingIdeal M (zeroLocus M (vanishingIdeal M img)) |
      (f.totalDegree : ℕ∞) ≤ Var.deg (zeroLocus M (vanishingIdeal M img))} = ⊥ :=
    Ideal.span_eq_bot.mpr hS
  rw [hspan] at heq
  have hZuniv : ∀ x : Fin n → M, x ∈ zeroLocus M (vanishingIdeal M img) := by
    intro x
    rw [heq, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    rw [Submodule.mem_bot] at hp
    simp [hp]
  apply hne
  rw [eq_bot_iff]
  intro f hf
  have hall : ∀ x : Fin n → M, MvPolynomial.eval x f = 0 := by
    intro x
    have hx := hZuniv x
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    simpa [MvPolynomial.aeval_def] using hx f hf
  rw [Submodule.mem_bot]
  exact MvPolynomial.funext (fun x => by simpa using hall x)

/-- L4-5a, step 3 (principal ideal). A radical ideal of `M[x_0..x_d]`, not the unit ideal, all of
whose minimal primes have quotient of Krull dimension `d`, is generated by one nonzero `Ψ`, that
is, `R ∈ J ↔ Ψ ∣ R`. Route: `J` is the intersection of its finitely many minimal primes, each of
height one in this UFD (dimension formula), hence principal; the lcm of their generators works. -/
theorem l45a_principal {d : ℕ} (J : Ideal (MvPolynomial (Fin (d + 1)) M)) (hrad : J.IsRadical)
    (htop : J ≠ ⊤)
    (hcod : ∀ P ∈ J.minimalPrimes,
      ringKrullDim (MvPolynomial (Fin (d + 1)) M ⧸ P) = (d : WithBot ℕ∞)) :
    ∃ Ψ : MvPolynomial (Fin (d + 1)) M, Ψ ≠ 0 ∧ ∀ R, R ∈ J ↔ Ψ ∣ R := by
  classical
  letI : GCDMonoid (MvPolynomial (Fin (d + 1)) M) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin (d + 1)) M)
  have hdimA : ringKrullDim (MvPolynomial (Fin (d + 1)) M) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := M) (ι := Fin (d + 1)),
      ringKrullDim_eq_zero_of_field M]
    simp
  -- each minimal prime has height one, hence is generated by a nonzero element
  have hprin : ∀ P ∈ J.minimalPrimes,
      ∃ f : MvPolynomial (Fin (d + 1)) M, f ≠ 0 ∧ P = Ideal.span {f} := by
    intro P hP
    have hPp : P.IsPrime := hP.1.1
    haveI := hPp
    have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := M)
      (A := MvPolynomial (Fin (d + 1)) M) P
    rw [hcod P hP, hdimA] at hcat
    have hph : P.height = 1 := by
      have htopne : P.height ≠ ⊤ := by
        intro htop'
        rw [htop'] at hcat
        have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞) = ((⊤ + d : ℕ∞) : WithBot ℕ∞) := by
          norm_cast
        rw [h1] at hcat
        have h' := WithBot.coe_injective hcat
        have h'' : (⊤ : ℕ∞) = (d : ℕ∞) + 1 := by simpa using h'
        exact (by simp : ((d : ℕ∞) + 1) ≠ ⊤) h''.symm
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htopne
      rw [← hk] at hcat
      have hnat : k + d = d + 1 := by exact_mod_cast hcat
      have hk1 : k = 1 := by omega
      rw [← hk, hk1]
      norm_num
    haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
      (R := MvPolynomial (Fin (d + 1)) M) hph
    refine ⟨Submodule.IsPrincipal.generator P, ?_,
      (Submodule.IsPrincipal.span_singleton_generator P).symm⟩
    intro h0
    have hbot : P = ⊥ := by
      rw [← Submodule.IsPrincipal.span_singleton_generator P, h0]
      simp
    rw [hbot] at hph
    simp at hph
  -- finitely many minimal primes, so their intersection is principal with the lcm generator
  have key : ∀ T : Set (Ideal (MvPolynomial (Fin (d + 1)) M)), T.Finite →
      (∀ I ∈ T, ∃ f : MvPolynomial (Fin (d + 1)) M, f ≠ 0 ∧ I = Ideal.span {f}) →
      ∃ g : MvPolynomial (Fin (d + 1)) M, g ≠ 0 ∧ ∀ x, x ∈ sInf T ↔ g ∣ x := by
    intro T hT
    refine Set.Finite.induction_on (motive := fun T _ =>
      (∀ I ∈ T, ∃ f : MvPolynomial (Fin (d + 1)) M, f ≠ 0 ∧ I = Ideal.span {f}) →
        ∃ g : MvPolynomial (Fin (d + 1)) M, g ≠ 0 ∧ ∀ x, x ∈ sInf T ↔ g ∣ x) T hT ?_ ?_
    · intro _
      exact ⟨1, one_ne_zero, fun x => by simp⟩
    · intro a s has hs ih hall
      obtain ⟨f, hf0, haf⟩ := hall a (Set.mem_insert a s)
      obtain ⟨g, hg0, hg⟩ := ih (fun I hI => hall I (Set.mem_insert_of_mem a hI))
      refine ⟨lcm f g, lcm_ne_zero_iff.mpr ⟨hf0, hg0⟩, fun x => ?_⟩
      rw [sInf_insert, Submodule.mem_inf, haf, hg x, Ideal.mem_span_singleton, lcm_dvd_iff]
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin (d + 1)) M) J
  obtain ⟨g, hg0, hg⟩ := key J.minimalPrimes hfin hprin
  have hJeq : sInf J.minimalPrimes = J := by
    rw [Ideal.sInf_minimalPrimes, hrad.radical]
  refine ⟨g, hg0, fun R => ?_⟩
  have h := hg R
  rw [hJeq] at h
  exact h

/-! ### L4-5a2e helpers (haiku-probe48): generic algebra for `l45a2_fibre_dim_le`. `l45a2e_dim_eq_of_alg`: if the big ring `R/I` is generated over `M` by elements each algebraic over the image subring of `R_Y = M[y]/J` (witnessed by polynomials with leading coefficient outside `J`), then the two rings have equal Krull dimension (equal transcendence degree, `ringKrullDim_eq_trdeg_of_fg`). -/

/-- Evaluation of `R` at `Fin.cons y s` through `finSuccEquiv` (algebra version). -/
lemma l45a2e_aeval_finSucc {p : ℕ} {T : Type*} [CommRing T] [Algebra M T] (v : Fin (p+1) → T)
    (R : MvPolynomial (Fin (p+1)) M) :
    aeval v R = Polynomial.eval₂ (aeval (Fin.tail v)).toRingHom (v 0) (finSuccEquiv M p R) := by
  have h : (aeval v : MvPolynomial (Fin (p+1)) M →ₐ[M] T).toRingHom =
      (Polynomial.eval₂RingHom (aeval (Fin.tail v)).toRingHom (v 0)).comp
        (finSuccEquiv M p).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hc : finSuccEquiv M p (C r) = Polynomial.C (C r) := by simp [finSuccEquiv_apply]
      simp [hc]
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ, Fin.tail]
  have := congrArg (fun f => f R) h
  simpa using this

/-- Evaluation of a substitution. -/
lemma l45a2e_eval_aeval {n p : ℕ} (F : Fin p → MvPolynomial (Fin n) M) (x : Fin n → M)
    (f : MvPolynomial (Fin p) M) :
    eval x (aeval F f) = eval (fun j => eval x (F j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, MvPolynomial.eval_X, hq, aeval_X]

/-- Over the base field itself, `aeval` at a point is `eval`. -/
lemma l45a2e_aeval_self {σ : Type*} (f : MvPolynomial σ M) (x : σ → M) :
    aeval x f = eval x f := rfl

/-- Affine coordinate functions are polynomial. -/
lemma l45a2e_affine_polys {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) :
    ∃ g : Fin p → MvPolynomial (Fin n) M, ∀ x j, eval x (g j) = A x j := by
  refine ⟨fun j => C (A 0 j) + ∑ i, C (A.linear (Pi.single i 1) j) * X i, fun x j => ?_⟩
  have hdec : ∀ y, A y = A.linear y + A 0 := by
    intro y
    have h := A.linear_apply_vsub y 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    rw [h]; abel
  have hlin : ∀ y : Fin n → M, A.linear y = ∑ i, y i • A.linear (Pi.single i 1) := by
    intro y
    conv_lhs => rw [show y = ∑ i, y i • (Pi.single i (1:M) : Fin n → M) from by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; simp [map_smul]
  rw [hdec x]
  simp [hlin x, Finset.sum_apply, mul_comm, add_comm]

/-- L4-5a2e core: `R/I` and `R_Y` have equal Krull dimension. -/
lemma l45a2e_dim_eq_of_alg {n p : ℕ} (I : Ideal (MvPolynomial (Fin n) M)) (hI : I.IsPrime)
    (φ : MvPolynomial (Fin p) M →ₐ[M] MvPolynomial (Fin n) M) (J : Ideal (MvPolynomial (Fin p) M))
    (hJ : ∀ f, f ∈ J ↔ φ f ∈ I)
    (halg : ∀ i : Fin n, ∃ R : MvPolynomial (Fin (p+1)) M,
      0 < (finSuccEquiv M p R).natDegree ∧ (finSuccEquiv M p R).leadingCoeff ∉ J ∧
      aeval (Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M) R ∈ I) :
    ringKrullDim (MvPolynomial (Fin n) M ⧸ I) = ringKrullDim (MvPolynomial (Fin p) M ⧸ J) := by
  classical
  have := hI
  let mk : MvPolynomial (Fin n) M →ₐ[M] MvPolynomial (Fin n) M ⧸ I := Ideal.Quotient.mkₐ M I
  let ρ : MvPolynomial (Fin p) M →ₐ[M] MvPolynomial (Fin n) M ⧸ I := mk.comp φ
  have hρ : ∀ f, ρ f = 0 ↔ f ∈ J := by
    intro f
    rw [hJ]
    simp only [ρ, AlgHom.comp_apply, mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  let S := ρ.range
  let θ : MvPolynomial (Fin p) M →ₐ[M] S := ρ.rangeRestrict
  have hθs : Function.Surjective θ := AlgHom.rangeRestrict_surjective ρ
  have hθ0 : ∀ f, θ f = 0 ↔ f ∈ J := by
    intro f
    rw [← hρ]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simpa [θ] using this
    · intro h
      apply Subtype.ext
      simpa [θ] using h
  have hkerJ : RingHom.ker θ.toRingHom = J := by
    ext f
    rw [RingHom.mem_ker]
    exact hθ0 f
  -- the ring of the image and its dimension
  have hRY : ringKrullDim (MvPolynomial (Fin p) M ⧸ J) = ringKrullDim S := by
    rw [← hkerJ]
    exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hθs)
  rw [hRY]
  -- generators of the big ring are algebraic over the image
  have hgen : ∀ i : Fin n, IsAlgebraic S (mk (X i)) := by
    intro i
    obtain ⟨R, hdeg, hlc, hmem⟩ := halg i
    set P0 := finSuccEquiv M p R with hP0
    let P : Polynomial S := P0.map θ.toRingHom
    have hlcne : θ (P0.leadingCoeff) ≠ 0 := fun h => hlc ((hθ0 _).1 h)
    have hPdeg : P.natDegree = P0.natDegree := by
      apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
      simpa using hlcne
    have hPne : P ≠ 0 := by
      intro h
      have := hPdeg
      rw [h, Polynomial.natDegree_zero] at this
      omega
    refine ⟨P, hPne, ?_⟩
    let v : Fin (p+1) → MvPolynomial (Fin n) M ⧸ I := Fin.cons (mk (X i)) (fun j => ρ (X j))
    have h1 : mk (aeval (Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M) R)
        = aeval v R := by
      have h := congrArg (fun g => g R) (MvPolynomial.comp_aeval (R := M) (φ := mk)
        (Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M))
      simp only [AlgHom.comp_apply] at h
      have hfun : (fun k => mk ((Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M) k))
          = v := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [v]
        · simp [v, ρ]
      rw [h, hfun]
    have hv : aeval v R = 0 := by
      rw [← h1]
      simp only [mk, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    have htail : aeval (Fin.tail v) = ρ := by
      have hT : Fin.tail v = fun j => ρ (X j) := by
        funext j
        simp [v, Fin.tail]
      rw [hT]
      exact (MvPolynomial.aeval_unique ρ).symm
    have hkey := l45a2e_aeval_finSucc v R
    rw [htail, hv] at hkey
    have hv0 : v 0 = mk (X i) := by simp [v]
    rw [hv0] at hkey
    have hcomp : (algebraMap S (MvPolynomial (Fin n) M ⧸ I)).comp θ.toRingHom = ρ.toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hkey.symm
  have hadj : Algebra.adjoin S (Set.range fun i => mk (X i)) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨F, rfl⟩ : ∃ F, mk F = z := Ideal.Quotient.mk_surjective z
    induction F using MvPolynomial.induction_on with
    | C a =>
      have hC : mk (C a) = algebraMap S (MvPolynomial (Fin n) M ⧸ I) ⟨ρ (C a), ⟨C a, rfl⟩⟩ := by
        simp [mk, ρ]
      rw [hC]
      exact Subalgebra.algebraMap_mem _ _
    | add q r hq hr => rw [map_add]; exact add_mem hq hr
    | mul_X q i hq => rw [map_mul]; exact mul_mem hq (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halgS : Algebra.IsAlgebraic S (MvPolynomial (Fin n) M ⧸ I) := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Algebra.adjoin S (Set.range fun i => mk (X i)) := by
      rw [hadj]; exact Algebra.mem_top
    have hall : ∀ w ∈ Set.range (fun i => mk (X i)), IsAlgebraic S w := by
      rintro _ ⟨i, rfl⟩; exact hgen i
    exact Algebra.isAlgebraic_adjoin_iff.mpr hall z hz
  haveI : Algebra.FiniteType M (MvPolynomial (Fin n) M ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ M I) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType M S := Algebra.FiniteType.of_surjective θ hθs
  haveI : FaithfulSMul M S := (faithfulSMul_iff_algebraMap_injective M S).2 (RingHom.injective _)
  haveI : FaithfulSMul S (MvPolynomial (Fin n) M ⧸ I) :=
    ⟨fun {a b} h => Subtype.ext (by simpa [Algebra.smul_def] using h 1)⟩
  have htr : Algebra.trdeg M (MvPolynomial (Fin n) M ⧸ I) = Algebra.trdeg M S := by
    have h := trdeg_add_eq (R := M) (S := S) (A := MvPolynomial (Fin n) M ⧸ I)
    rw [trdeg_eq_zero (R := S) (A := MvPolynomial (Fin n) M ⧸ I), add_zero] at h
    exact h.symm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Algebra.trdeg M (MvPolynomial (Fin n) M ⧸ I) = k :=
    Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := M)
      (S := MvPolynomial (Fin n) M ⧸ I))
  have hR := (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := M)
    (A := MvPolynomial (Fin n) M ⧸ I) k).2 hk
  have hS := (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := S) k).2
    (htr.symm.trans hk)
  rw [hR, hS]

/-! ### L4-5a2 helpers (haiku-probe45), for `l45a_codim_one`. Route: a minimal prime `P` of the
image ideal is `I(A W)` for a component `W` of `V` (`l45a2_min_component`); `W` is equidimensional
of dimension `h+1+ν` (`l45a2_purity`); the linear image has dimension `≤ dim W`
(`l45a2_image_dim_le`) and `≥ dim W` because a point `x₀ ∈ W` over `δ₀` has finite `A`-fibre
(`l45a2_generic_point`, `l45a2_fibre_dim_le`). -/

/-- L4-5a2 (i). For a prime `P`, the Krull dimension of `R/P` is the dimension of its zero locus
(Nullstellensatz: `I(V(P)) = P`). -/
theorem l45a2_prime_dim {n : ℕ} (P : Ideal (MvPolynomial (Fin n) M)) (hP : P.IsPrime) :
    ringKrullDim (MvPolynomial (Fin n) M ⧸ P) = Var.dim (zeroLocus M P) := by
  haveI := hP
  unfold Var.dim
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := M) P]

universe l45u

/-! Affine substitution helpers for L4-5a2 (haiku-probe46). -/

/-- Affine substitution `g ↦ g ∘ A` as an `M`-algebra map. -/
noncomputable def l45a2Subst {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) :
    MvPolynomial (Fin p) M →ₐ[M] MvPolynomial (Fin n) M :=
  aeval fun i => C (A 0 i) + ∑ j, C (A.linear (fun k => if j = k then 1 else 0) i) * X j

theorem l45a2_eval_subst {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) (x : Fin n → M) :
    (aeval x).comp (l45a2Subst A) = aeval (A x) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hlin : A.linear x = A x - A 0 := by
    have := A.linearMap_vsub x 0
    simpa using this
  have hpi := LinearMap.pi_apply_eq_sum_univ ((LinearMap.proj i).comp A.linear) x
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul] at hpi
  have hAi : A x i = A 0 i + A.linear x i := by
    have := congrFun hlin i
    simp only [Pi.sub_apply] at this
    linear_combination -this
  simp only [AlgHom.comp_apply, l45a2Subst, aeval_X, map_add, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [hAi, hpi]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem l45a2_vanishing_image {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M))
    (W : Set (Fin n → M)) :
    vanishingIdeal M (A '' W) =
      (vanishingIdeal M W).comap (l45a2Subst A : MvPolynomial (Fin p) M →+* MvPolynomial (Fin n) M) := by
  ext g
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  have key : ∀ x : Fin n → M,
      aeval x ((l45a2Subst A : MvPolynomial (Fin p) M →+* MvPolynomial (Fin n) M) g) =
        aeval (A x) g := fun x => by
    simpa using DFunLike.congr_fun (l45a2_eval_subst A x) g
  constructor
  · intro h x hx
    rw [key]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h y ⟨x, hx, rfl⟩
    rw [← key]
    exact h x hx

theorem l45a2_prime_image {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M))
    {W : Set (Fin n → M)} (hW : Var.IsIrredOver M M W) :
    (vanishingIdeal M (A '' W)).IsPrime := by
  rw [l45a2_vanishing_image A W]
  haveI := hW.2.2
  exact Ideal.IsPrime.comap _

/-- L4-5a2 (ii). Every minimal prime of `I(A '' V)` is `I(A '' W)` for an irreducible component
`W` of the closed set `V`. Route: `V` is the finite union of its components `W_i` (`components_finite`),
so `∏ I(A W_i) ⊆ I(A V)`; prime avoidance gives `I(A W_i) ⊆ P` for some `i`, and minimality of `P`
gives equality. Open (needs `I(A W) = comap φ I(W)` for the affine substitution `φ`). -/
theorem l45a2_min_component {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) {V : Set (Fin n → M)}
    (hV : Var.IsClosedOver M M V) (P : Ideal (MvPolynomial (Fin p) M))
    (hP : P ∈ (vanishingIdeal M (A '' V)).minimalPrimes) :
    ∃ W ∈ Var.components V, vanishingIdeal M (A '' W) = P := by
  classical
  have hCfin : (Var.components V).Finite := (Var.components_finite hV).1
  have hVU : V = ⋃₀ Var.components V := (Var.components_finite hV).2
  -- membership in the image ideal from membership in every component's image ideal
  have hmem : ∀ g : MvPolynomial (Fin p) M,
      (∀ W ∈ Var.components V, g ∈ vanishingIdeal M (A '' W)) →
        g ∈ vanishingIdeal M (A '' V) := by
    intro g hg
    rw [mem_vanishingIdeal_iff]
    rintro y ⟨x, hx, rfl⟩
    rw [hVU] at hx
    obtain ⟨W, hWc, hxW⟩ := hx
    exact (mem_vanishingIdeal_iff.1 (hg W hWc)) (A x) ⟨x, hxW, rfl⟩
  -- some component image ideal is contained in P
  have hex : ∃ W ∈ Var.components V, vanishingIdeal M (A '' W) ≤ P := by
    by_contra hno
    push_neg at hno
    have hG : ∀ W ∈ hCfin.toFinset, ∃ g, g ∈ vanishingIdeal M (A '' W) ∧ g ∉ P := by
      intro W hW
      rw [Set.Finite.mem_toFinset] at hW
      obtain ⟨g, hg1, hg2⟩ := SetLike.not_le_iff_exists.1 (hno W hW)
      exact ⟨g, hg1, hg2⟩
    choose! G hG using hG
    have hprod : ∏ W ∈ hCfin.toFinset, G W ∈ vanishingIdeal M (A '' V) := by
      apply hmem
      intro W hW
      have hWs : W ∈ hCfin.toFinset := (Set.Finite.mem_toFinset hCfin).2 hW
      rw [← Finset.mul_prod_erase _ _ hWs]
      exact Ideal.mul_mem_right _ _ (hG W hWs).1
    have hPp := hP.1.1
    have hnot : ∏ W ∈ hCfin.toFinset, G W ∉ P := by
      haveI := hPp
      rw [Ideal.IsPrime.prod_mem_iff]
      push_neg
      intro W hW
      exact (hG W hW).2
    exact hnot (hP.1.2 hprod)
  obtain ⟨W, hW, hWP⟩ := hex
  have hirr : Var.IsIrredOver M M W := hW.2.1
  have hsub : vanishingIdeal M (A '' V) ≤ vanishingIdeal M (A '' W) :=
    vanishingIdeal_anti_mono (Set.image_mono hW.1)
  refine ⟨W, hW, le_antisymm hWP (hP.2 ⟨l45a2_prime_image A hirr, hsub⟩ hWP)⟩

/-- Coordinatewise action of an `𝔽`-automorphism of `M` on points. -/
def l45pPt (τ : M ≃ₐ[𝔽] M) {n : ℕ} (x : Fin n → M) : Fin n → M := fun i => τ (x i)

/-- Image of a set of points under an `𝔽`-automorphism of `M`. -/
def l45pSet (τ : M ≃ₐ[𝔽] M) {n : ℕ} (Z : Set (Fin n → M)) : Set (Fin n → M) := l45pPt τ '' Z

theorem l45p_pt_trans (σ τ : M ≃ₐ[𝔽] M) {n : ℕ} (x : Fin n → M) :
    l45pPt τ (l45pPt σ x) = l45pPt (σ.trans τ) x := by
  funext i
  simp [l45pPt]

theorem l45p_set_trans (σ τ : M ≃ₐ[𝔽] M) {n : ℕ} (Z : Set (Fin n → M)) :
    l45pSet τ (l45pSet σ Z) = l45pSet (σ.trans τ) Z := by
  unfold l45pSet
  rw [Set.image_image]
  congr 1

theorem l45p_pt_cancel (τ : M ≃ₐ[𝔽] M) {n : ℕ} (x : Fin n → M) :
    l45pPt τ (l45pPt τ.symm x) = x := by
  funext i
  simp [l45pPt]

theorem l45p_pt_symm_cancel (τ : M ≃ₐ[𝔽] M) {n : ℕ} (x : Fin n → M) :
    l45pPt τ.symm (l45pPt τ x) = x := by
  funext i
  simp [l45pPt]

theorem l45p_set_cancel (τ : M ≃ₐ[𝔽] M) {n : ℕ} (C : Set (Fin n → M)) :
    l45pSet τ (l45pSet τ.symm C) = C := by
  unfold l45pSet
  rw [Set.image_image]
  simp only [l45p_pt_cancel]
  exact Set.image_id C

theorem l45p_set_symm_cancel (τ : M ≃ₐ[𝔽] M) {n : ℕ} (Z : Set (Fin n → M)) :
    l45pSet τ.symm (l45pSet τ Z) = Z := by
  unfold l45pSet
  rw [Set.image_image]
  simp only [l45p_pt_symm_cancel]
  exact Set.image_id Z

theorem l45p_set_refl {n : ℕ} (Z : Set (Fin n → M)) : l45pSet (AlgEquiv.refl : M ≃ₐ[𝔽] M) Z = Z := by
  have h : ∀ x : Fin n → M, l45pPt (AlgEquiv.refl : M ≃ₐ[𝔽] M) x = x := by
    intro x
    funext i
    rfl
  unfold l45pSet
  simp only [h, Set.image_id']

/-- `𝔽`-polynomials commute with `𝔽`-automorphisms. -/
theorem l45p_aeval_F (τ : M ≃ₐ[𝔽] M) {n : ℕ} (p : MvPolynomial (Fin n) 𝔽) (x : Fin n → M) :
    τ (aeval x p) = aeval (l45pPt τ x) p := by
  have h : (τ.toAlgHom : M →ₐ[𝔽] M).comp (MvPolynomial.aeval (R := 𝔽) x) =
      MvPolynomial.aeval (fun i => τ (x i)) := MvPolynomial.comp_aeval (R := 𝔽) (f := x) τ.toAlgHom
  show τ (aeval x p) = aeval (fun i => τ (x i)) p
  have h2 := congrArg (fun φ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M => φ p) h
  simpa using h2

/-- Transport of an `M`-polynomial along `τ`. -/
theorem l45p_aeval_map (τ : M ≃ₐ[𝔽] M) {n : ℕ} (g : MvPolynomial (Fin n) M) (x : Fin n → M) :
    τ (aeval x g) = aeval (l45pPt τ x) (MvPolynomial.map (τ.toAlgHom.toRingHom) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [l45pPt]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, aeval_X, hp, l45pPt]

theorem l45p_map_symm_map (τ : M ≃ₐ[𝔽] M) {n : ℕ} (g : MvPolynomial (Fin n) M) :
    MvPolynomial.map (τ.toAlgHom.toRingHom) (MvPolynomial.map (τ.symm.toAlgHom.toRingHom) g) = g := by
  rw [MvPolynomial.map_map]
  have hcomp : (τ.toAlgHom.toRingHom).comp (τ.symm.toAlgHom.toRingHom) = RingHom.id M := by
    ext a
    simp
  rw [hcomp, MvPolynomial.map_id]

theorem l45p_symm_map_map (τ : M ≃ₐ[𝔽] M) {n : ℕ} (g : MvPolynomial (Fin n) M) :
    MvPolynomial.map (τ.symm.toAlgHom.toRingHom) (MvPolynomial.map (τ.toAlgHom.toRingHom) g) = g := by
  rw [MvPolynomial.map_map]
  have hcomp : (τ.symm.toAlgHom.toRingHom).comp (τ.toAlgHom.toRingHom) = RingHom.id M := by
    ext a
    simp
  rw [hcomp, MvPolynomial.map_id]

/-- Evaluation at a moved point. -/
theorem l45p_aeval_pt (τ : M ≃ₐ[𝔽] M) {n : ℕ} (g : MvPolynomial (Fin n) M) (x : Fin n → M) :
    aeval (l45pPt τ x) g = τ (aeval x (MvPolynomial.map (τ.symm.toAlgHom.toRingHom) g)) := by
  rw [l45p_aeval_map τ, l45p_map_symm_map]

theorem l45p_mem_vanishing_image (τ : M ≃ₐ[𝔽] M) {n : ℕ} (Z : Set (Fin n → M))
    (g : MvPolynomial (Fin n) M) :
    g ∈ vanishingIdeal M (l45pSet τ Z) ↔
      MvPolynomial.map (τ.symm.toAlgHom.toRingHom) g ∈ vanishingIdeal M Z := by
  rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    have h1 := h (l45pPt τ x) ⟨x, hx, rfl⟩
    rw [l45p_aeval_pt] at h1
    exact (map_eq_zero_iff _ τ.injective).mp h1
  · rintro h y ⟨x, hx, rfl⟩
    rw [l45p_aeval_pt, h x hx, map_zero]

theorem l45p_set_eq_zeroLocus (τ : M ≃ₐ[𝔽] M) {n : ℕ} (I : Ideal (MvPolynomial (Fin n) M)) :
    l45pSet τ (zeroLocus M I) =
      zeroLocus M (I.comap (MvPolynomial.map (τ.symm.toAlgHom.toRingHom))) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_zeroLocus_iff]
    intro g hg
    rw [Ideal.mem_comap] at hg
    rw [l45p_aeval_pt, mem_zeroLocus_iff.1 hx _ hg, map_zero]
  · intro hy
    rw [mem_zeroLocus_iff] at hy
    obtain ⟨x, hyx⟩ : ∃ x, l45pPt τ x = y := ⟨l45pPt τ.symm y, l45p_pt_cancel τ y⟩
    refine ⟨x, ?_, hyx⟩
    rw [mem_zeroLocus_iff]
    intro g hg
    have hmem : MvPolynomial.map (τ.toAlgHom.toRingHom) g ∈ I.comap (MvPolynomial.map (τ.symm.toAlgHom.toRingHom)) := by
      rw [Ideal.mem_comap, l45p_symm_map_map]
      exact hg
    have h1 := hy _ hmem
    rw [← hyx, l45p_aeval_pt, l45p_symm_map_map] at h1
    exact (map_eq_zero_iff _ τ.injective).mp h1

theorem l45p_closed_image (τ : M ≃ₐ[𝔽] M) {n : ℕ} {Z : Set (Fin n → M)}
    (hZ : Var.IsClosedOver M M Z) : Var.IsClosedOver M M (l45pSet τ Z) := by
  obtain ⟨I, rfl⟩ := hZ
  exact ⟨_, l45p_set_eq_zeroLocus τ I⟩

theorem l45p_irred_image (τ : M ≃ₐ[𝔽] M) {n : ℕ} {W : Set (Fin n → M)}
    (hW : Var.IsIrredOver M M W) : Var.IsIrredOver M M (l45pSet τ W) := by
  refine ⟨l45p_closed_image τ hW.1, hW.2.1.image (l45pPt τ), ?_⟩
  have hI : vanishingIdeal M (l45pSet τ W) =
      (vanishingIdeal M W).comap (MvPolynomial.map (τ.symm.toAlgHom.toRingHom)) := by
    ext g
    rw [Ideal.mem_comap]
    exact l45p_mem_vanishing_image τ W g
  rw [hI]
  exact hW.2.2.comap _

theorem l45p_dim_image (τ : M ≃ₐ[𝔽] M) {n : ℕ} (W : Set (Fin n → M)) :
    Var.dim (l45pSet τ W) = Var.dim W := by
  unfold Var.dim
  have hI : vanishingIdeal M (l45pSet τ W) =
      (vanishingIdeal M W).comap (MvPolynomial.map (τ.symm.toAlgHom.toRingHom)) := by
    ext g
    rw [Ideal.mem_comap]
    exact l45p_mem_vanishing_image τ W g
  rw [hI]
  let e : MvPolynomial (Fin n) M ≃+* MvPolynomial (Fin n) M :=
    MvPolynomial.mapEquiv (Fin n) τ.symm.toRingEquiv
  have hcoe : e.toRingHom = MvPolynomial.map (τ.symm.toAlgHom.toRingHom) := by
    apply RingHom.ext
    intro g
    rfl
  rw [← hcoe]
  have hIJ : vanishingIdeal M W =
      ((vanishingIdeal M W).comap e.toRingHom).map e.toRingHom :=
    (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm
  exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e hIJ)

theorem l45p_set_F (τ : M ≃ₐ[𝔽] M) {n : ℕ} {V : Set (Fin n → M)} (hV : Var.IsClosedOver 𝔽 M V) :
    l45pSet τ V = V := by
  obtain ⟨I, rfl⟩ := hV
  have hiff : ∀ x : Fin n → M, x ∈ zeroLocus M I ↔ l45pPt τ x ∈ zeroLocus M I := by
    intro x
    rw [mem_zeroLocus_iff, mem_zeroLocus_iff]
    simp only [← l45p_aeval_F τ _ x, map_eq_zero_iff _ τ.injective]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).1 hx
  · intro hy
    refine ⟨l45pPt τ.symm y, ?_, l45p_pt_cancel τ y⟩
    rw [hiff, l45p_pt_cancel]
    exact hy

theorem l45p_components_image (τ : M ≃ₐ[𝔽] M) {n : ℕ} {V : Set (Fin n → M)}
    (hV : Var.IsClosedOver 𝔽 M V) {W : Set (Fin n → M)} (hW : W ∈ Var.components V) :
    l45pSet τ W ∈ Var.components V := by
  obtain ⟨hWV, hWirr, hmax⟩ := hW
  refine ⟨?_, l45p_irred_image τ hWirr, ?_⟩
  · calc l45pSet τ W ⊆ l45pSet τ V := Set.image_mono hWV
      _ = V := l45p_set_F τ hV
  · intro C' hC' hC'V hC'irr
    have hsymm : l45pSet τ.symm C' ⊆ V := by
      calc l45pSet τ.symm C' ⊆ l45pSet τ.symm V := Set.image_mono hC'V
        _ = V := l45p_set_F τ.symm hV
    have hWsub : W ⊆ l45pSet τ.symm C' := by
      have := Set.image_mono (f := l45pPt τ.symm) hC'
      unfold l45pSet at this ⊢
      rwa [Set.image_image, show (fun x => l45pPt τ.symm (l45pPt τ x)) = id from
        funext fun x => l45p_pt_symm_cancel τ x, Set.image_id] at this
    have heq := hmax (l45pSet τ.symm C') hWsub hsymm (l45p_irred_image τ.symm hC'irr)
    rw [← heq]
    exact (l45p_set_cancel τ C').symm

theorem l45p_set_zeroLocus_closed {n : ℕ} {Z : Set (Fin n → M)} (hZ : Var.IsClosedOver M M Z) :
    zeroLocus M (vanishingIdeal M Z) = Z := by
  obtain ⟨I, rfl⟩ := hZ
  apply le_antisymm
  · rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    exact zeroLocus_anti_mono I.le_radical
  · exact zeroLocus_vanishingIdeal_le _

/-- Prime avoidance for a finite family of closed sets. -/
theorem l45p_irred_subset_union {n : ℕ} {X : Set (Fin n → M)} (hX : Var.IsIrredOver M M X)
    {C : Set (Set (Fin n → M))} (hCfin : C.Finite) (hCcl : ∀ Y ∈ C, Var.IsClosedOver M M Y)
    (hXs : X ⊆ zeroLocus M (vanishingIdeal M (⋃₀ C))) : ∃ Y ∈ C, X ⊆ Y := by
  classical
  by_contra hno
  push_neg at hno
  have hG : ∀ Y ∈ hCfin.toFinset, ∃ g ∈ vanishingIdeal M Y, g ∉ vanishingIdeal M X := by
    intro Y hY
    rw [Set.Finite.mem_toFinset] at hY
    by_contra hcon
    push_neg at hcon
    apply hno Y hY
    have hsub : vanishingIdeal M Y ≤ vanishingIdeal M X := fun g hg => hcon g hg
    intro x hx
    have h1 : x ∈ zeroLocus M (vanishingIdeal M X) := zeroLocus_vanishingIdeal_le _ hx
    have h2 : zeroLocus M (vanishingIdeal M X) ≤ zeroLocus M (vanishingIdeal M Y) :=
      zeroLocus_anti_mono hsub
    have h3 := l45p_set_zeroLocus_closed (hCcl Y hY)
    rw [h3] at h2
    exact h2 h1
  choose! G hGmem hGnot using hG
  have hprod_union : (∏ Y ∈ hCfin.toFinset, G Y) ∈ vanishingIdeal M (⋃₀ C) := by
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨Y, hYC, hxY⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (i := Y) ((Set.Finite.mem_toFinset hCfin).2 hYC)
    exact (mem_vanishingIdeal_iff.1 (hGmem Y ((Set.Finite.mem_toFinset hCfin).2 hYC))) x hxY
  have hprodX : (∏ Y ∈ hCfin.toFinset, G Y) ∈ vanishingIdeal M X := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    exact (mem_zeroLocus_iff.1 (hXs hx)) _ hprod_union
  have := hX.2.2
  obtain ⟨Y, hY, hGY⟩ := (Ideal.IsPrime.prod_mem_iff).1 hprodX
  exact hGnot Y hY hGY

/-- An `𝔽`-irreducible set contained in a union of two `𝔽`-closed sets lies in one of them. -/
theorem l45p_irred_split {n : ℕ} {V A B : Set (Fin n → M)} (hV : Var.IsIrredOver 𝔽 M V)
    (hA : Var.IsClosedOver 𝔽 M A) (hB : Var.IsClosedOver 𝔽 M B) (hsub : V ⊆ A ∪ B) :
    V ⊆ A ∨ V ⊆ B := by
  classical
  obtain ⟨I', hA'⟩ := hA
  obtain ⟨J', hB'⟩ := hB
  haveI := hV.2.2
  have hmul : vanishingIdeal 𝔽 A * vanishingIdeal 𝔽 B ≤ vanishingIdeal 𝔽 V := by
    rw [Ideal.mul_le]
    intro f hf g hg x hx
    rw [map_mul]
    rcases hsub hx with hxA | hxB
    · rw [mem_vanishingIdeal_iff.1 hf x hxA, zero_mul]
    · rw [mem_vanishingIdeal_iff.1 hg x hxB, mul_zero]
  rcases (Ideal.IsPrime.mul_le hV.2.2).1 hmul with h | h
  · left
    intro x hx
    have hpA : ∀ p ∈ I', p ∈ vanishingIdeal 𝔽 A := by
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [hA'] at hy
      exact mem_zeroLocus_iff.1 hy p hp
    rw [hA']
    rw [mem_zeroLocus_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.1 (h (hpA p hp))) x hx
  · right
    intro x hx
    have hpB : ∀ p ∈ J', p ∈ vanishingIdeal 𝔽 B := by
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro y hy
      rw [hB'] at hy
      exact mem_zeroLocus_iff.1 hy p hp
    rw [hB']
    rw [mem_zeroLocus_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.1 (h (hpB p hp))) x hx

/-- L4-5a2 (iii). Purity: all irreducible components of the `𝔽`-irreducible set `V` have the
dimension of `V`. Route: the `M`-components of `V` are permuted transitively by `Aut(M/𝔽)`
(`𝔽` perfect; `V` is `𝔽`-irreducible), and automorphisms preserve dimension. Open. -/
theorem l45a2_purity {n : ℕ} {V : Set (Fin n → M)} (hV : Var.IsIrredOver 𝔽 M V) :
    ∀ W ∈ Var.components V, Var.dim W = Var.dim V := by
  classical
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  obtain ⟨W0, hW0, hdim0⟩ := Var.exists_component_dim_eq hVc hV.2.1
  have hfinC : (Var.components V).Finite := (Var.components_finite hVc).1
  have hcov : V = ⋃₀ Var.components V := (Var.components_finite hVc).2
  have hCcl : ∀ C ∈ Var.components V, Var.IsClosedOver M M C := fun C hC => hC.2.1.1
  set O : Set (Set (Fin n → M)) :=
    {W | W ∈ Var.components V ∧ ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W} with hO
  set R : Set (Set (Fin n → M)) :=
    {W | W ∈ Var.components V ∧ ¬ ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W} with hR
  have hOfin : O.Finite := hfinC.subset (fun W hW => hW.1)
  have hRfin : R.Finite := hfinC.subset (fun W hW => hW.1)
  have hOcl : ∀ Y ∈ O, Var.IsClosedOver M M Y := fun Y hY => hCcl Y hY.1
  have hRcl : ∀ Y ∈ R, Var.IsClosedOver M M Y := fun Y hY => hCcl Y hY.1
  have hUO_stab : ∀ σ : M ≃ₐ[𝔽] M, ∀ z ∈ ⋃₀ O, l45pPt σ z ∈ ⋃₀ O := by
    rintro σ z ⟨W, hW, hzW⟩
    obtain ⟨hWc, τ, rfl⟩ := hW
    refine ⟨l45pSet σ (l45pSet τ W0), ⟨l45p_components_image σ hV.1 hWc, τ.trans σ,
      (l45p_set_trans τ σ W0).symm⟩, Set.mem_image_of_mem _ hzW⟩
  have hUR_stab : ∀ σ : M ≃ₐ[𝔽] M, ∀ z ∈ ⋃₀ R, l45pPt σ z ∈ ⋃₀ R := by
    rintro σ z ⟨W, ⟨hWc, hnot⟩, hzW⟩
    refine ⟨l45pSet σ W, ⟨l45p_components_image σ hV.1 hWc, ?_⟩, Set.mem_image_of_mem _ hzW⟩
    rintro ⟨ρ, hρ⟩
    apply hnot
    refine ⟨ρ.trans σ.symm, ?_⟩
    rw [← l45p_set_trans ρ σ.symm W0, hρ, l45p_set_symm_cancel]
  have hA : Var.IsClosedOver 𝔽 M (zeroLocus M (vanishingIdeal M (⋃₀ O))) :=
    Var.isClosedOver_closure_of_aut_stable (F := 𝔽) (Ω := M) hUO_stab
  have hB : Var.IsClosedOver 𝔽 M (zeroLocus M (vanishingIdeal M (⋃₀ R))) :=
    Var.isClosedOver_closure_of_aut_stable (F := 𝔽) (Ω := M) hUR_stab
  have hVsub : V ⊆ zeroLocus M (vanishingIdeal M (⋃₀ O)) ∪ zeroLocus M (vanishingIdeal M (⋃₀ R)) := by
    intro x hx
    have hx' := hx
    rw [hcov] at hx'
    obtain ⟨C, hC, hxC⟩ := hx'
    by_cases hCO : ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = C
    · exact Or.inl (zeroLocus_vanishingIdeal_le _ (show x ∈ ⋃₀ O from ⟨C, ⟨hC, hCO⟩, hxC⟩))
    · exact Or.inr (zeroLocus_vanishingIdeal_le _ (show x ∈ ⋃₀ R from ⟨C, ⟨hC, hCO⟩, hxC⟩))
  have hsplit := l45p_irred_split hV hA hB hVsub
  have hall : ∀ W ∈ Var.components V, ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W := by
    rcases hsplit with hVA | hVB
    · intro W hW
      obtain ⟨W'', hW''O, hWW''⟩ := l45p_irred_subset_union hW.2.1 hOfin hOcl
        (fun x hx => hVA (hW.1 hx))
      have heq : W'' = W := hW.2.2 W'' hWW'' hW''O.1.1 hW''O.1.2.1
      obtain ⟨τ, hτ⟩ := hW''O.2
      exact ⟨τ, hτ.trans heq⟩
    · intro W hW
      exfalso
      obtain ⟨W'', hW''R, hW0W''⟩ := l45p_irred_subset_union hW0.2.1 hRfin hRcl
        (fun x hx => hVB (hW0.1 hx))
      have heq : W'' = W0 := hW0.2.2 W'' hW0W'' hW''R.1.1 hW''R.1.2.1
      apply hW''R.2
      exact ⟨(AlgEquiv.refl : M ≃ₐ[𝔽] M), by rw [heq, l45p_set_refl]⟩
  intro W hW
  obtain ⟨τ, rfl⟩ := hall W hW
  rw [l45p_dim_image, hdim0]

/-- L4-5a2 helper (`𝔽`-density gives `M`-density). Let `Z ⊆ M^n` be stable under the coordinatewise
action of `Aut(M/𝔽)` and carry no nonzero `𝔽`-polynomial. Then no nonzero `M`-polynomial vanishes on
`Z`. Route: the `M`-closure of `Z` is `𝔽`-closed (`isClosedOver_closure_of_aut_stable`), so it is
`zeroLocus M I` for an `𝔽`-ideal `I`; `I` vanishes on `Z`, hence `I = ⊥`, so the closure is all of
`M^n`, and a polynomial vanishing everywhere is zero (`MvPolynomial.funext`). -/
theorem l45a2_mdense {n : ℕ} {Z : Set (Fin n → M)}
    (hZ : ∀ τ : M ≃ₐ[𝔽] M, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z)
    (hF : ∀ P : MvPolynomial (Fin n) 𝔽, (∀ z ∈ Z, aeval z P = 0) → P = 0) :
    ∀ Q : MvPolynomial (Fin n) M, (∀ z ∈ Z, aeval z Q = 0) → Q = 0 := by
  intro Q hQ
  obtain ⟨I, hI⟩ := Var.isClosedOver_closure_of_aut_stable (F := 𝔽) (Ω := M) hZ
  have hZcl : Z ⊆ zeroLocus M (vanishingIdeal M Z) := zeroLocus_vanishingIdeal_le _
  have hIbot : I = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot]
    apply hF f
    intro z hz
    have hz' : z ∈ zeroLocus M I := by
      rw [← hI]
      exact hZcl hz
    exact mem_zeroLocus_iff.1 hz' f hf
  have htop : ∀ x : Fin n → M, x ∈ zeroLocus M (vanishingIdeal M Z) := by
    intro x
    rw [hI, mem_zeroLocus_iff]
    intro f hf
    rw [hIbot, Ideal.mem_bot] at hf
    rw [hf, map_zero]
  have hQv : Q ∈ vanishingIdeal M Z := mem_vanishingIdeal_iff.2 hQ
  apply MvPolynomial.funext
  intro x
  simpa [MvPolynomial.coe_aeval_eq_eval] using mem_zeroLocus_iff.1 (htop x) Q hQv

/-- L4-5a2 helper (transitivity of `Aut(M/𝔽)` on components). The `M`-components of the
`𝔽`-irreducible `V` are permuted transitively by `Aut(M/𝔽)`. Route as in `l45a2_purity`: the
components are split into the orbit of `W0` and its complement, both finite unions of `𝔽`-closed
sets; the split `V ⊆ A ∪ B` is decided by `l45p_irred_split`. -/
theorem l45a2_comp_conj {n : ℕ} {V : Set (Fin n → M)} (hV : Var.IsIrredOver 𝔽 M V)
    {W0 : Set (Fin n → M)} (hW0 : W0 ∈ Var.components V) :
    ∀ W ∈ Var.components V, ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W := by
  classical
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  have hfinC : (Var.components V).Finite := (Var.components_finite hVc).1
  have hcov : V = ⋃₀ Var.components V := (Var.components_finite hVc).2
  have hCcl : ∀ C ∈ Var.components V, Var.IsClosedOver M M C := fun C hC => hC.2.1.1
  set O : Set (Set (Fin n → M)) :=
    {W | W ∈ Var.components V ∧ ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W} with hO
  set R : Set (Set (Fin n → M)) :=
    {W | W ∈ Var.components V ∧ ¬ ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = W} with hR
  have hOfin : O.Finite := hfinC.subset (fun W hW => hW.1)
  have hRfin : R.Finite := hfinC.subset (fun W hW => hW.1)
  have hOcl : ∀ Y ∈ O, Var.IsClosedOver M M Y := fun Y hY => hCcl Y hY.1
  have hRcl : ∀ Y ∈ R, Var.IsClosedOver M M Y := fun Y hY => hCcl Y hY.1
  have hUO_stab : ∀ σ : M ≃ₐ[𝔽] M, ∀ z ∈ ⋃₀ O, l45pPt σ z ∈ ⋃₀ O := by
    rintro σ z ⟨W, hW, hzW⟩
    obtain ⟨hWc, τ, rfl⟩ := hW
    refine ⟨l45pSet σ (l45pSet τ W0), ⟨l45p_components_image σ hV.1 hWc, τ.trans σ,
      (l45p_set_trans τ σ W0).symm⟩, Set.mem_image_of_mem _ hzW⟩
  have hUR_stab : ∀ σ : M ≃ₐ[𝔽] M, ∀ z ∈ ⋃₀ R, l45pPt σ z ∈ ⋃₀ R := by
    rintro σ z ⟨W, ⟨hWc, hnot⟩, hzW⟩
    refine ⟨l45pSet σ W, ⟨l45p_components_image σ hV.1 hWc, ?_⟩, Set.mem_image_of_mem _ hzW⟩
    rintro ⟨ρ, hρ⟩
    apply hnot
    refine ⟨ρ.trans σ.symm, ?_⟩
    rw [← l45p_set_trans ρ σ.symm W0, hρ, l45p_set_symm_cancel]
  have hA : Var.IsClosedOver 𝔽 M (zeroLocus M (vanishingIdeal M (⋃₀ O))) :=
    Var.isClosedOver_closure_of_aut_stable (F := 𝔽) (Ω := M) hUO_stab
  have hB : Var.IsClosedOver 𝔽 M (zeroLocus M (vanishingIdeal M (⋃₀ R))) :=
    Var.isClosedOver_closure_of_aut_stable (F := 𝔽) (Ω := M) hUR_stab
  have hVsub : V ⊆ zeroLocus M (vanishingIdeal M (⋃₀ O)) ∪
      zeroLocus M (vanishingIdeal M (⋃₀ R)) := by
    intro x hx
    have hx' := hx
    rw [hcov] at hx'
    obtain ⟨C, hC, hxC⟩ := hx'
    by_cases hCO : ∃ τ : M ≃ₐ[𝔽] M, l45pSet τ W0 = C
    · exact Or.inl (zeroLocus_vanishingIdeal_le _ (show x ∈ ⋃₀ O from ⟨C, ⟨hC, hCO⟩, hxC⟩))
    · exact Or.inr (zeroLocus_vanishingIdeal_le _ (show x ∈ ⋃₀ R from ⟨C, ⟨hC, hCO⟩, hxC⟩))
  have hsplit := l45p_irred_split hV hA hB hVsub
  rcases hsplit with hVA | hVB
  · intro W hW
    obtain ⟨W'', hW''O, hWW''⟩ := l45p_irred_subset_union hW.2.1 hOfin hOcl
      (fun x hx => hVA (hW.1 hx))
    have heq : W'' = W := hW.2.2 W'' hWW'' hW''O.1.1 hW''O.1.2.1
    obtain ⟨τ, hτ⟩ := hW''O.2
    exact ⟨τ, hτ.trans heq⟩
  · exfalso
    obtain ⟨W'', hW''R, hW0W''⟩ := l45p_irred_subset_union hW0.2.1 hRfin hRcl
      (fun x hx => hVB (hW0.1 hx))
    have heq : W'' = W0 := hW0.2.2 W'' hW0W'' hW''R.1.1 hW''R.1.2.1
    apply hW''R.2
    exact ⟨(AlgEquiv.refl : M ≃ₐ[𝔽] M), by rw [heq, l45p_set_refl]⟩

/-- L4-5a2 helper (dominance of components). Each component `W` of the `𝔽`-irreducible `V` is
dominant over the marking space over `M`. Route: `δ(V)` is dense (`MarkDominant`); the components are
permuted transitively by `Aut(M/𝔽)` (`l45a2_purity`), and the closures of their `δ`-images cover
`𝔸^{h+1}`, which is irreducible, so one image is dense and conjugation transports density to all of
them. Proved (sub-helper of `l45a2_generic_point`). -/
theorem l45a2_comp_dominant (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {W : Set (Fin S.m → M)}
    (hW : W ∈ Var.components V) :
    ∀ P : MvPolynomial (Fin (S.h + 1)) M,
      (∀ x ∈ W, aeval (fun i => x (S.mark i)) P = 0) → P = 0 := by
  classical
  intro P hP
  haveI : Nonempty (M ≃ₐ[𝔽] M) := ⟨AlgEquiv.refl⟩
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  have hfinC : (Var.components V).Finite := (Var.components_finite hVc).1
  have hcov : V = ⋃₀ Var.components V := (Var.components_finite hVc).2
  choose! τf hτf using l45a2_comp_conj hV hW
  -- the marking image of `V` is `Aut(M/𝔽)`-stable and carries no nonzero `𝔽`-polynomial
  have hZ : ∀ τ : M ≃ₐ[𝔽] M, ∀ z ∈ (fun x : Fin S.m → M => fun i => x (S.mark i)) '' V,
      (fun i => τ (z i)) ∈ (fun x : Fin S.m → M => fun i => x (S.mark i)) '' V := by
    rintro τ z ⟨x, hx, rfl⟩
    have h1 : l45pPt τ x ∈ l45pSet τ V := Set.mem_image_of_mem _ hx
    rw [l45p_set_F τ hV.1] at h1
    exact ⟨l45pPt τ x, h1, rfl⟩
  have hF : ∀ P' : MvPolynomial (Fin (S.h + 1)) 𝔽,
      (∀ z ∈ (fun x : Fin S.m → M => fun i => x (S.mark i)) '' V, aeval z P' = 0) → P' = 0 := by
    intro P' hP'
    exact hdom P' (fun x hx => hP' _ ⟨x, hx, rfl⟩)
  have hD := l45a2_mdense hZ hF
  -- the product of the transported polynomials vanishes on `δ(V)`
  have hprod : (∏ C ∈ hfinC.toFinset, MvPolynomial.map ((τf C).toAlgHom.toRingHom) P) = 0 := by
    apply hD
    rintro z ⟨x, hx, rfl⟩
    have hx' : x ∈ ⋃₀ Var.components V := hcov ▸ hx
    obtain ⟨C, hC, hxC⟩ := hx'
    rw [map_prod]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset hfinC).2 hC) ?_
    rw [← hτf C hC] at hxC
    obtain ⟨y, hy, rfl⟩ := hxC
    show aeval (l45pPt (τf C) (fun i => y (S.mark i)))
      (MvPolynomial.map ((τf C).toAlgHom.toRingHom) P) = 0
    rw [l45p_aeval_pt, l45p_symm_map_map, hP y hy, map_zero]
  rw [Finset.prod_eq_zero_iff] at hprod
  obtain ⟨C, _, h0⟩ := hprod
  exact MvPolynomial.map_injective _ (τf C).injective (h0.trans (map_zero _).symm)

/-- L4-5c2 helper: the coordinate map `𝔽[δ] → 𝔽[x] / I_𝔽(V)`, `δ_i ↦ x_{mark i}`. -/
noncomputable def l45cMarkRing (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    MvPolynomial (Fin (S.h + 1)) 𝔽 →+* MvPolynomial (Fin S.m) 𝔽 ⧸
      MvPolynomial.vanishingIdeal 𝔽 V :=
  (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)).comp
    (MvPolynomial.aeval (fun i => MvPolynomial.X (S.mark i))).toRingHom

/-- In the spectrum of a domain, a constructible set containing the generic point contains a
principal open neighborhood of that point. -/
private lemma primeSpectrum_exists_basicOpen_subset_of_constructible
    {R : Type*} [CommRing R] [IsDomain R] {s : Set (PrimeSpectrum R)}
    (hs : Topology.IsConstructible s) (hbot : (⊥ : PrimeSpectrum R) ∈ s) :
    ∃ g : R, g ≠ 0 ∧ ∀ P : PrimeSpectrum R, g ∉ P.asIdeal → P ∈ s := by
  obtain ⟨D, hDs⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  rw [← hDs] at hbot
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hbot
  obtain ⟨C, hC, hbotC⟩ := hbot
  change (⊥ : PrimeSpectrum R) ∈
    (PrimeSpectrum.zeroLocus (Set.range C.g) \ PrimeSpectrum.zeroLocus {C.f}) at hbotC
  rw [Set.mem_diff, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hbotC
  refine ⟨C.f, ?_, ?_⟩
  · intro hf
    apply hbotC.2
    simp [hf]
  · intro P hP
    have hPC : P ∈ C.toSet := by
      change P ∈ (PrimeSpectrum.zeroLocus (Set.range C.g) \ PrimeSpectrum.zeroLocus {C.f})
      rw [Set.mem_diff, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus]
      constructor
      · intro g hg
        have : g ∈ (⊥ : Ideal R) := hbotC.1 hg
        have hg0 : g = 0 := by simpa using this
        simpa [hg0]
      · intro hf
        exact hP (hf (by simp))
    rw [← hDs]
    exact Set.mem_iUnion₂.mpr ⟨C, hC, hPC⟩

/-- L4-5c2 helper (Chevalley, generic point). Route: `𝔽[x] / I_𝔽(V)` is a domain (`hV`), and
`l45cMarkRing` is injective exactly when `MarkDominant` holds (a `𝔽`-polynomial in the marking
variables vanishing on `V` is zero), so the generic point of `Spec 𝔽[δ]` lies in the image of
`Spec`. The image is constructible (Mathlib `PrimeSpectrum.isConstructible_comap_image`, the
hypotheses being finite presentation of `l45cMarkRing`, a finite type `𝔽`-algebra over a
polynomial ring), and a constructible set containing the generic point of an irreducible
noetherian space contains a nonempty open set `D(g)`. -/
theorem l45c2_generic_open (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) :
    ∃ g : MvPolynomial (Fin (S.h + 1)) 𝔽, g ≠ 0 ∧
      ∀ P : PrimeSpectrum (MvPolynomial (Fin (S.h + 1)) 𝔽), g ∉ P.asIdeal →
        ∃ Q : PrimeSpectrum (MvPolynomial (Fin S.m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V),
          PrimeSpectrum.comap (l45cMarkRing S V) Q = P := by
  classical
  let I := MvPolynomial.vanishingIdeal 𝔽 V
  let A := MvPolynomial (Fin (S.h + 1)) 𝔽
  let B := MvPolynomial (Fin S.m) 𝔽 ⧸ I
  let f : A →+* B := l45cMarkRing S V
  letI : I.IsPrime := hV.2.2
  letI : Algebra A B := f.toAlgebra
  have hAlgebraMap : algebraMap A B = f := rfl
  have hinj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext p
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hp
      apply hdom p
      intro x hx
      have hmem : MvPolynomial.aeval (fun i => MvPolynomial.X (S.mark i)) p ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa [f, l45cMarkRing, I] using hp
      have hval := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hx
      rw [MvPolynomial.comp_aeval_apply] at hval
      simpa using hval
    · rintro rfl
      simp
  let e : MvPolynomial (Fin S.m) A →ₐ[A] B :=
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
  have hcomp : e.toRingHom.comp (MvPolynomial.map (algebraMap 𝔽 A)) =
      Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C]
      calc
        e (MvPolynomial.C ((algebraMap 𝔽 A) a)) =
            algebraMap A B ((algebraMap 𝔽 A) a) := by
              rw [MvPolynomial.C_eq_algebraMap, e.commutes]
        _ = f ((algebraMap 𝔽 A) a) := by rw [hAlgebraMap]
        _ = Ideal.Quotient.mk I (MvPolynomial.C a) := by
              change Ideal.Quotient.mk I
                (MvPolynomial.bind₁ (fun i => MvPolynomial.X (S.mark i)) (MvPolynomial.C a)) = _
              rw [MvPolynomial.bind₁_C_right]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X]
      simp [e, I, A, B]
  have he : Function.Surjective e := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨MvPolynomial.map (algebraMap 𝔽 A) p, ?_⟩
    change e (MvPolynomial.map (algebraMap 𝔽 A) p) = Ideal.Quotient.mk I p
    rw [← hcomp]
    rfl
  have heft : e.toRingHom.FiniteType := RingHom.FiniteType.of_surjective e.toRingHom he
  have hCft : (MvPolynomial.C : A →+* MvPolynomial (Fin S.m) A).FiniteType := by
    rw [MvPolynomial.C_eq_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : f.FiniteType := by
    have hcompft := RingHom.FiniteType.comp heft hCft
    have heq : e.toRingHom.comp (MvPolynomial.C : A →+* MvPolynomial (Fin S.m) A) = f := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change e (algebraMap A (MvPolynomial (Fin S.m) A) (algebraMap 𝔽 A a)) =
          f (algebraMap 𝔽 A a)
        exact (e.commutes (algebraMap 𝔽 A a)).trans (by rw [hAlgebraMap])
      · intro i
        change e (algebraMap A (MvPolynomial (Fin S.m) A) (MvPolynomial.X i)) =
          f (MvPolynomial.X i)
        exact (e.commutes (MvPolynomial.X i)).trans (by rw [hAlgebraMap])
    rw [← heq]
    exact hcompft
  have hfp : f.FinitePresentation := (RingHom.FinitePresentation.of_finiteType).mp hft
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f)) :=
    PrimeSpectrum.isConstructible_range_comap hfp
  have hbot : (⊥ : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap f) := by
    refine ⟨⊥, ?_⟩
    apply PrimeSpectrum.ext
    simp [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot (f := f)).mp hinj]
  obtain ⟨g, hg, hopen⟩ := primeSpectrum_exists_basicOpen_subset_of_constructible hcons hbot
  refine ⟨g, hg, ?_⟩
  intro P hP
  obtain ⟨Q, hQ⟩ := hopen P hP
  exact ⟨Q, hQ⟩

open scoped TensorProduct


/-- L4-5c2b helper (Zariski). Zariski: a nonzero finitely generated `K`-algebra maps to an algebraically closed field
extending `K`. -/
theorem l45c2b_zariski {K B M : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [Algebra.FiniteType K B] [Field M] [IsAlgClosed M] [Algebra K M] :
    Nonempty (B →ₐ[K] M) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  haveI := hm
  letI : Field (B ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType K (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  haveI : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  haveI : Algebra.IsAlgebraic K (B ⧸ m) := inferInstance
  exact ⟨(IsAlgClosed.lift (R := K) (S := B ⧸ m) (M := M)).comp (Ideal.Quotient.mkₐ K m)⟩

/-- L4-5c2b helper (extension). Extension of an injective `𝔽`-map `R → M` (`M` algebraically closed) to a `𝔽`-map on a
domain `D` containing `R`, with `D` finitely generated over `𝔽`. -/
theorem l45c2b_core {𝔽 R D M : Type*} [Field 𝔽] [CommRing R] [IsDomain R] [CommRing D] [IsDomain D]
    [Field M] [IsAlgClosed M] [Algebra 𝔽 R] [Algebra 𝔽 D] [Algebra 𝔽 M]
    [Algebra.FiniteType 𝔽 D] (ι : R →+* D) (ψ : R →ₐ[𝔽] M) (hψ : Function.Injective ψ)
    (hι : Function.Injective ι) (hιF : ∀ c : 𝔽, ι (algebraMap 𝔽 R c) = algebraMap 𝔽 D c) :
    ∃ χ : D →ₐ[𝔽] M, ∀ r : R, χ (ι r) = ψ r := by
  letI : Algebra R D := ι.toAlgebra
  haveI : IsScalarTower 𝔽 R D := IsScalarTower.of_algebraMap_eq (fun c => (hιF c).symm)
  have hι' : Function.Injective (algebraMap R D) := hι
  letI : Algebra R M := (ψ : R →+* M).toAlgebra
  have hψR : Function.Injective (Algebra.ofId R M) := hψ
  let κ : FractionRing R →ₐ[R] M := IsFractionRing.liftAlgHom (g := Algebra.ofId R M) hψR
  letI : Algebra (FractionRing R) M := (κ : FractionRing R →+* M).toAlgebra
  haveI : IsScalarTower R (FractionRing R) M := IsScalarTower.of_algebraMap_eq (fun r => (κ.commutes r).symm)
  haveI : Algebra.FiniteType R D := Algebra.FiniteType.of_restrictScalars_finiteType 𝔽 R D
  haveI : Nontrivial (FractionRing R ⊗[R] D) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain R (FractionRing R) D
      (IsFractionRing.injective R (FractionRing R)) hι'
  obtain ⟨f⟩ := l45c2b_zariski (K := FractionRing R) (B := FractionRing R ⊗[R] D) (M := M)
  let χ0 : D →+* M := (f : (FractionRing R ⊗[R] D) →+* M).comp
    (Algebra.TensorProduct.includeRight : D →ₐ[R] FractionRing R ⊗[R] D).toRingHom
  have hχ0 : ∀ r : R, χ0 (algebraMap R D r) = ψ r := by
    intro r
    have h1 : (Algebra.TensorProduct.includeRight : D →ₐ[R] FractionRing R ⊗[R] D)
        (algebraMap R D r) = algebraMap (FractionRing R) (FractionRing R ⊗[R] D)
          (algebraMap R (FractionRing R) r) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing R ⊗[R] D) r]
    change f ((Algebra.TensorProduct.includeRight : D →ₐ[R] FractionRing R ⊗[R] D)
      (algebraMap R D r)) = ψ r
    rw [h1, f.commutes]
    exact κ.commutes r
  refine ⟨{ toRingHom := χ0, commutes' := ?_ }, hχ0⟩
  intro c
  rw [IsScalarTower.algebraMap_apply 𝔽 R D c]
  exact (hχ0 _).trans (ψ.commutes c)

/-- L4-5c2b helper: the coordinate map `𝔽[δ] → 𝔽[x] / I_𝔽(V)` (as `l45cMarkRing`). -/
noncomputable def l45c2b_markRing {𝔽 M : Type*} [Field 𝔽] [Field M] [Algebra 𝔽 M] {n m : ℕ}
    (mark : Fin n → Fin m) (V : Set (Fin m → M)) :
    MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V :=
  (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)).comp
    (MvPolynomial.aeval (fun i => MvPolynomial.X (mark i))).toRingHom

set_option synthInstance.maxHeartbeats 400000 in
/-- L4-5c2b helper (point over a prime). Route: a prime `Q` over `ker(ev_{δ₀})` gives a domain
`D = A/Q` containing `R = 𝔽[δ]/ker`; the extension to `M` (`l45c2b_core`) gives `χ : D → M` over `ψ`,
whose coordinates give `x ∈ V` with `δ(x) = δ₀`. -/
theorem l45c2b_point {𝔽 M : Type*} [Field 𝔽] [Field M] [IsAlgClosed M] [Algebra 𝔽 M]
    {n m : ℕ} (mark : Fin n → Fin m) (V : Set (Fin m → M))
    (hV : ∃ I : Ideal (MvPolynomial (Fin m) 𝔽), V = MvPolynomial.zeroLocus M I)
    (δ₀ : Fin n → M)
    (Q : PrimeSpectrum (MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V))
    (hQ : PrimeSpectrum.comap (l45c2b_markRing (𝔽 := 𝔽) mark V) Q =
      ⟨RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M).toRingHom,
        RingHom.ker_isPrime _⟩) :
    ∃ x ∈ V, ∀ i, x (mark i) = δ₀ i := by
  obtain ⟨I, hI⟩ := hV
  haveI hPp : (RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  haveI : Q.asIdeal.IsPrime := Q.isPrime
  have hcomap : Ideal.comap (l45c2b_markRing (𝔽 := 𝔽) mark V) Q.asIdeal =
      RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M).toRingHom := by
    have := congrArg PrimeSpectrum.asIdeal hQ
    simpa [PrimeSpectrum.comap_asIdeal] using this
  let P := RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M).toRingHom
  let ψ : (MvPolynomial (Fin n) 𝔽 ⧸ P) →ₐ[𝔽] M :=
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval δ₀) (fun a ha => RingHom.mem_ker.mp ha)
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker.mpr ha
  let ι : (MvPolynomial (Fin n) 𝔽 ⧸ P) →+* (MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V) ⧸ Q.asIdeal :=
    Ideal.Quotient.lift P ((Ideal.Quotient.mk Q.asIdeal).comp (l45c2b_markRing (𝔽 := 𝔽) mark V))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by
        have h : a ∈ Ideal.comap (l45c2b_markRing (𝔽 := 𝔽) mark V) Q.asIdeal := by
          rw [hcomap]; exact ha
        exact h))
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h1 : l45c2b_markRing (𝔽 := 𝔽) mark V b ∈ Q.asIdeal := by
      have : (Ideal.Quotient.mk Q.asIdeal) (l45c2b_markRing (𝔽 := 𝔽) mark V b) = 0 := by
        simpa [ι] using ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have h2 : b ∈ Ideal.comap (l45c2b_markRing (𝔽 := 𝔽) mark V) Q.asIdeal := h1
    rw [hcomap] at h2
    exact h2
  have hιF : ∀ c : 𝔽, ι (algebraMap 𝔽 (MvPolynomial (Fin n) 𝔽 ⧸ P) c) =
      algebraMap 𝔽 ((MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V) ⧸ Q.asIdeal) c := by
    intro c
    simp only [ι, Ideal.Quotient.lift_mk, RingHom.comp_apply, l45c2b_markRing]
    rw [show algebraMap 𝔽 (MvPolynomial (Fin n) 𝔽 ⧸ P) c = Ideal.Quotient.mk P (MvPolynomial.C c) from rfl]
    simp [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    rfl
  haveI : Algebra.FiniteType 𝔽 (MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ 𝔽 _) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType 𝔽 ((MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V) ⧸ Q.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ 𝔽 _) Ideal.Quotient.mk_surjective
  obtain ⟨χ, hχ⟩ := l45c2b_core (𝔽 := 𝔽) (R := MvPolynomial (Fin n) 𝔽 ⧸ P)
    (D := (MvPolynomial (Fin m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V) ⧸ Q.asIdeal) (M := M)
    ι ψ hψinj hιinj hιF
  let g : MvPolynomial (Fin m) 𝔽 →ₐ[𝔽] M :=
    (χ.comp (Ideal.Quotient.mkₐ 𝔽 Q.asIdeal)).comp (Ideal.Quotient.mkₐ 𝔽 (MvPolynomial.vanishingIdeal 𝔽 V))
  let x : Fin m → M := fun j => g (MvPolynomial.X j)
  have key : g = MvPolynomial.aeval x := MvPolynomial.algHom_ext (fun j => by simp [x])
  refine ⟨x, ?_, ?_⟩
  · rw [hI, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hpV : p ∈ MvPolynomial.vanishingIdeal 𝔽 V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      have hyZ : y ∈ MvPolynomial.zeroLocus M I := hI ▸ hy
      exact MvPolynomial.mem_zeroLocus_iff.mp hyZ p hp
    have h0 : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hpV
    have : g p = 0 := by simp [g, h0]
    rw [← key]
    exact this
  · intro i
    have h1 : (Ideal.Quotient.mk Q.asIdeal) (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (mark i))) =
        ι (Ideal.Quotient.mk (RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] M).toRingHom) (MvPolynomial.X i)) := by
      have hl : ι (Ideal.Quotient.mk P (MvPolynomial.X i)) =
          Ideal.Quotient.mk Q.asIdeal (l45c2b_markRing (𝔽 := 𝔽) mark V (MvPolynomial.X i)) := rfl
      rw [hl]
      simp [l45c2b_markRing]
    show χ (Ideal.Quotient.mk Q.asIdeal (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (mark i)))) = δ₀ i
    rw [h1]
    exact (hχ _).trans (by show MvPolynomial.aeval δ₀ (MvPolynomial.X i) = δ₀ i; simp)


/-- L4-5a2c2 helper (Chevalley over an arbitrary base field). The generic-point argument of
`l45c2_generic_open`, for a base field `K` and an arbitrary set `W ⊆ M^m` on which the marking map
`K[δ] → K[x] / I_K(W)` is injective (the hypothesis `hdom`). The image of `Spec` is constructible
(`PrimeSpectrum.isConstructible_range_comap`) and contains the generic point, hence some `D(g)`.
Primality of `I_K(W)` (`hWp`) is used to make the quotient a domain. Proved. -/
theorem l45c2_generic_open_gen {K M : Type*} [Field K] [Field M] [Algebra K M] {n m : ℕ}
    (mark : Fin n → Fin m) (W : Set (Fin m → M))
    (hWp : (MvPolynomial.vanishingIdeal K W).IsPrime)
    (hdom : ∀ P : MvPolynomial (Fin n) K,
      (∀ x ∈ W, aeval (fun i => x (mark i)) P = 0) → P = 0) :
    ∃ g : MvPolynomial (Fin n) K, g ≠ 0 ∧
      ∀ P : PrimeSpectrum (MvPolynomial (Fin n) K), g ∉ P.asIdeal →
        ∃ Q : PrimeSpectrum (MvPolynomial (Fin m) K ⧸ MvPolynomial.vanishingIdeal K W),
          PrimeSpectrum.comap (l45c2b_markRing (𝔽 := K) mark W) Q = P := by
  classical
  let I := MvPolynomial.vanishingIdeal K W
  let A := MvPolynomial (Fin (n)) K
  let B := MvPolynomial (Fin m) K ⧸ I
  let f : A →+* B := l45c2b_markRing (𝔽 := K) mark W
  letI : I.IsPrime := hWp
  letI : Algebra A B := f.toAlgebra
  have hAlgebraMap : algebraMap A B = f := rfl
  have hinj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext p
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hp
      apply hdom p
      intro x hx
      have hmem : MvPolynomial.aeval (fun i => MvPolynomial.X (mark i)) p ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa [f, l45c2b_markRing, I] using hp
      have hval := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hx
      rw [MvPolynomial.comp_aeval_apply] at hval
      simpa using hval
    · rintro rfl
      simp
  let e : MvPolynomial (Fin m) A →ₐ[A] B :=
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (MvPolynomial.X i))
  have hcomp : e.toRingHom.comp (MvPolynomial.map (algebraMap K A)) =
      Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C]
      calc
        e (MvPolynomial.C ((algebraMap K A) a)) =
            algebraMap A B ((algebraMap K A) a) := by
              rw [MvPolynomial.C_eq_algebraMap, e.commutes]
        _ = f ((algebraMap K A) a) := by rw [hAlgebraMap]
        _ = Ideal.Quotient.mk I (MvPolynomial.C a) := by
              change Ideal.Quotient.mk I
                (MvPolynomial.bind₁ (fun i => MvPolynomial.X (mark i)) (MvPolynomial.C a)) = _
              rw [MvPolynomial.bind₁_C_right]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X]
      simp [e, I, A, B]
  have he : Function.Surjective e := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨MvPolynomial.map (algebraMap K A) p, ?_⟩
    change e (MvPolynomial.map (algebraMap K A) p) = Ideal.Quotient.mk I p
    rw [← hcomp]
    rfl
  have heft : e.toRingHom.FiniteType := RingHom.FiniteType.of_surjective e.toRingHom he
  have hCft : (MvPolynomial.C : A →+* MvPolynomial (Fin m) A).FiniteType := by
    rw [MvPolynomial.C_eq_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : f.FiniteType := by
    have hcompft := RingHom.FiniteType.comp heft hCft
    have heq : e.toRingHom.comp (MvPolynomial.C : A →+* MvPolynomial (Fin m) A) = f := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change e (algebraMap A (MvPolynomial (Fin m) A) (algebraMap K A a)) =
          f (algebraMap K A a)
        exact (e.commutes (algebraMap K A a)).trans (by rw [hAlgebraMap])
      · intro i
        change e (algebraMap A (MvPolynomial (Fin m) A) (MvPolynomial.X i)) =
          f (MvPolynomial.X i)
        exact (e.commutes (MvPolynomial.X i)).trans (by rw [hAlgebraMap])
    rw [← heq]
    exact hcompft
  have hfp : f.FinitePresentation := (RingHom.FinitePresentation.of_finiteType).mp hft
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f)) :=
    PrimeSpectrum.isConstructible_range_comap hfp
  have hbot : (⊥ : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap f) := by
    refine ⟨⊥, ?_⟩
    apply PrimeSpectrum.ext
    simp [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot (f := f)).mp hinj]
  obtain ⟨g, hg, hopen⟩ := primeSpectrum_exists_basicOpen_subset_of_constructible hcons hbot
  refine ⟨g, hg, ?_⟩
  intro P hP
  obtain ⟨Q, hQ⟩ := hopen P hP
  exact ⟨Q, hQ⟩

/-- L4-5a2c2b helper (stability from a field of definition, proved). If `W = Z(I)` in `M^n` for an
ideal `I` with coefficients in an intermediate field `E`, then every `𝔽`-automorphism `τ` of `M`
fixing `E` pointwise maps `W` onto itself. Proof: `τ` commutes with evaluation of `E`-polynomials
at points of `M` (`MvPolynomial.comp_aeval`), so `τ` maps zeros of `I` to zeros of `I`, and the
same holds for `τ⁻¹`, which also fixes `E`. -/
theorem l45a2c2b_stable_of_defined_over {n : ℕ} (E : IntermediateField 𝔽 M)
    (I : Ideal (MvPolynomial (Fin n) E)) {W : Set (Fin n → M)}
    (hW : W = MvPolynomial.zeroLocus M I) (τ : M ≃ₐ[𝔽] M) (hτ : ∀ e : E, τ e = e) :
    l45pSet τ W = W := by
  subst hW
  have hkey : ∀ σ : M ≃ₐ[𝔽] M, (∀ e : E, σ e = e) → ∀ (x : Fin n → M)
      (p : MvPolynomial (Fin n) E), aeval (l45pPt σ x) p = σ (aeval x p) := by
    intro σ hσ x p
    let φ : M →ₐ[E] M :=
      { σ.toRingHom with
        commutes' := fun r => by
          change σ (algebraMap E M r) = algebraMap E M r
          exact hσ r }
    have h := MvPolynomial.comp_aeval (R := E) (f := x) φ
    have h2 := congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] M => g p) h
    simp only [AlgHom.comp_apply] at h2
    exact h2.symm
  have hfwd : ∀ σ : M ≃ₐ[𝔽] M, (∀ e : E, σ e = e) →
      l45pSet σ (MvPolynomial.zeroLocus M I) ⊆ MvPolynomial.zeroLocus M I := by
    intro σ hσ y hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [MvPolynomial.mem_zeroLocus_iff] at hz ⊢
    intro p hp
    rw [hkey σ hσ, hz p hp, map_zero]
  have hinv : ∀ e : E, τ.symm e = e := by
    intro e
    have h := congrArg τ.symm (hτ e)
    rw [AlgEquiv.symm_apply_apply] at h
    exact h.symm
  apply Set.Subset.antisymm (hfwd τ hτ)
  intro y hy
  exact ⟨l45pPt τ.symm y, hfwd τ.symm hinv ⟨y, hy, rfl⟩, l45p_pt_cancel τ y⟩

/-! ### L4-5a2c2b field-of-definition helpers

Route (used by `l45a2c2b_field_of_def_finite` below): `k` is the algebraic closure of `𝔽` in `M`,
an algebraically closed field. The `𝔽`-ideal of `V` is extended to `k`, its minimal primes give
the decomposition `V = ⋃ Z_M(Q)`, prime avoidance selects the `Q` containing `W`, the `M`-irreducibility
of `Z_M(Q)` comes from the primality of `Q M[x]`, and finitely many coefficients define `E`. -/

section FieldOfDefHelpers

variable {K k L : Type*} [Field K] [Field k] [Field L]

/-- Zero loci of an ideal and of its base change agree (`x ∈ Z(J)` iff `x` kills `J` iff `x`
kills the extension of `J`). -/
theorem l45a2c2b_zeroLocus_map {n : ℕ} [Algebra K k] [Algebra k L] [Algebra K L]
    [IsScalarTower K k L] (J : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.zeroLocus L (J.map (MvPolynomial.map (algebraMap K k))) =
      MvPolynomial.zeroLocus L J := by
  ext x
  simp only [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx p hp
    have h := hx (MvPolynomial.map (algebraMap K k) p) (Ideal.mem_map_of_mem _ hp)
    rwa [MvPolynomial.aeval_map_algebraMap] at h
  · intro hx
    have hle : J.map (MvPolynomial.map (algebraMap K k)) ≤
        RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show MvPolynomial.aeval x (MvPolynomial.map (algebraMap K k) p) = 0
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hx p hp
    intro q hq
    exact RingHom.mem_ker.mp (hle hq)

/-! Base-change chain for `l45a2c2b_map_prime`. Copied (definitions and the one lemma they use)
from the private declarations of `Varieties/DegreeFacts.lean` (`polyBaseChangeEquiv`,
`quotientTensorPolyEquiv`, `quotientPolyBaseEquiv`, `baseChangeQuotEquiv`,
`map_prime_of_isAlgClosed`), renamed here because those are `private`. -/

private noncomputable def l45a2c2b_mp_polyBaseChangeEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} :
    MvPolynomial (Fin m) K ⊗[K] L ≃+* MvPolynomial (Fin m) L :=
  (Algebra.TensorProduct.comm K (MvPolynomial (Fin m) K) L).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv K L).toRingEquiv

private lemma l45a2c2b_mp_polyBaseChangeEquiv_tmul_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (q : MvPolynomial (Fin m) K) :
    l45a2c2b_mp_polyBaseChangeEquiv (K := K) (L := L) (m := m) (q ⊗ₜ[K] (1 : L)) =
      MvPolynomial.map (algebraMap K L) q := by
  change (MvPolynomial.algebraTensorAlgEquiv K L)
    ((Algebra.TensorProduct.comm K (MvPolynomial (Fin m) K) L)
      (q ⊗ₜ[K] (1 : L))) = _
  rw [Algebra.TensorProduct.comm_tmul]
  rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) K L) ((1 : L) ⊗ₜ[K] q) =
      (1 : L) • MvPolynomial.map (algebraMap K L) q from
    MvPolynomial.algebraTensorAlgEquiv_tmul (R := K) (A := L) (σ := Fin m) (1 : L) q]
  simp

private noncomputable def l45a2c2b_mp_quotientTensorPolyEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    (MvPolynomial (Fin m) K ⧸ p) ⊗[K] L ≃+*
      (MvPolynomial (Fin m) K ⊗[K] L) ⧸
        p.map (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := L)
    (A := MvPolynomial (Fin m) K) p).toRingEquiv

private lemma l45a2c2b_mp_quotientTensorPolyEquiv_mk_tmul_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (q : MvPolynomial (Fin m) K) :
    l45a2c2b_mp_quotientTensorPolyEquiv (L := L) p
        (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) =
      Ideal.Quotient.mk _ (q ⊗ₜ[K] (1 : L)) := by
  change (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := L)
    (A := MvPolynomial (Fin m) K) p)
      (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) = _
  rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul]

private lemma l45a2c2b_mp_polyBaseChangeEquiv_comp_algebraMap {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} :
    (l45a2c2b_mp_polyBaseChangeEquiv (K := K) (L := L) (m := m)).toRingHom.comp
        (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) =
      MvPolynomial.map (algebraMap K L) := by
  apply RingHom.ext
  intro q
  have h1 : algebraMap (MvPolynomial (Fin m) K)
      (MvPolynomial (Fin m) K ⊗[K] L) q = q ⊗ₜ[K] (1 : L) := rfl
  rw [RingHom.comp_apply, h1]
  exact l45a2c2b_mp_polyBaseChangeEquiv_tmul_one q

private noncomputable def l45a2c2b_mp_quotientPolyBaseEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    (MvPolynomial (Fin m) K ⊗[K] L) ⧸
        p.map (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) ≃+*
      (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) := by
  have hmap : p.map (MvPolynomial.map (algebraMap K L)) =
      (p.map (algebraMap (MvPolynomial (Fin m) K)
        (MvPolynomial (Fin m) K ⊗[K] L))).map (l45a2c2b_mp_polyBaseChangeEquiv).toRingHom := by
    rw [Ideal.map_map, l45a2c2b_mp_polyBaseChangeEquiv_comp_algebraMap (K := K) (L := L) (m := m)]
  exact Ideal.quotientEquiv _ _ l45a2c2b_mp_polyBaseChangeEquiv hmap

private noncomputable def l45a2c2b_mp_baseChangeQuotEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    L ⊗[K] (MvPolynomial (Fin m) K ⧸ p) ≃+*
      (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) :=
  (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv.trans
    ((l45a2c2b_mp_quotientTensorPolyEquiv (L := L) p).trans
      (l45a2c2b_mp_quotientPolyBaseEquiv (L := L) p))

set_option maxHeartbeats 1000000 in
/-- Extension of a prime `Q` of `k[x]` to `L[x]` is prime, for `k` algebraically closed (the
proof is that of the private `map_prime_of_isAlgClosed` in `Varieties/DegreeFacts.lean`): `L ⊗_k
k[x]/Q` is a domain by `TauCeti.isDomain_tensorProduct_of_isAlgClosed`. -/
theorem l45a2c2b_map_prime_proof {n : ℕ} [IsAlgClosed k] [Algebra k L] (Q : Ideal (MvPolynomial (Fin n) k))
    [Q.IsPrime] : (Q.map (MvPolynomial.map (algebraMap k L))).IsPrime := by
  classical
  let e := l45a2c2b_mp_baseChangeQuotEquiv (L := L) Q
  haveI hdom1 : IsDomain ((MvPolynomial (Fin n) k ⧸ Q) ⊗[k] L) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed (K := k)
      (MvPolynomial (Fin n) k ⧸ Q) L
  haveI hdom2 : IsDomain (L ⊗[k] (MvPolynomial (Fin n) k ⧸ Q)) :=
    (Algebra.TensorProduct.comm k L (MvPolynomial (Fin n) k ⧸ Q)).toMulEquiv.isDomain_iff.mpr hdom1
  haveI hdom3 : IsDomain (MvPolynomial (Fin n) L ⧸
      Q.map (MvPolynomial.map (algebraMap k L))) := e.toMulEquiv.isDomain_iff.mp hdom2
  exact (Ideal.Quotient.isDomain_iff_prime (I :=
    Q.map (MvPolynomial.map (algebraMap k L)))).mp hdom3

/-- Extension of a prime ideal of `k[x]` to `L[x]` is prime when `k` is algebraically closed
(`L ⊗_k k[x]/Q` is a domain by `TauCeti.isDomain_tensorProduct_of_isAlgClosed`). -/
theorem l45a2c2b_map_prime {n : ℕ} [IsAlgClosed k] [Algebra k L] (Q : Ideal (MvPolynomial (Fin n) k))
    [Q.IsPrime] : (Q.map (MvPolynomial.map (algebraMap k L))).IsPrime :=
  l45a2c2b_map_prime_proof Q

/-- The zero locus over `L` of a prime `Q` of `k[x]`, with `k` and `L` algebraically closed, is
`L`-irreducible: its vanishing ideal is the prime `Q L[x]`. -/
theorem l45a2c2b_prime_extends {n : ℕ} [IsAlgClosed k] [IsAlgClosed L] [Algebra k L]
    (Q : Ideal (MvPolynomial (Fin n) k)) [Q.IsPrime] :
    (MvPolynomial.vanishingIdeal L (MvPolynomial.zeroLocus L Q)).IsPrime := by
  haveI := ‹Q.IsPrime›
  have hP := l45a2c2b_map_prime (k := k) (L := L) Q
  have hZ := l45a2c2b_zeroLocus_map (K := k) (k := L) (L := L) Q
  rw [← hZ, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact hP

/-- A zero locus over `L` of an ideal of `k[x]` is the union of the zero loci of the finitely
many minimal primes over it (`x` kills `J` iff some minimal prime above `J` is killed by `x`). -/
theorem l45a2c2b_union_minimal {n : ℕ} [Algebra k L] (J : Ideal (MvPolynomial (Fin n) k)) :
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) k)), (∀ Q ∈ Qs, Q.IsPrime) ∧
      MvPolynomial.zeroLocus L J = ⋃ Q ∈ Qs, MvPolynomial.zeroLocus L Q := by
  have hfin := J.finite_minimalPrimes_of_isNoetherianRing
  refine ⟨hfin.toFinset, fun Q hQ => ?_, ?_⟩
  · exact ((Set.Finite.mem_toFinset hfin).mp hQ).1.1
  · ext x
    rw [MvPolynomial.mem_zeroLocus_iff, Set.mem_iUnion₂]
    constructor
    · intro hx
      have hJP : J ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom :=
        fun p hp => RingHom.mem_ker.mpr (hx p hp)
      have hPr : (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom).IsPrime :=
        RingHom.ker_isPrime _
      obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker
        (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] L).toRingHom) hJP
      refine ⟨Q, (Set.Finite.mem_toFinset hfin).mpr hQmin, ?_⟩
      intro p hp
      exact RingHom.mem_ker.mp (hQP hp)
    · rintro ⟨Q, hQ, hxQ⟩
      have hJQ : J ≤ Q := ((Set.Finite.mem_toFinset hfin).mp hQ).1.2
      exact (MvPolynomial.zeroLocus_anti_mono hJQ) hxQ

/-- Prime avoidance: if the `L`-irreducible `W` lies in a finite union of zero loci of ideals of
`k[x]`, then it lies in one of them. -/
theorem l45a2c2b_le_zeroLocus {n : ℕ} [Algebra k L] {W : Set (Fin n → L)}
    (hWp : (MvPolynomial.vanishingIdeal L W).IsPrime)
    (Qs : Finset (Ideal (MvPolynomial (Fin n) k)))
    (hsub : W ⊆ ⋃ Q ∈ Qs, MvPolynomial.zeroLocus L Q) :
    ∃ Q ∈ Qs, W ⊆ MvPolynomial.zeroLocus L Q := by
  classical
  have hcomap : MvPolynomial.vanishingIdeal k W =
      Ideal.comap (MvPolynomial.map (algebraMap k L)) (MvPolynomial.vanishingIdeal L W) := by
    ext f
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff,
      MvPolynomial.aeval_map_algebraMap]
  have hPprime : (MvPolynomial.vanishingIdeal k W).IsPrime := by
    rw [hcomap]
    haveI := hWp
    infer_instance
  have hinf : Qs.inf (fun Q => MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus L Q)) ≤
      MvPolynomial.vanishingIdeal k W := by
    intro a ha
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    obtain ⟨Q, hQ, hwQ⟩ := Set.mem_iUnion₂.mp (hsub hw)
    have ha' := (Submodule.mem_finsetInf.mp ha) Q hQ
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp ha') w hwQ
  obtain ⟨Q, hQ, hle⟩ := (Ideal.IsPrime.inf_le' hPprime).mp hinf
  refine ⟨Q, hQ, ?_⟩
  exact MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mpr
    (le_trans (MvPolynomial.le_vanishingIdeal_zeroLocus Q) hle)

/-- A zero locus over `M` of an ideal of the algebraic closure `k` of `𝔽` in `M` is cut out by an
ideal with coefficients in a finite intermediate field `E` of `M/𝔽`: the finitely many coefficients
of generators generate `E`. -/
theorem l45a2c2b_defined_over {n : ℕ} (k : IntermediateField 𝔽 M)
    (hk : ∀ c : k, IsAlgebraic 𝔽 (c : M)) (Q : Ideal (MvPolynomial (Fin n) k)) :
    ∃ E : IntermediateField 𝔽 M, FiniteDimensional 𝔽 E ∧
      ∃ I : Ideal (MvPolynomial (Fin n) E), MvPolynomial.zeroLocus M I = MvPolynomial.zeroLocus M Q := by
  classical
  set QM : Ideal (MvPolynomial (Fin n) M) := Q.map (MvPolynomial.map (algebraMap k M)) with hQMdef
  have hQM : MvPolynomial.zeroLocus M QM = MvPolynomial.zeroLocus M Q := by
    rw [hQMdef]
    exact l45a2c2b_zeroLocus_map (K := k) (k := M) (L := M) Q
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian Q)
  let C : Finset M := S.biUnion (fun g => g.support.image (fun v => ((g.coeff v : k) : M)))
  have hCint : ∀ c ∈ (C : Set M), IsIntegral 𝔽 c := by
    intro c hc
    obtain ⟨g, -, hc'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hc)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc'
    exact isAlgebraic_iff_isIntegral.mp (hk (g.coeff v))
  haveI : FiniteDimensional 𝔽 (IntermediateField.adjoin 𝔽 (C : Set M)) :=
    IntermediateField.finiteDimensional_adjoin hCint
  let E : IntermediateField 𝔽 M := IntermediateField.adjoin 𝔽 (C : Set M)
  have hcoef : ∀ g ∈ S, ∀ v, ((g.coeff v : k) : M) ∈ E := by
    intro g hg v
    by_cases hv : g.coeff v = 0
    · rw [hv]
      exact E.zero_mem
    · apply IntermediateField.subset_adjoin 𝔽 (C : Set M)
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg,
        Finset.mem_image.mpr ⟨v, MvPolynomial.mem_support_iff.mpr hv, rfl⟩⟩)
  have hlift : ∀ g ∈ S, ∃ p : MvPolynomial (Fin n) E,
      MvPolynomial.map (algebraMap E M) p = MvPolynomial.map (algebraMap k M) g := by
    intro g hg
    refine ⟨∑ v ∈ g.support, MvPolynomial.monomial v (⟨((g.coeff v : k) : M), hcoef g hg v⟩ : E),
      ?_⟩
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    simp only [MvPolynomial.map_monomial]
    rfl
  refine ⟨E, inferInstance, Ideal.comap (MvPolynomial.map (algebraMap E M) : MvPolynomial (Fin n) E →+* MvPolynomial (Fin n) M) QM, ?_⟩
  rw [← hQM]
  apply Set.Subset.antisymm
  · intro x hx
    have hQM_le : QM ≤ RingHom.ker
        (MvPolynomial.aeval x : MvPolynomial (Fin n) M →ₐ[M] M).toRingHom := by
      rw [hQMdef, ← hS, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨p, hp⟩ := hlift g hg
      have hpI : p ∈ Ideal.comap (MvPolynomial.map (algebraMap E M)) QM := by
        rw [Ideal.mem_comap, hp]
        exact Ideal.mem_map_of_mem _ (by rw [← hS]; exact Ideal.subset_span hg)
      have h1 := hx p hpI
      refine RingHom.mem_ker.mpr ?_
      show MvPolynomial.aeval x (MvPolynomial.map (algebraMap k M) g) = 0
      rw [← hp, MvPolynomial.aeval_map_algebraMap]
      exact h1
    intro q hq
    exact RingHom.mem_ker.mp (hQM_le hq)
  · intro x hx p hp
    have h1 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap E M) p) =
        MvPolynomial.aeval x p := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [← h1]
    exact hx _ hp

end FieldOfDefHelpers

/-- L4-5a2c2b helper (field of definition of a component, OPEN). A component `W` of the
`𝔽`-irreducible `V` is cut out in `M^n` by an ideal with coefficients in a finite intermediate field
`E` of `M/𝔽`. Route A: let `P = I_𝔽(V)` (prime in `𝔽[x]`) and let `k` be the algebraic closure of
`𝔽` in `Frac(𝔽[x]/P)`, which is finite over `𝔽`. The components of `V` (over `M`) are the zero
loci of the minimal primes of `P·M[x]`; these correspond to the `𝔽`-embeddings `k → M`, and the
component attached to an embedding `φ` has its ideal generated by `P` together with relations over
`φ(k)`. Take `E := φ(k)`. Not in Mathlib in usable form: it needs the constant-field finiteness,
the splitting of `(𝔽[x]/P) ⊗_𝔽 k` into factors indexed by embeddings, and the minimal-prime
correspondence for `P·M[x]` with `Var.components`. Open; this is the only remaining input for
`l45a2c2a_fixed_open`. -/
theorem l45a2c2b_field_of_def_finite {n : ℕ} {V : Set (Fin n → M)} (hV : Var.IsIrredOver 𝔽 M V)
    {W : Set (Fin n → M)} (hW : W ∈ Var.components V) :
    ∃ E : IntermediateField 𝔽 M, FiniteDimensional 𝔽 E ∧
      ∃ I : Ideal (MvPolynomial (Fin n) E), W = MvPolynomial.zeroLocus M I := by
  obtain ⟨hVc, -, -⟩ := hV
  obtain ⟨J0, hJ0⟩ := hVc
  obtain ⟨hWV, hWirr, hmax⟩ := hW
  let k : IntermediateField 𝔽 M := algebraicClosure 𝔽 M
  have hac : IsAlgClosure 𝔽 k := algebraicClosure.isAlgClosure 𝔽 M
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed 𝔽
  have hk : ∀ c : k, IsAlgebraic 𝔽 (c : M) := fun c => mem_algebraicClosure_iff.mp c.2
  let J : Ideal (MvPolynomial (Fin n) k) := J0.map (MvPolynomial.map (algebraMap 𝔽 k))
  have hVJ : V = MvPolynomial.zeroLocus M J := by
    rw [hJ0]
    exact (l45a2c2b_zeroLocus_map (K := 𝔽) (k := k) (L := M) J0).symm
  obtain ⟨Qs, hQs, hdec⟩ := l45a2c2b_union_minimal (k := k) (L := M) J
  have hWsub : W ⊆ ⋃ Q ∈ Qs, MvPolynomial.zeroLocus M Q := by
    rw [← hdec, ← hVJ]
    exact hWV
  obtain ⟨Q, hQmem, hWQ⟩ := l45a2c2b_le_zeroLocus (k := k) (L := M) hWirr.2.2 Qs hWsub
  have hQprime : Q.IsPrime := hQs Q hQmem
  have hZV : MvPolynomial.zeroLocus M Q ⊆ V := by
    rw [hVJ, hdec]
    exact Set.subset_biUnion_of_mem (u := fun Q => MvPolynomial.zeroLocus M Q) hQmem
  have hZirr : Var.IsIrredOver M M (MvPolynomial.zeroLocus M Q) := by
    refine ⟨⟨Q.map (MvPolynomial.map (algebraMap k M)),
      (l45a2c2b_zeroLocus_map (K := k) (k := M) (L := M) Q).symm⟩, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hWirr.2.1
      exact ⟨w, hWQ hw⟩
    · haveI := hQprime
      exact l45a2c2b_prime_extends (k := k) (L := M) Q
  have hEq : MvPolynomial.zeroLocus M Q = W := hmax _ hWQ hZV hZirr
  obtain ⟨E, hE, I, hI⟩ := l45a2c2b_defined_over k hk Q
  exact ⟨E, hE, I, hEq.symm.trans hI.symm⟩

/-- L4-5a2c2a helper (finite pointwise stabiliser of a component). For a component `W` of the
`𝔽`-irreducible `V`, there is a finite intermediate field `E` of `M/𝔽` such that every
`𝔽`-automorphism of `M` fixing `E` pointwise stabilises `W`. Reduces to the field-of-definition
helper `l45a2c2b_field_of_def_finite` (open) via `l45a2c2b_stable_of_defined_over`. -/
theorem l45a2c2a_fixed_open {n : ℕ} {V : Set (Fin n → M)} (hV : Var.IsIrredOver 𝔽 M V)
    {W : Set (Fin n → M)} (hW : W ∈ Var.components V) :
    ∃ E : IntermediateField 𝔽 M, FiniteDimensional 𝔽 E ∧
      ∀ τ : M ≃ₐ[𝔽] M, (∀ e : E, τ e = e) → l45pSet τ W = W := by
  obtain ⟨E, hE, I, hI⟩ := l45a2c2b_field_of_def_finite hV hW
  exact ⟨E, hE, fun τ hτ => l45a2c2b_stable_of_defined_over E I hI τ hτ⟩

/-- L4-5a2c2 helper (field of definition). A component `W` of the `𝔽`-irreducible `V` is
closed over `M` and defined over a finite extension `E ⊆ M` of `𝔽`: `W = zeroLocus_M(I)` for an
ideal `I ⊆ E[x]`. Proof: take the finite `E` of `l45a2c2a_fixed_open`. Then `W` is stable under
`Aut(M/E)` (restriction of scalars of an `E`-automorphism is an `𝔽`-automorphism fixing `E`), and
Galois descent for closed sets (`Var.isClosedOver_closure_of_aut_stable`, with `E` perfect as a
finite field) gives the ideal, since `W` is closed over `M`. -/
theorem l45a2c2_field_of_def (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) {W : Set (Fin S.m → M)} (hW : W ∈ Var.components V) :
    ∃ E : IntermediateField 𝔽 M, FiniteDimensional 𝔽 E ∧
      ∃ I : Ideal (MvPolynomial (Fin S.m) E), W = MvPolynomial.zeroLocus M I := by
  obtain ⟨E, hE, hstab⟩ := l45a2c2a_fixed_open hV hW
  haveI : Finite E := Module.finite_of_finite (R := 𝔽) (M := E)
  haveI : PerfectField E := inferInstance
  have hWc : Var.IsClosedOver M M W := hW.2.1.1
  have hZ : ∀ τ : M ≃ₐ[E] M, ∀ z ∈ W, (fun i => τ (z i)) ∈ W := by
    intro τ z hz
    have hfix : ∀ e : E, (τ.restrictScalars 𝔽) (e : M) = e := fun e => τ.commutes e
    have h1 : l45pPt (τ.restrictScalars 𝔽) z ∈ l45pSet (τ.restrictScalars 𝔽) W :=
      Set.mem_image_of_mem _ hz
    rw [hstab (τ.restrictScalars 𝔽) hfix] at h1
    exact h1
  obtain ⟨I, hI⟩ := Var.isClosedOver_closure_of_aut_stable (F := E) (Ω := M) hZ
  refine ⟨E, hE, I, ?_⟩
  rw [← hI]
  exact (l45p_set_zeroLocus_closed hWc).symm

/-- L4-5a2 helper (generic fibre, field of definition). Route: `W` is stable under the stabiliser of
`W` in `Aut(M/𝔽)`, a subgroup of finite index, so `W` is defined over a finite extension `E ⊆ M` of
`𝔽` (Galois descent, as in `isClosedOver_closure_of_aut_stable`). Over `E`, the coordinate ring of
`W` is a domain into which `E[δ]` injects (`l45a2_comp_dominant`); Chevalley
(`PrimeSpectrum.isConstructible_comap_image`) gives a nonzero `g ∈ E[δ]` with `D(g)` in the image of
`W`, and the point over a prime of `E[δ]` lying over `ker(ev_δ)` is found as in
`l45c2_point_of_prime` (here `M` is algebraically closed, so no residue-field step is needed).
Open (sub-helper of `l45a2_generic_point`). -/
theorem l45a2_comp_chev (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) {W : Set (Fin S.m → M)} (hW : W ∈ Var.components V)
    (hWdom : ∀ P : MvPolynomial (Fin (S.h + 1)) M,
      (∀ x ∈ W, aeval (fun i => x (S.mark i)) P = 0) → P = 0) :
    ∃ E : IntermediateField 𝔽 M, FiniteDimensional 𝔽 E ∧
      ∃ g : MvPolynomial (Fin (S.h + 1)) E, g ≠ 0 ∧
        ∀ δ : Fin (S.h + 1) → M, aeval δ g ≠ 0 → ∃ x ∈ W, ∀ i, x (S.mark i) = δ i := by
  obtain ⟨E, hE, I, hI⟩ := l45a2c2_field_of_def S hV hW
  haveI : FiniteDimensional 𝔽 E := hE
  have hWp : (MvPolynomial.vanishingIdeal E W).IsPrime := by
    haveI : (MvPolynomial.vanishingIdeal M W).IsPrime := hW.2.1.2.2
    have heq : MvPolynomial.vanishingIdeal E W =
        Ideal.comap (MvPolynomial.map (algebraMap E M)) (MvPolynomial.vanishingIdeal M W) := by
      ext P
      simp [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_map_algebraMap]
    rw [heq]
    infer_instance
  have hdomE : ∀ P : MvPolynomial (Fin (S.h + 1)) E,
      (∀ x ∈ W, aeval (fun i => x (S.mark i)) P = 0) → P = 0 := by
    intro P hP
    have hmap : MvPolynomial.map (algebraMap E M) P = 0 := by
      apply hWdom
      intro x hx
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP x hx
    exact MvPolynomial.map_injective _ (algebraMap E M).injective (hmap.trans (map_zero _).symm)
  obtain ⟨g, hg0, hgen⟩ := l45c2_generic_open_gen (K := E) S.mark W hWp hdomE
  refine ⟨E, hE, g, hg0, ?_⟩
  intro δ hδ
  let δp : PrimeSpectrum (MvPolynomial (Fin (S.h + 1)) E) :=
    ⟨RingHom.ker (MvPolynomial.aeval δ : MvPolynomial (Fin (S.h + 1)) E →ₐ[E] M).toRingHom,
      RingHom.ker_isPrime _⟩
  have hgp : g ∉ δp.asIdeal := fun hmem => hδ (RingHom.mem_ker.mp hmem)
  obtain ⟨Q, hQ⟩ := hgen δp hgp
  exact l45c2b_point S.mark W ⟨I, hI⟩ δ Q hQ

/-- L4-5a2 helper (algebraic independence survives a finite extension). Over a finite extension `E`
of `𝔽`, a point `δ₀` that is algebraically independent over `𝔽` stays algebraically independent over
`E`: `trdeg_E E(δ₀) = trdeg_𝔽 E(δ₀) = trdeg_𝔽 𝔽(δ₀)` since `E(δ₀)` is algebraic over `𝔽(δ₀)`.
Open (sub-helper of `l45a2_generic_point`). -/
theorem l45a2_alg_transfer (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
    (E : IntermediateField 𝔽 M) [FiniteDimensional 𝔽 E]
    (g : MvPolynomial (Fin (S.h + 1)) E) (hg : g ≠ 0) : aeval δ₀ g ≠ 0 := by
  have hai : AlgebraicIndependent 𝔽 δ₀ := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hne
    exact hδ₀ P hne hP
  have hE : AlgebraicIndependent E δ₀ := hai.extendScalars E
  intro h0
  exact hg (algebraicIndependent_iff.1 hE g h0)

/-- L4-5a2 (iv). Every component of `V` meets the marked fibre over `δ₀`. Route: `δ(V)` is
dense (`MarkDominant`); each component is defined over the algebraic closure of `𝔽` (Galois
conjugate to the others), its marking projection contains a dense open set with complement
defined over `𝔽̄`, and `δ₀` is algebraically independent over `𝔽̄` (`hδ₀`), so it avoids that
complement. Open. -/
theorem l45a2_generic_point (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) :
    ∀ W ∈ Var.components V, ∃ x ∈ W, ∀ i, x (S.mark i) = δ₀ i := by
  intro W hW
  have hWdom := l45a2_comp_dominant S hV hdom hW
  obtain ⟨E, hE, g, hg0, hgen⟩ := l45a2_comp_chev S hV hW hWdom
  haveI := hE
  have hne := l45a2_alg_transfer S δ₀ hδ₀ E g hg0
  exact hgen δ₀ hne

/-- A `F`-algebra injection between finitely generated domains does not decrease the Krull
dimension (both equal transcendence degrees, `Algebra.trdeg_le_of_injective`). -/
theorem l45a2_ringKrullDim_le {F : Type*} {A B : Type l45u} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra.FiniteType F A] [CommRing B] [IsDomain B] [Algebra F B] [Algebra.FiniteType F B]
    (f : A →ₐ[F] B) (hf : Function.Injective f) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := F) (S := A))
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := F) (S := B))
  rw [(Var.ringKrullDim_eq_trdeg_of_fg a).2 ha, (Var.ringKrullDim_eq_trdeg_of_fg b).2 hb]
  have hle := trdeg_le_of_injective f hf
  rw [ha, hb] at hle
  exact_mod_cast hle

/-- L4-5a2 (v). Upper bound: the dimension of the closure of the affine image of an irreducible
`W` is at most `dim W`. Route: `I(A W) = comap φ I(W)` gives an injection of domains
`M[y]/I(closure A W) ↪ M[x]/I(W)`; compare transcendence degrees
(`ringKrullDim_eq_trdeg_of_fg`). Open. -/
theorem l45a2_image_dim_le {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) {W : Set (Fin n → M)}
    (hW : Var.IsIrredOver M M W) :
    Var.dim (zeroLocus M (vanishingIdeal M (A '' W))) ≤ Var.dim W := by
  have hJ : (vanishingIdeal M (A '' W)).IsPrime := l45a2_prime_image A hW
  have hPr : (vanishingIdeal M W).IsPrime := hW.2.2
  have hdimJ : ringKrullDim (MvPolynomial (Fin p) M ⧸ vanishingIdeal M (A '' W)) =
      Var.dim (zeroLocus M (vanishingIdeal M (A '' W))) := by
    unfold Var.dim
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := M) _]
  rw [← hdimJ]
  show ringKrullDim (MvPolynomial (Fin p) M ⧸ vanishingIdeal M (A '' W)) ≤
    ringKrullDim (MvPolynomial (Fin n) M ⧸ vanishingIdeal M W)
  haveI := hJ
  haveI := hPr
  have hle : vanishingIdeal M (A '' W) ≤
      (vanishingIdeal M W).comap (l45a2Subst A : MvPolynomial (Fin p) M →+* MvPolynomial (Fin n) M) :=
    (l45a2_vanishing_image A W).le
  let f : (MvPolynomial (Fin p) M ⧸ vanishingIdeal M (A '' W)) →ₐ[M]
      (MvPolynomial (Fin n) M ⧸ vanishingIdeal M W) :=
    Ideal.quotientMapₐ (vanishingIdeal M W) (l45a2Subst A) hle
  have hf : Function.Injective f :=
    Ideal.quotientMap_injective' (H := hle) (le_of_eq (l45a2_vanishing_image A W).symm)
  exact l45a2_ringKrullDim_le f hf

/-- L4-5a2 (vi). Lower bound (fibre dimension): if `W` is irreducible, `x₀ ∈ W`, and the fibre
`{x ∈ W | A x = A x₀}` is finite, then `dim W ≤ dim` of the closure of `A '' W`. Route: fibre
dimension theorem for the dominant map `W → closure (A '' W)`. Open. -/
theorem l45a2_fibre_dim_le {n p : ℕ} (A : (Fin n → M) →ᵃ[M] (Fin p → M)) {W : Set (Fin n → M)}
    (hW : Var.IsIrredOver M M W)
    (halg : (∀ i : Fin n, ∃ R : MvPolynomial (Fin (p + 1)) M,
      0 < (MvPolynomial.finSuccEquiv M p R).natDegree ∧
      (∃ x ∈ W, MvPolynomial.eval (A x) (MvPolynomial.finSuccEquiv M p R).leadingCoeff ≠ 0) ∧
      ∀ x ∈ W, MvPolynomial.eval (Fin.cons (x i) (A x)) R = 0)) :
    Var.dim W ≤ Var.dim (zeroLocus M (vanishingIdeal M (A '' W))) := by
  classical
  obtain ⟨g, hg⟩ := l45a2e_affine_polys A
  let φ : MvPolynomial (Fin p) M →ₐ[M] MvPolynomial (Fin n) M := aeval g
  have hφ : ∀ (f : MvPolynomial (Fin p) M) (x : Fin n → M), eval x (φ f) = eval (A x) f := by
    intro f x
    have hgx : (fun j => eval x (g j)) = A x := funext fun j => hg x j
    show eval x (aeval g f) = _
    rw [l45a2e_eval_aeval, hgx]
  have hJ : ∀ f, f ∈ vanishingIdeal M (A '' W) ↔ φ f ∈ vanishingIdeal M W := by
    intro f
    rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    constructor
    · intro h x hx
      rw [l45a2e_aeval_self, hφ]
      exact h (A x) ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      have := h x hx
      rw [l45a2e_aeval_self, hφ] at this
      exact this
  have hIp : (vanishingIdeal M W).IsPrime := hW.2.2
  have hJp : (vanishingIdeal M (A '' W)).IsPrime := by
    have heq : vanishingIdeal M (A '' W) = (vanishingIdeal M W).comap φ.toRingHom := by
      ext f
      simpa using hJ f
    rw [heq]
    exact Ideal.IsPrime.comap _
  have halg' : ∀ i : Fin n, ∃ R : MvPolynomial (Fin (p+1)) M,
      0 < (finSuccEquiv M p R).natDegree ∧ (finSuccEquiv M p R).leadingCoeff ∉ vanishingIdeal M (A '' W) ∧
      aeval (Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M) R ∈
        vanishingIdeal M W := by
    intro i
    obtain ⟨R, hdeg, ⟨x₀, hx₀, hne⟩, hR⟩ := halg i
    refine ⟨R, hdeg, ?_, ?_⟩
    · intro hlc
      apply hne
      exact (mem_vanishingIdeal_iff.1 hlc) (A x₀) ⟨x₀, hx₀, rfl⟩
    · rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [l45a2e_aeval_self, l45a2e_eval_aeval]
      have hfun : (fun k => eval x ((Fin.cons (X i) (fun j => φ (X j)) : Fin (p+1) → MvPolynomial (Fin n) M) k))
          = Fin.cons (x i) (A x) := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp
        · simp [hφ]
      rw [hfun]
      exact hR x hx
  have hdimeq := l45a2e_dim_eq_of_alg (vanishingIdeal M W) hIp φ (vanishingIdeal M (A '' W)) hJ halg'
  rw [← l45a2_prime_dim _ hJp]
  show ringKrullDim (MvPolynomial (Fin n) M ⧸ vanishingIdeal M W) ≤ _
  rw [hdimeq]

/-- L4-5a2f (owner restatement 2026-12-22): the algebraicity data for `l45a2_fibre_dim_le` on a
component `W` of `V` containing a point over `δ₀`, from `hint`. Route: the coordinate `x i` is
either a marking coordinate (then `R = X_0 - δ_i`-type linear relation in the image coordinates)
or `S.nonMark x l`, for which `Ψl(δ, Λ s, s_l) = 0` on `V` with `T`-leading coefficient whose
specialization at `δ₀` is the nonzero constant `cl(δ₀)` (`hint`), hence nonzero at the point of
`W` over `δ₀`; express `Ψl` in the image coordinates via `hA`. -/
theorem l45a2_alg_of_hint (S : FrobSystem 𝔽) {V W : Set (Fin S.m → M)} {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (hWV : W ⊆ V) {x₀ : Fin S.m → M} (hx₀ : x₀ ∈ W) (hx₀δ : ∀ i, x₀ (S.mark i) = δ₀ i)
    (A : (Fin S.m → M) →ᵃ[M] (Fin (S.h + 1 + ν + 1) → M))
    (hA : ∀ x, A x = l45Img S Λ Λs x) :
    let n := S.m; let p := S.h + 1 + ν + 1
    ∀ i : Fin S.m, ∃ R : MvPolynomial (Fin (S.h + 1 + ν + 1 + 1)) M,
      0 < (MvPolynomial.finSuccEquiv M (S.h + 1 + ν + 1) R).natDegree ∧
      (∃ x ∈ W, MvPolynomial.eval (A x) (MvPolynomial.finSuccEquiv M (S.h + 1 + ν + 1) R).leadingCoeff ≠ 0) ∧
      ∀ x ∈ W, MvPolynomial.eval (Fin.cons (x i) (A x)) R = 0 := by
  intro n p i
  classical
  by_cases hi : (i : ℕ) < S.h + 1
  · -- marking coordinate: `x i = A x j` for a fixed image coordinate `j`
    obtain ⟨k, hk⟩ : ∃ k : Fin (S.h + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have hval : ∀ x : Fin S.m → M, l45Img S Λ Λs x (Fin.castAdd 1 (Fin.castAdd ν k)) = x i := by
      intro x
      simp only [l45Img, Fin.append_left]
      congr 1
      apply Fin.ext
      simp [FrobSystem.mark, hk]
    refine ⟨X 0 - X (Fin.succ (Fin.castAdd 1 (Fin.castAdd ν k))), ?_, ⟨x₀, hx₀, ?_⟩, ?_⟩
    · simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    · simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    · intro x _
      simp [hA, hval]
  · -- non-marking coordinate `x i = s_l`: the hint polynomial, truncated at the top
    -- T-degree that is nonzero somewhere on `W`
    have hlt : (i : ℕ) - (S.h + 1) < S.m - (S.h + 1) := by
      have := i.isLt
      omega
    obtain ⟨l, hl⟩ : ∃ l : Fin (S.m - (S.h + 1)), (l : ℕ) = (i : ℕ) - (S.h + 1) :=
      ⟨⟨_, hlt⟩, rfl⟩
    have hil : S.nonMarkIdx l = i := by
      apply Fin.ext
      simp only [FrobSystem.nonMarkIdx, Fin.val_cast, Fin.coe_natAdd]
      omega
    have hxi : ∀ x : Fin S.m → M, x i = S.nonMark x l := by
      intro x
      rw [← hil]
      rfl
    obtain ⟨Ψ, cl, hΨV, hΨlam⟩ := hint l
    obtain ⟨f, hf⟩ : ∃ f : Fin (S.h + 1 + ν + 1) → Fin (S.h + 1 + ν + 1 + 1),
        f = fun jj => Fin.lastCases 0 (fun kk => Fin.succ (Fin.castSucc kk)) jj := ⟨_, rfl⟩
    obtain ⟨R0, hR0⟩ : ∃ R0 : MvPolynomial (Fin (S.h + 1 + ν + 1 + 1)) M,
        R0 = MvPolynomial.rename f Ψ := ⟨_, rfl⟩
    have hKEY : ∀ (x : Fin S.m → M) (t : M),
        eval (Fin.cons t (A x) : Fin (S.h + 1 + ν + 1 + 1) → M) R0 =
          eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => t)) Ψ := by
      intro x t
      rw [hR0, MvPolynomial.eval_rename]
      apply congrArg (fun g => eval g Ψ)
      funext jj
      rw [hf]
      refine Fin.lastCases ?_ (fun kk => ?_) jj
      · have hl : ∀ (u : Fin (S.h + 1 + ν) → M) (v : Fin 1 → M),
            Fin.append u v (Fin.last (S.h + 1 + ν)) = v 0 := fun u v => Fin.append_right u v 0
        simp [hl]
      · have hcs : ∀ (u : Fin (S.h + 1 + ν) → M) (v : Fin 1 → M) (k : Fin (S.h + 1 + ν)),
            Fin.append u v k.castSucc = u k := fun u v k => Fin.append_left u v k
        simp [hA, l45Img, hcs]
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial (MvPolynomial (Fin (S.h + 1 + ν + 1)) M),
        Q = finSuccEquiv M (S.h + 1 + ν + 1) R0 := ⟨_, rfl⟩
    have hpt : ∀ (x : Fin S.m → M) (t : M),
        Polynomial.eval t (Polynomial.map (eval (A x)) Q) =
          eval (Fin.cons t (A x) : Fin (S.h + 1 + ν + 1 + 1) → M) R0 := by
      intro x t
      rw [hQ]
      exact (eval_eq_eval_mv_eval' (A x) t R0).symm
    obtain ⟨lam0, hlam0⟩ : ∃ lam0 : Fin ν → M, lam0 = fun j => ∑ l', Λ j l' * S.nonMark x₀ l' :=
      ⟨_, rfl⟩
    obtain ⟨p0, hp0⟩ : ∃ p0 : Polynomial M, p0 = MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam0 j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ := ⟨_, rfl⟩
    obtain ⟨hdeg0, hlc0⟩ : 0 < p0.natDegree ∧ p0.leadingCoeff = eval δ₀ cl := by
      rw [hp0, hlam0]
      exact hΨlam.pointwise _
    have hpolyeval : ∀ t : M, Polynomial.eval t p0 =
        eval (Fin.append (Fin.append δ₀ lam0) (fun _ => t)) Ψ := by
      intro t
      have hc := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam0 j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
      have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id M := by
        ext c
        simp
      have hfun : ((Polynomial.evalRingHom t) ∘
          Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam0 j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) =
          Fin.append (Fin.append δ₀ lam0) (fun _ => t) := by
        funext a
        refine Fin.addCases (fun b => ?_) (fun c => ?_) a
        · refine Fin.addCases (fun d => ?_) (fun e => ?_) b <;>
            simp [Fin.append_left, Fin.append_right]
        · simp [Fin.append_right]
      rw [hid, hfun] at hc
      rw [hp0]
      exact hc
    have hmap0 : Polynomial.map (eval (A x₀)) Q = p0 := by
      apply Polynomial.funext
      intro t
      rw [hpt x₀ t, hKEY x₀ t, hpolyeval t]
      have hmk : (fun i => x₀ (S.mark i)) = δ₀ := funext fun i => hx₀δ i
      rw [hmk, hlam0]
    have hpos0 : p0 ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hdeg0
      exact absurd hdeg0 (lt_irrefl 0)
    have hcl0 : eval δ₀ cl ≠ 0 := by
      rw [← hlc0]
      exact Polynomial.leadingCoeff_ne_zero.mpr hpos0
    have hdegle : p0.natDegree ≤ Q.natDegree := by
      rw [← hmap0]
      exact Polynomial.natDegree_map_le
    have hPe : ∃ x ∈ W, eval (A x) (Q.coeff p0.natDegree) ≠ 0 := by
      refine ⟨x₀, hx₀, ?_⟩
      have h1 : (Polynomial.map (eval (A x₀)) Q).coeff p0.natDegree ≠ 0 := by
        rw [hmap0, Polynomial.coeff_natDegree, hlc0]
        exact hcl0
      rwa [Polynomial.coeff_map] at h1
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Nat.findGreatest
        (fun k => ∃ x ∈ W, eval (A x) (Q.coeff k) ≠ 0) Q.natDegree := ⟨_, rfl⟩
    have hd_ge : p0.natDegree ≤ d := by
      rw [hd]
      exact Nat.le_findGreatest (P := fun k => ∃ x ∈ W, eval (A x) (Q.coeff k) ≠ 0) hdegle hPe
    have hd_P : ∃ x ∈ W, eval (A x) (Q.coeff d) ≠ 0 := by
      rw [hd]
      exact Nat.findGreatest_spec (P := fun k => ∃ x ∈ W, eval (A x) (Q.coeff k) ≠ 0) hdegle hPe
    have hd_gt : ∀ k, d < k → ∀ x ∈ W, eval (A x) (Q.coeff k) = 0 := by
      intro k hk x hx
      by_contra hne
      by_cases hkQ : k ≤ Q.natDegree
      · have hk' : Nat.findGreatest (fun k => ∃ x ∈ W, eval (A x) (Q.coeff k) ≠ 0)
            Q.natDegree < k := by
          rw [← hd]
          exact hk
        exact Nat.findGreatest_is_greatest hk' hkQ ⟨x, hx, hne⟩
      · apply hne
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    obtain ⟨Qt, hQt⟩ : ∃ Qt : Polynomial (MvPolynomial (Fin (S.h + 1 + ν + 1)) M),
        Qt = ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (Q.coeff k) := ⟨_, rfl⟩
    have hQtc : ∀ j, Qt.coeff j = if j < d + 1 then Q.coeff j else 0 := by
      intro j
      rw [hQt, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      simp
    have hQtdeg : Qt.natDegree = d := by
      have hle : Qt.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hQtc, if_neg (by omega)]
      obtain ⟨x, hx, hne⟩ := hd_P
      have hcoef : Qt.coeff d ≠ 0 := by
        rw [hQtc, if_pos (by omega)]
        intro h
        apply hne
        rw [h, map_zero]
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoef)
    refine ⟨(finSuccEquiv M (S.h + 1 + ν + 1)).symm Qt, ?_, ?_, ?_⟩
    · rw [AlgEquiv.apply_symm_apply, hQtdeg]
      omega
    · obtain ⟨x, hx, hne⟩ := hd_P
      refine ⟨x, hx, ?_⟩
      rw [AlgEquiv.apply_symm_apply, Polynomial.leadingCoeff, hQtdeg, hQtc, if_pos (by omega)]
      exact hne
    · intro x hx
      rw [eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply]
      have hmapx : Polynomial.map (eval (A x)) Qt = Polynomial.map (eval (A x)) Q := by
        ext j
        rw [Polynomial.coeff_map, Polynomial.coeff_map, hQtc]
        split_ifs with hj
        · rfl
        · exact (hd_gt j (by omega) x hx).symm
      rw [hmapx, hpt x (x i), hKEY x (x i), hxi x]
      exact hΨV x (hWV hx)

/-- L4-5a, step 2 (dimension). Every minimal prime of the image ideal has quotient of dimension
`h+1+ν`, i.e. every component of the closure of the image is a hypersurface component. Partial
route: `dim V = h+1+ν`, the image map is linear (so no component grows: `dim ≤ h+1+ν`), and the
closure of the `(δ, λ)`-projection of the image has dimension `h+1+ν` by fibre dimension at
`δ₀` (`hfin`). Open. Not yet verified: that every component of the image closure (not only one)
has dimension `h+1+ν`; the `hint` integrality is only controlled near `δ₀`, so this purity step
needs a separate argument. -/
theorem l45a_codim_one (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l)) :
    ∀ P ∈ (vanishingIdeal M (l45Img S Λ Λs '' V)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν + 1)) M ⧸ P) =
        ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := by
  classical
  intro P hP
  obtain ⟨A, hA⟩ := l45a_affine S Λ Λs
  have hfun : l45Img S Λ Λs = ⇑A := funext fun x => (hA x).symm
  rw [hfun] at hP
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  obtain ⟨W, hW, hPW⟩ := l45a2_min_component A hVc P hP
  have hWV : W ⊆ V := hW.1
  have hWirr : Var.IsIrredOver M M W := hW.2.1
  have hWd : Var.dim W = ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) :=
    (l45a2_purity hV W hW).trans hdim
  obtain ⟨x0, hx0W, hx0δ⟩ := l45a2_generic_point S hV hdom δ₀ hδ₀ W hW
  have hfinW : ({x ∈ W | A x = A x0}).Finite := by
    refine (hfin (fun j => ∑ l, Λ j l * S.nonMark x0 l)).subset ?_
    rintro x ⟨hxW, hAx⟩
    have hl : l45Img S Λ Λs x = l45Img S Λ Λs x0 := by
      rw [← hA x, ← hA x0]
      exact hAx
    have hδ : ∀ i, x (S.mark i) = δ₀ i := fun i => by
      have h1 : x (S.mark i) = x0 (S.mark i) := by
        simpa [l45Img] using congrFun hl (Fin.castAdd 1 (Fin.castAdd ν i))
      exact h1.trans (hx0δ i)
    have hlam : (fun j => ∑ l, Λ j l * S.nonMark x l) =
        (fun j => ∑ l, Λ j l * S.nonMark x0 l) := by
      funext j
      have h1 := congrFun hl (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j))
      simpa [l45Img] using h1
    exact ⟨⟨hWV hxW, hδ⟩, hlam⟩
  have hup := l45a2_image_dim_le A hWirr
  have hlow := l45a2_fibre_dim_le A hWirr
    (l45a2_alg_of_hint S δ₀ Λ Λs hint hWV hx0W hx0δ A hA)
  rw [hWd] at hlow
  rw [hWd] at hup
  rw [l45a2_prime_dim P hP.1.1, ← hPW]
  exact le_antisymm hup hlow

/-- The Frobenius power `x ↦ x^{Q^k}` (`Q = |𝔽|`) as an `𝔽`-automorphism of `M`. Open. -/
theorem l45a_frob_alg (k : ℕ) :
    ∃ σ : M ≃ₐ[𝔽] M, ∀ c : M, σ c = c ^ (Fintype.card 𝔽 ^ k) := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' 𝔽
  haveI := Fact.mk hp
  haveI : ExpChar M p := expChar_of_injective_ringHom (algebraMap 𝔽 M).injective p
  have hpow : p ^ ((n : ℕ) * k) = Fintype.card 𝔽 ^ k := by
    rw [hcard, pow_mul]
  let σ0 : M ≃+* M := iterateFrobeniusEquiv M p ((n : ℕ) * k)
  have hσ0 : ∀ c : M, σ0 c = c ^ (Fintype.card 𝔽 ^ k) := by
    intro c
    show iterateFrobenius M p ((n : ℕ) * k) c = _
    rw [iterateFrobenius_def, hpow]
  refine ⟨AlgEquiv.ofRingEquiv (f := σ0) ?_, fun c => ?_⟩
  · intro a
    rw [hσ0, ← map_pow, FiniteField.pow_card_pow]
  · exact hσ0 c

/-- L4-5a, step 5 (Frobenius normalization). An image equation can be rescaled to have
coefficients in `𝔽_{Q^k}` without increasing its total degree. Route: the Frobenius `σ` fixes
`𝔽`, and `Λ`, `Λs`, so `σ` preserves the image and the ideal `I(image)`; `σΨ` and `Ψ` divide each
other, so they are associated; a constant rescaling fixes `Ψ`. Open. -/
theorem l45a_frob_normalize (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (k : ℕ) {ν : ℕ}
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨ : l45ImageEq S V Λ Λs Ψ) :
    ∃ Ψ' : MvPolynomial (Fin (S.h + 1 + ν + 1)) M, (∀ μ, InFin (𝔽 := 𝔽) k (Ψ'.coeff μ)) ∧
      Ψ'.totalDegree ≤ Ψ.totalDegree ∧ l45ImageEq S V Λ Λs Ψ' := by
  classical
  obtain ⟨σ, hσ⟩ := l45a_frob_alg (𝔽 := 𝔽) (M := M) k
  -- `σ` and `σ.symm` fix the coefficients of `Λ` and `Λs`.
  have hfixΛ : ∀ τ : M ≃ₐ[𝔽] M, (τ = σ ∨ τ = σ.symm) → ∀ j l, τ (Λ j l) = Λ j l := by
    rintro τ (rfl | rfl) j l
    · rw [hσ]; exact hΛ j l
    · rw [AlgEquiv.symm_apply_eq, hσ]; exact (hΛ j l).symm
  have hfixΛs : ∀ τ : M ≃ₐ[𝔽] M, (τ = σ ∨ τ = σ.symm) → ∀ l, τ (Λs l) = Λs l := by
    rintro τ (rfl | rfl) l
    · rw [hσ]; exact hΛs l
    · rw [AlgEquiv.symm_apply_eq, hσ]; exact (hΛs l).symm
  -- `V` is stable under every `𝔽`-automorphism, since it is cut out over `𝔽`.
  obtain ⟨I, hI⟩ := hV.1
  have hVstab : ∀ τ : M ≃ₐ[𝔽] M, ∀ x ∈ V, (fun i => τ (x i)) ∈ V := by
    intro τ x hx
    rw [hI] at hx ⊢
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    have key := congrArg (fun φ : MvPolynomial (Fin S.m) 𝔽 →ₐ[𝔽] M => φ p)
      (MvPolynomial.comp_aeval (R := 𝔽) (f := x) (τ : M →ₐ[𝔽] M))
    simp only [AlgHom.comp_apply] at key
    change aeval (fun i => (τ : M →ₐ[𝔽] M) (x i)) p = 0
    rw [← key, hx p hp]
    simp
  -- The image map commutes with the automorphisms.
  have hequiv : ∀ τ : M ≃ₐ[𝔽] M, (∀ j l, τ (Λ j l) = Λ j l) → (∀ l, τ (Λs l) = Λs l) →
      ∀ x : Fin S.m → M,
        l45Img S Λ Λs (fun i => τ (x i)) = fun i => τ (l45Img S Λ Λs x i) := by
    intro τ hτΛ hτΛs x
    funext i
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · refine Fin.addCases (fun i'' => ?_) (fun i'' => ?_) i'
      · simp [l45Img]
      · simp [l45Img, FrobSystem.nonMark, map_sum, map_mul, hτΛ]
    · simp [l45Img, FrobSystem.nonMark, map_sum, map_mul, hτΛs]
  -- Evaluation of the coefficientwise image.
  have heval : ∀ (τ : M ≃ₐ[𝔽] M) (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (y : Fin (S.h + 1 + ν + 1) → M),
      eval (fun i => τ (y i)) (MvPolynomial.map (τ : M →+* M) R) = τ (eval y R) := by
    intro τ R y
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  -- The ideal of the image is stable under the coefficientwise action.
  have hmapJ : ∀ τ : M ≃ₐ[𝔽] M, (∀ j l, τ (Λ j l) = Λ j l) → (∀ l, τ (Λs l) = Λs l) →
      ∀ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
        (∀ x ∈ V, eval (l45Img S Λ Λs x) R = 0) →
        ∀ x ∈ V, eval (l45Img S Λ Λs x) (MvPolynomial.map (τ : M →+* M) R) = 0 := by
    intro τ hτΛ hτΛs R hR x hx
    have hy : (fun i => τ.symm (x i)) ∈ V := hVstab τ.symm x hx
    have hxy : x = fun i => τ ((fun i => τ.symm (x i)) i) := by
      funext i; simp
    have hl : l45Img S Λ Λs x = fun i => τ (l45Img S Λ Λs (fun i => τ.symm (x i)) i) := by
      conv_lhs => rw [hxy]
      exact hequiv τ hτΛ hτΛs _
    rw [hl, heval, hR _ hy, map_zero]
  -- `Ψ` divides its images under `σ` and `σ.symm`, hence they are associated.
  have hτΨ : ∀ τ : M ≃ₐ[𝔽] M, (τ = σ ∨ τ = σ.symm) →
      Ψ ∣ MvPolynomial.map (τ : M →+* M) Ψ := by
    intro τ hτ
    apply hΨ.2.2
    exact hmapJ τ (hfixΛ τ hτ) (hfixΛs τ hτ) Ψ hΨ.2.1
  have hassoc : Associated Ψ (MvPolynomial.map (σ : M →+* M) Ψ) := by
    apply associated_of_dvd_dvd (hτΨ σ (Or.inl rfl))
    have h := map_dvd (MvPolynomial.map (σ : M →+* M)) (hτΨ σ.symm (Or.inr rfl))
    have hcomp : MvPolynomial.map (σ : M →+* M) (MvPolynomial.map (σ.symm : M →+* M) Ψ) = Ψ := by
      rw [MvPolynomial.map_map]
      have : ((σ : M →+* M).comp (σ.symm : M →+* M)) = RingHom.id M := by
        ext a; simp
      rw [this, MvPolynomial.map_id]
    rwa [hcomp] at h
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨a, ha, hua⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have ha0 : a ≠ 0 := ha.ne_zero
  have hσΨ : MvPolynomial.map (σ : M →+* M) Ψ = Ψ * C a := by
    rw [← hu, hua]
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hΨ.1
  set c := Ψ.coeff μ with hc
  have hc0 : c ≠ 0 := hμ
  have hσc : σ c = a * c := by
    have h := congrArg (fun P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M => P.coeff μ) hσΨ
    simp only [MvPolynomial.coeff_map] at h
    rw [mul_comm Ψ (C a), MvPolynomial.coeff_C_mul] at h
    exact h
  -- The rescaled equation.
  have hinv : C c⁻¹ * C c = (1 : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) := by
    rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
  have hfix : MvPolynomial.map (σ : M →+* M) (C c⁻¹ * Ψ) = C c⁻¹ * Ψ := by
    rw [map_mul, MvPolynomial.map_C, hσΨ, map_inv₀, show (σ : M →+* M) c = a * c from hσc]
    rw [show C ((a * c)⁻¹) * (Ψ * C a) = C ((a * c)⁻¹ * a) * Ψ by rw [C_mul]; ring]
    rw [show (a * c)⁻¹ * a = c⁻¹ by field_simp]
  refine ⟨C c⁻¹ * Ψ, ?_, ?_, ?_⟩
  · intro μ'
    have h := congrArg (fun P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M => P.coeff μ') hfix
    simp only [MvPolynomial.coeff_map] at h
    have h2 : σ ((C c⁻¹ * Ψ).coeff μ') = (C c⁻¹ * Ψ).coeff μ' := h
    rw [hσ] at h2
    exact h2
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  · refine ⟨?_, ?_, ?_⟩
    · exact mul_ne_zero (by simp [hc0]) hΨ.1
    · intro x hx
      simp [MvPolynomial.eval_mul, hΨ.2.1 x hx]
    · intro R hR
      obtain ⟨g, hg⟩ := hΨ.2.2 R hR
      refine ⟨C c * g, ?_⟩
      rw [hg]
      linear_combination (-(Ψ * g)) * hinv

/-- L4-5a (`lem:near`, image hypersurface). Under the hypotheses of `exists_hypersurface_eq`,
the image of `V` has an equation `Ψ` over `𝔽_{Q^k}` of total degree `≤ Δ`. Route: the closure `Y`
of the image is `𝔽_{Q^k}`-closed (`Var.isClosedOver_closure_of_aut_stable`), of pure dimension
`h+1+ν` (the projection is finite by `hint`, `V` is equidimensional), so `I(Y)` is principal,
generated by a squarefree `Ψ`; `deg Y ≤ deg V ≤ Δ` (V3) and `Y` is cut out by polynomials of degree
`≤ deg Y` (V4), each a multiple of `Ψ`; Frobenius-invariance of `I(Y)` lets one normalize `Ψ` to
coefficients in `𝔽_{Q^k}`. -/
theorem l45_hypersurface (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l)) :
    ∃ Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      (∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) ∧ Ψ.totalDegree ≤ Δ ∧ l45ImageEq S V Λ Λs Ψ := by
  classical
  have hrad := l45a_vanishing_radical (M := M) (n := S.h + 1 + ν + 1) (l45Img S Λ Λs '' V)
  have htop := l45a_top_ne (M := M) (hV.2.1.image (l45Img S Λ Λs))
  obtain ⟨Ψ, hΨne, hΨiff⟩ :=
    l45a_principal (d := S.h + 1 + ν) (vanishingIdeal M (l45Img S Λ Λs '' V)) hrad htop
      (l45a_codim_one S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs)
  have hΨJ : Ψ ∈ vanishingIdeal M (l45Img S Λ Λs '' V) := (hΨiff Ψ).2 dvd_rfl
  have hvanΨ : ∀ x ∈ V, eval (l45Img S Λ Λs x) Ψ = 0 := by
    intro x hx
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 hΨJ) (l45Img S Λ Λs x) ⟨x, hx, rfl⟩
  have hdivΨ : ∀ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      (∀ x ∈ V, eval (l45Img S Λ Λs x) R = 0) → Ψ ∣ R := by
    intro R hR
    apply (hΨiff R).1
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact hR x hx
  have hEq : l45ImageEq S V Λ Λs Ψ := ⟨hΨne, hvanΨ, hdivΨ⟩
  have hJne : vanishingIdeal M (l45Img S Λ Λs '' V) ≠ ⊥ := fun h => by
    rw [h, Submodule.mem_bot] at hΨJ
    exact hΨne hΨJ
  obtain ⟨R, hRJ, hRne, hRdeg⟩ :=
    l45a_small_eq (img := l45Img S Λ Λs '' V) (Δ := Δ) (l45a_deg_le S hV hdeg Λ Λs) hJne
  obtain ⟨g, hg⟩ := (hΨiff R).1 hRJ
  have hgne : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hRne hg
  have hΨdeg : Ψ.totalDegree ≤ Δ := by
    have h := MvPolynomial.totalDegree_mul_of_isDomain hΨne hgne
    rw [← hg] at h
    omega
  obtain ⟨Ψ', hΨ'fin, hΨ'deg, hΨ'eq⟩ := l45a_frob_normalize S hV k Λ hΛ Λs hΛs Ψ hEq
  exact ⟨Ψ', hΨ'fin, hΨ'deg.trans hΨdeg, hΨ'eq⟩

/-- Specialization `δ ↦ δ₀` (constants), `λ ↦` the variables of `MvPolynomial (Fin ν) M`,
`T ↦ X`, as a ring map into polynomials in `T` over `M[λ]` (used in L4-5b, L4-5c). -/
noncomputable def l45Spec (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M) (ν : ℕ) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) M →+* Polynomial (MvPolynomial (Fin ν) M) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : MvPolynomial (Fin ν) M →+* Polynomial (MvPolynomial (Fin ν) M)).comp
      (MvPolynomial.C : M →+* MvPolynomial (Fin ν) M))
    (Fin.append (Fin.append (fun i => Polynomial.C (MvPolynomial.C (δ₀ i)))
      (fun j => Polynomial.C (MvPolynomial.X j))) (fun _ : Fin 1 => Polynomial.X))

/-- Evaluating `l45Spec` at `λ` gives the `T`-polynomial of the `λ`-specialization. -/
theorem l45c_spec_eval (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M) (ν : ℕ)
    (lam : Fin ν → M) (P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    Polynomial.map (MvPolynomial.eval lam) (l45Spec S δ₀ ν P) =
      MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) P := by
  have key := MvPolynomial.map_eval₂Hom
    ((Polynomial.C : MvPolynomial (Fin ν) M →+* Polynomial (MvPolynomial (Fin ν) M)).comp
      (MvPolynomial.C : M →+* MvPolynomial (Fin ν) M))
    (Fin.append (Fin.append (fun i => Polynomial.C (MvPolynomial.C (δ₀ i)))
      (fun j => Polynomial.C (MvPolynomial.X j))) (fun _ : Fin 1 => Polynomial.X))
    (Polynomial.mapRingHom (MvPolynomial.eval lam)) P
  have hf : (Polynomial.mapRingHom (MvPolynomial.eval lam)).comp
      ((Polynomial.C : MvPolynomial (Fin ν) M →+* Polynomial (MvPolynomial (Fin ν) M)).comp
        (MvPolynomial.C : M →+* MvPolynomial (Fin ν) M)) = Polynomial.C := by
    ext a
    simp
  have hg : (fun i => (Polynomial.mapRingHom (MvPolynomial.eval lam))
      (Fin.append (Fin.append (fun i => Polynomial.C (MvPolynomial.C (δ₀ i)))
        (fun j => Polynomial.C (MvPolynomial.X j))) (fun _ : Fin 1 => Polynomial.X) i)) =
      Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp
      · simp
    · simp
  unfold l45Spec
  rw [← Polynomial.coe_mapRingHom, key, hf, hg]
  rfl

/-- Evaluating the `T`-polynomial of the `λ`-specialization at `T₀` gives the value of `P` at
`(δ₀, λ, T₀)`. -/
theorem l45c_eval_T (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M) (ν : ℕ)
    (lam : Fin ν → M) (T₀ : M) (P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    Polynomial.eval T₀ (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) P) =
      MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀)) P := by
  have key := MvPolynomial.map_eval₂Hom (Polynomial.C : M →+* Polynomial M)
    (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Polynomial.evalRingHom T₀) P
  have hf : (Polynomial.evalRingHom T₀).comp (Polynomial.C : M →+* Polynomial M) = RingHom.id M := by
    ext a
    simp
  have hg : (fun i => (Polynomial.evalRingHom T₀)
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) i)) =
      Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp
      · simp
    · simp
  erw [← Polynomial.coe_evalRingHom, key, hf, hg]
  rfl

/-- The pointwise degree and leading-coefficient clause in `lem:near` forces one uniform
positive degree after specializing `δ = δ₀`: a polynomial over the infinite field `M` whose
evaluations lie in `{0, a}` is constant. -/
private lemma l45c_uniform_specialized_degree (S : FrobSystem 𝔽) {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
    (cl : MvPolynomial (Fin (S.h + 1)) M)
    (hspec : ∀ lam : Fin ν → M,
      let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i))
          (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
      0 < p.natDegree ∧ p.leadingCoeff = MvPolynomial.eval δ₀ cl) :
    ∃ d : ℕ, 0 < d ∧
      (l45Spec S δ₀ ν Ψ).natDegree = d ∧
      (l45Spec S δ₀ ν Ψ).coeff d = MvPolynomial.C (MvPolynomial.eval δ₀ cl) := by
  classical
  let q := l45Spec S δ₀ ν Ψ
  let a := MvPolynomial.eval δ₀ cl
  have hqne : q ≠ 0 := by
    intro hq
    obtain ⟨hpos, _⟩ := hspec (fun _ => 0)
    have hp := l45c_spec_eval S δ₀ ν (fun _ => 0) Ψ
    have hp0 : MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i))
          (fun _ : Fin ν => Polynomial.C 0))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ = 0 := by
      simpa [q, hq] using hp.symm
    rw [hp0] at hpos
    simp at hpos
  let d := q.natDegree
  have htop : q.coeff d ≠ 0 := by
    rw [show d = q.natDegree from rfl, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hqne
  have heval : ∀ lam : Fin ν → M,
      MvPolynomial.eval lam (q.coeff d) = 0 ∨ MvPolynomial.eval lam (q.coeff d) = a := by
    intro lam
    obtain ⟨hpos, hlc⟩ := hspec lam
    have hmap := l45c_spec_eval S δ₀ ν lam Ψ
    by_cases hz : MvPolynomial.eval lam (q.coeff d) = 0
    · exact Or.inl hz
    · have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
        (MvPolynomial.eval lam) hz
      have hlc' := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
        (MvPolynomial.eval lam) hz
      rw [hmap] at hdeg hlc'
      have hcoeff : (l45Spec S δ₀ ν Ψ).leadingCoeff = q.coeff d := by
        simp [q, d, Polynomial.coeff_natDegree]
      rw [hcoeff] at hlc'
      exact Or.inr (by simpa [a] using hlc'.symm.trans hlc)
  have hzero : q.coeff d * (q.coeff d - MvPolynomial.C a) = 0 := by
    apply MvPolynomial.funext
    intro lam
    rcases heval lam with h | h <;> simp [h]
  have htop_eq : q.coeff d = MvPolynomial.C a := by
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · exact (htop hzero).elim
    · exact sub_eq_zero.mp hzero
  have ha : a ≠ 0 := by
    intro ha0
    apply htop
    rw [htop_eq, ha0, MvPolynomial.C_0]
  have hdpos : 0 < d := by
    obtain ⟨hpos, _⟩ := hspec (fun _ => 0)
    have hmap := l45c_spec_eval S δ₀ ν (fun _ => 0) Ψ
    have hle : (Polynomial.map (MvPolynomial.eval (fun _ : Fin ν => (0 : M))) q).natDegree ≤
        q.natDegree := Polynomial.natDegree_map_le
    rw [hmap] at hle
    omega
  exact ⟨d, hdpos, rfl, htop_eq⟩

/-- A common root of two positive-degree polynomials over a field forces their ordinary resultant
to vanish. -/
theorem l45c_resultant_eq_zero_of_common_root {K : Type*} [Field K]
    {f g : Polynomial K} {x : K}
    (hfd : 0 < f.natDegree) (hgd : 0 < g.natDegree)
    (hf : Polynomial.eval x f = 0) (hg : Polynomial.eval x g = 0) :
    Polynomial.resultant f g = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0] at hfd
  by_cases hg0 : g = 0
  · simp [hg0] at hgd
  rw [Polynomial.resultant_eq_zero_iff]
  refine ⟨Or.inl hf0, ?_⟩
  intro hcop
  have hmap := hcop.map (Polynomial.evalRingHom x)
  simpa [hf, hg] using hmap

/-- Bridge from `M[δ, λ, T]` to polynomials in `T` over `M[δ, λ]` (`T` is the last variable;
the `δ, λ` variables stay as variables). Used in L4-5c. -/
noncomputable def l45Poly (h ν : ℕ) :
    MvPolynomial (Fin (h + 1 + ν + 1)) M →+* Polynomial (MvPolynomial (Fin (h + 1 + ν)) M) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.append (fun k => Polynomial.C (MvPolynomial.X k)) (fun _ : Fin 1 => Polynomial.X))

/-- Specialization `δ ↦ δ₀` (constants) and keeping `λ` as variables, from `M[δ, λ]` to
`M[λ]`. -/
noncomputable def l45Psi {h : ℕ} (δ₀ : Fin (h + 1) → M) (ν' : ℕ) :
    MvPolynomial (Fin (h + 1 + ν')) M →+* MvPolynomial (Fin ν') M :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.append (fun i => MvPolynomial.C (δ₀ i)) (fun j => MvPolynomial.X j))

/-- L4-5c bridge 1 (sorried). Evaluating `Q` at `(p, t)` is evaluating the `T`-polynomial
`l45Poly Q` over `M[δ, λ]` at `p` and then at `t`. -/
theorem l45c_eval_poly {h ν : ℕ} (p : Fin (h + 1 + ν) → M) (t : M)
    (Q : MvPolynomial (Fin (h + 1 + ν + 1)) M) :
    MvPolynomial.eval (Fin.append p (fun _ : Fin 1 => t)) Q =
      Polynomial.eval t (Polynomial.map (MvPolynomial.aeval p).toRingHom (l45Poly h ν Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [l45Poly]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul]
    rw [hf]
    congr 1
    have hX : l45Poly h ν (MvPolynomial.X i) =
        (Fin.append (fun k : Fin (h + 1 + ν) =>
          (Polynomial.C (MvPolynomial.X k) : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M))) i) := by
      simp [l45Poly]
    rw [hX]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · have hk : Fin.castSucc k = Fin.castAdd 1 k := rfl
      rw [hk, Fin.append_left, MvPolynomial.eval_X, Fin.append_left]
      simp
    · have hl : (Fin.append (fun k : Fin (h + 1 + ν) =>
          (Polynomial.C (MvPolynomial.X k) : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M))))
          (Fin.last (h + 1 + ν)) = Polynomial.X := Fin.append_right _ _ 0
      rw [hl]
      simp
      exact Fin.append_right _ _ 0

/-- L4-5c bridge 2. The specialization `l45Spec` factors through `l45Poly`. -/
theorem l45c_spec_poly {ν : ℕ} (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M)
    (Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    l45Spec S δ₀ ν Q = Polynomial.map (l45Psi δ₀ ν) (l45Poly S.h ν Q) := by
  have key : (Polynomial.mapRingHom (l45Psi δ₀ ν)).comp (l45Poly S.h ν) = l45Spec S δ₀ ν := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [l45Poly, l45Spec, l45Psi]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [l45Poly, l45Spec, l45Psi, Fin.append_left]
        · simp [l45Poly, l45Spec, l45Psi, Fin.append_left, Fin.append_right]
      · simp [l45Poly, l45Spec, l45Psi, Fin.append_right]
  simpa using (DFunLike.congr_fun key Q).symm

/-- L4-5c bridge 3 (sorried). The `δ`-only leading coefficient `cl` of `l45StrongLead` lies in
the `M[δ, λ]`-coefficient ring, is constant in `λ`, and specializes to `eval δ₀ cl`. -/
theorem l45c_psi_rename {h ν : ℕ} (δ₀ : Fin (h + 1) → M) (cl : MvPolynomial (Fin (h + 1)) M) :
    l45Psi δ₀ ν (MvPolynomial.rename (Fin.castAdd ν) cl) =
      MvPolynomial.C (MvPolynomial.eval δ₀ cl) := by
  unfold l45Psi
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hg : (Fin.append (fun i => MvPolynomial.C (δ₀ i)) (fun j => MvPolynomial.X j) :
      Fin (h + 1 + ν) → MvPolynomial (Fin ν) M) ∘ Fin.castAdd ν =
      fun i => MvPolynomial.C (δ₀ i) := by
    funext i
    simp
  rw [hg]
  exact (MvPolynomial.eval₂_comp_left (MvPolynomial.C : M →+* MvPolynomial (Fin ν) M)
    (RingHom.id M) δ₀ cl).symm

private lemma l45b_natDegree_prod_pow_le {K σ : Type*} [CommSemiring K] [DecidableEq σ]
    (f : σ → Polynomial K) (μ : σ →₀ ℕ) (j : σ) (hf : ∀ i, i ≠ j → (f i).natDegree = 0)
    (hfj : (f j).natDegree ≤ 1) :
    (∏ i ∈ μ.support, f i ^ μ i).natDegree ≤ μ j := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ μ.support, (f i ^ μ i).natDegree
      ≤ ∑ i ∈ μ.support, (if i = j then μ j else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hij : i = j
        · subst hij
          simp only [if_true]
          exact Polynomial.natDegree_pow_le.trans (by nlinarith [hfj])
        · rw [if_neg hij]
          exact Polynomial.natDegree_pow_le.trans (by simp [hf i hij])
    _ ≤ μ j := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp

private lemma l45b_eval₂_natDegree_lt {A K σ : Type*} [CommSemiring A] [CommSemiring K]
    [DecidableEq σ] (φ : A →+* Polynomial K) (hφ : ∀ a, (φ a).natDegree = 0)
    (f : σ → Polynomial K) (j : σ)
    (hf : ∀ i, i ≠ j → (f i).natDegree = 0) (hfj : (f j).natDegree ≤ 1)
    (R : MvPolynomial σ A) (d : ℕ) (hd : 0 < d) (hR : ∀ μ ∈ R.support, μ j < d) :
    (MvPolynomial.eval₂ φ f R).natDegree < d := by
  rw [MvPolynomial.eval₂_eq]
  have hle : (∑ μ ∈ R.support, φ (R.coeff μ) * ∏ i ∈ μ.support, f i ^ μ i).natDegree
      ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun μ hμ => ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [hφ, zero_add]
    have := hR μ hμ
    exact (l45b_natDegree_prod_pow_le f μ j hf hfj).trans (by omega)
  omega

private lemma l45b_poly_X_last {h ν : ℕ} :
    l45Poly (M := M) h ν (MvPolynomial.X (Fin.last (h + 1 + ν))) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)) := by
  simp only [l45Poly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  exact Fin.append_right _ _ 0

/-- L4-5c bridge 4. Leading coefficient in `T` of `l45Poly Ψ` under the strong
leading form of `Ψ`: degree `d > 0`, leading coefficient `cl` (over `M[δ, λ]`). -/
theorem l45c_lead_poly {h ν : ℕ} {δ₀ : Fin (h + 1) → M}
    {Ψ : MvPolynomial (Fin (h + 1 + ν + 1)) M} {cl : MvPolynomial (Fin (h + 1)) M}
    (H : l45StrongLead δ₀ Ψ cl) :
    0 < (l45Poly h ν Ψ).natDegree ∧
      (l45Poly h ν Ψ).leadingCoeff = MvPolynomial.rename (Fin.castAdd ν) cl := by
  obtain ⟨d, R, hd, hΨ, hR, hcl⟩ := H
  have hrn : l45Poly h ν
      (MvPolynomial.rename (fun i : Fin (h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) =
      Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl) := by
    have key : (l45Poly h ν).comp
        (MvPolynomial.rename (fun i : Fin (h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))).toRingHom =
        (Polynomial.C : MvPolynomial (Fin (h + 1 + ν)) M →+* Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)).comp
          (MvPolynomial.rename (Fin.castAdd ν)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [l45Poly]
      · simp [l45Poly, Fin.append_left]
    exact DFunLike.congr_fun key cl
  have hc0 : MvPolynomial.rename (Fin.castAdd ν) cl ≠ 0 := by
    intro h0
    apply hcl
    have hcl0 : cl = 0 := by
      apply MvPolynomial.rename_injective (Fin.castAdd ν) (Fin.castAdd_injective _ _)
      rw [h0, map_zero]
    rw [hcl0, map_zero]
  have hp : l45Poly h ν Ψ = Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl) *
      Polynomial.X ^ d + l45Poly h ν R := by
    rw [hΨ, map_add, map_mul, map_pow, hrn, l45b_poly_X_last]
  have hfl : (Fin.append (fun k : Fin (h + 1 + ν) =>
      (Polynomial.C (MvPolynomial.X k) : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)))
      (Fin.last (h + 1 + ν))) = Polynomial.X := Fin.append_right _ _ 0
  have hQ : (l45Poly h ν R).natDegree < d := by
    have := l45b_eval₂_natDegree_lt (A := M) (K := MvPolynomial (Fin (h + 1 + ν)) M)
      (Polynomial.C.comp MvPolynomial.C) (fun a => by simp)
      (Fin.append (fun k => Polynomial.C (MvPolynomial.X k)) (fun _ : Fin 1 => Polynomial.X))
      (Fin.last (h + 1 + ν))
      (fun i hi => by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · have hk : Fin.castSucc k = Fin.castAdd 1 k := rfl
          rw [hk]
          simp [Fin.append_left]
        · exact absurd rfl hi)
      (by rw [hfl]; simp) R d hd hR
    exact this
  have hCX : (Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl) *
      Polynomial.X ^ d : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)).natDegree = d :=
    Polynomial.natDegree_C_mul_X_pow d _ hc0
  have hlt : (l45Poly h ν R).natDegree <
      (Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl) *
        Polynomial.X ^ d : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)).natDegree := by
    rw [hCX]; exact hQ
  constructor
  · rw [hp, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hCX]
    exact hd
  · rw [hp, Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_C_mul_X_pow]

/-- L4-5c bridge 5. `l45Poly` is surjective: every polynomial in `T` over `M[δ, λ]`
is the image of a polynomial in `M[δ, λ, T]`. -/
theorem l45c_poly_surj {h ν : ℕ} (R : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)) :
    ∃ Q : MvPolynomial (Fin (h + 1 + ν + 1)) M, l45Poly h ν Q = R := by
  have hC : ∀ a : MvPolynomial (Fin (h + 1 + ν)) M,
      ∃ Q : MvPolynomial (Fin (h + 1 + ν + 1)) M,
        l45Poly h ν Q = Polynomial.C a := by
    intro a
    refine ⟨MvPolynomial.rename (Fin.castAdd 1) a, ?_⟩
    have key : (l45Poly h ν).comp (MvPolynomial.rename (Fin.castAdd 1)).toRingHom =
        (Polynomial.C : MvPolynomial (Fin (h + 1 + ν)) M →+* Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
      · simp [l45Poly]
      · simp [l45Poly, Fin.append_left]
    exact DFunLike.congr_fun key a
  have hX : l45Poly h ν (MvPolynomial.X (Fin.last (h + 1 + ν))) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)) := by
    simp only [l45Poly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact Fin.append_right _ _ 0
  induction R using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    obtain ⟨P1, h1⟩ := hp
    obtain ⟨Q1, h2⟩ := hq
    exact ⟨P1 + Q1, by simp [h1, h2]⟩
  | monomial n a ih =>
    obtain ⟨P1, h1⟩ := ih
    refine ⟨P1 * MvPolynomial.X (Fin.last (h + 1 + ν)), ?_⟩
    simp [h1, hX, pow_succ, mul_assoc]

section L45dClear

universe l45dv

open Polynomial MvPolynomial

variable {P : Type*} [CommRing P] {N : ℕ}

/-- Determinant trick: an element preserving a finitely generated submodule containing `1` is
integral. -/
theorem l45dK_isIntegral_of_stable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (N : Submodule K B) (hN : N.FG) (h1 : (1 : B) ∈ N) (x : B) (hx : ∀ n ∈ N, x * n ∈ N) :
    IsIntegral K x := by
  classical
  haveI : Module.Finite K N := Module.Finite.iff_fg.mpr hN
  let f : Module.End K N :=
    { toFun := fun n => ⟨x * n, hx n n.2⟩
      map_add' := fun a b => Subtype.ext (mul_add x a b)
      map_smul' := fun r n => Subtype.ext (by simp) }
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero K f
  have key : ∀ q : K[X], ∀ v : N, ((Polynomial.aeval f q v : N) : B) =
      Polynomial.aeval x q * (v : B) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      intro v
      simp [Polynomial.aeval_C, Module.algebraMap_end_apply, Algebra.smul_def]
    | add p q hp hq =>
      intro v
      simp [map_add, hp, hq, add_mul]
    | monomial n a ih =>
      intro v
      rw [show (Polynomial.C a * Polynomial.X ^ (n + 1) : K[X]) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X by ring, map_mul, Polynomial.aeval_X,
        _root_.mul_apply_eq_comp, ih]
      rw [map_mul (Polynomial.aeval x) (Polynomial.C a * Polynomial.X ^ n) Polynomial.X,
        Polynomial.aeval_X]
      rw [mul_assoc]
      rfl
  have h0 := key p ⟨1, h1⟩
  rw [hp] at h0
  refine ⟨p, hpm, ?_⟩
  rw [← Polynomial.aeval_def]
  simpa using h0.symm


/-- Relation `G_l(X_l)` in the polynomial ring over `P` in the variables `X_l`. -/
noncomputable def l45dKGen (G : Fin N → P[X]) (l : Fin N) : MvPolynomial (Fin N) P :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l) (G l)

/-- The ideal of relations `G_l(X_l) = 0`. -/
noncomputable def l45dKI (G : Fin N → P[X]) : Ideal (MvPolynomial (Fin N) P) :=
  Ideal.span (Set.range (l45dKGen G))

/-- The algebra `P[s] / (G_l(s_l))`. -/
abbrev l45dKB (G : Fin N → P[X]) := MvPolynomial (Fin N) P ⧸ l45dKI G

/-- The monomial `s^e` in the algebra. -/
noncomputable def l45dKMono (G : Fin N → P[X]) (e : Fin N → ℕ) : l45dKB G :=
  Ideal.Quotient.mk (l45dKI G) (∏ j, MvPolynomial.X j ^ e j)

/-- The box of exponents `e_l < deg G_l`. -/
def l45dKBox (G : Fin N → P[X]) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun l => Finset.range (G l).natDegree

/-- The `P`-submodule spanned by the box monomials. -/
noncomputable def l45dKM0 (G : Fin N → P[X]) : Submodule P (l45dKB G) :=
  Submodule.span P (l45dKMono G '' ↑(l45dKBox G))

lemma l45dK_mk_gen (G : Fin N → P[X]) (l : Fin N) :
    Ideal.Quotient.mk (l45dKI G) (l45dKGen G l) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, rfl⟩)

lemma l45dK_lead_rel (G : Fin N → P[X]) (l : Fin N) :
    Ideal.Quotient.mk (l45dKI G) (MvPolynomial.C (G l).leadingCoeff *
        MvPolynomial.X l ^ (G l).natDegree) =
      - ∑ k ∈ Finset.range (G l).natDegree,
        Ideal.Quotient.mk (l45dKI G) (MvPolynomial.C ((G l).coeff k) * MvPolynomial.X l ^ k) := by
  have h := l45dK_mk_gen G l
  unfold l45dKGen at h
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ] at h
  rw [Polynomial.leadingCoeff]
  simp only [map_mul, map_pow] at h ⊢
  linear_combination h

lemma l45dK_mono_update (e : Fin N → ℕ) (l : Fin N) (k : ℕ) :
    (∏ j, MvPolynomial.X j ^ Function.update e l k j : MvPolynomial (Fin N) P) =
      MvPolynomial.X l ^ k * ∏ j ∈ Finset.univ.erase l, MvPolynomial.X j ^ e j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

lemma l45dK_mono_split (e : Fin N → ℕ) (l : Fin N) :
    (∏ j, MvPolynomial.X j ^ e j : MvPolynomial (Fin N) P) =
      MvPolynomial.X l ^ e l * ∏ j ∈ Finset.univ.erase l, MvPolynomial.X j ^ e j := by
  have := l45dK_mono_update (P := P) e l (e l)
  rwa [Function.update_eq_self] at this

lemma l45dK_box_update {G : Fin N → P[X]} {e : Fin N → ℕ} (he : e ∈ l45dKBox G) (l : Fin N)
    {k : ℕ} (hk : k < (G l).natDegree) : Function.update e l k ∈ l45dKBox G := by
  unfold l45dKBox at *
  rw [Fintype.mem_piFinset] at *
  intro j
  by_cases hj : j = l
  · subst hj
    simp [hk]
  · rw [Function.update_of_ne hj]
    exact he j

lemma l45dK_mono_mem {G : Fin N → P[X]} {e : Fin N → ℕ} (he : e ∈ l45dKBox G) :
    l45dKMono G e ∈ l45dKM0 G :=
  Submodule.subset_span ⟨e, he, rfl⟩

lemma l45dK_smul_mk (G : Fin N → P[X]) (c : P) (p : MvPolynomial (Fin N) P) :
    algebraMap P (l45dKB G) c * Ideal.Quotient.mk (l45dKI G) p =
      Ideal.Quotient.mk (l45dKI G) (MvPolynomial.C c * p) := by
  show Ideal.Quotient.mk _ (MvPolynomial.C c) * _ = _
  rw [← map_mul]


lemma l45dK_closure {G : Fin N → P[X]} (c : P) (hdvd : ∀ l, (G l).leadingCoeff ∣ c) (l : Fin N)
    {e : Fin N → ℕ} (he : e ∈ l45dKBox G) :
    algebraMap P (l45dKB G) c * (Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l) *
      l45dKMono G e) ∈ l45dKM0 G := by
  have hlt : e l < (G l).natDegree := Finset.mem_range.mp (Fintype.mem_piFinset.mp he l)
  have hX : Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l) * l45dKMono G e =
      Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l * ∏ j, MvPolynomial.X j ^ e j) := by
    unfold l45dKMono; rw [map_mul]
  rw [hX]
  by_cases hcase : e l + 1 < (G l).natDegree
  · have hu : (MvPolynomial.X l * ∏ j, MvPolynomial.X j ^ e j : MvPolynomial (Fin N) P) =
        ∏ j, MvPolynomial.X j ^ Function.update e l (e l + 1) j := by
      rw [l45dK_mono_update, l45dK_mono_split e l]
      ring
    rw [hu, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (l45dK_mono_mem (l45dK_box_update he l hcase))
  · have hd : (G l).natDegree = e l + 1 := by omega
    obtain ⟨u, hu⟩ := hdvd l
    have hXR : (MvPolynomial.X l * ∏ j, MvPolynomial.X j ^ e j : MvPolynomial (Fin N) P) =
        MvPolynomial.X l ^ (G l).natDegree * ∏ j ∈ Finset.univ.erase l,
          MvPolynomial.X j ^ e j := by
      rw [l45dK_mono_split e l, hd]
      ring
    rw [hXR, l45dK_smul_mk]
    have hsplit : (MvPolynomial.C c * (MvPolynomial.X l ^ (G l).natDegree *
        ∏ j ∈ Finset.univ.erase l, MvPolynomial.X j ^ e j) : MvPolynomial (Fin N) P) =
        (MvPolynomial.C u * ∏ j ∈ Finset.univ.erase l, MvPolynomial.X j ^ e j) *
          (MvPolynomial.C (G l).leadingCoeff * MvPolynomial.X l ^ (G l).natDegree) := by
      rw [hu, map_mul]
      ring
    rw [hsplit, map_mul, l45dK_lead_rel]
    rw [show ∀ (x : l45dKB G) (y : l45dKB G), x * -y = -(x * y) from fun x y => by ring]
    rw [Finset.mul_sum]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k hk
    have hk' : k < (G l).natDegree := Finset.mem_range.mp hk
    have hterm : (MvPolynomial.C u * ∏ j ∈ Finset.univ.erase l, MvPolynomial.X j ^ e j) *
        (MvPolynomial.C ((G l).coeff k) * MvPolynomial.X l ^ k) =
        MvPolynomial.C (u * (G l).coeff k) * ∏ j, MvPolynomial.X j ^ Function.update e l k j := by
      rw [l45dK_mono_update, map_mul]
      ring
    rw [← map_mul, hterm, ← l45dK_smul_mk, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (l45dK_mono_mem (l45dK_box_update he l hk'))

/-- The element `c · ∑ a_l X_l` of the algebra `P[s]/(G_l(s_l))` is integral over `P`
(determinant trick on the box span). -/
lemma l45dK_integral {G : Fin N → P[X]} (hdeg : ∀ l, 0 < (G l).natDegree) (c : P) (a : Fin N → P)
    (hdvd : ∀ l, (G l).leadingCoeff ∣ c) :
    IsIntegral P (algebraMap P (l45dKB G) c *
      ∑ l, algebraMap P (l45dKB G) (a l) * Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l)) := by
  set x := algebraMap P (l45dKB G) c *
    ∑ l, algebraMap P (l45dKB G) (a l) * Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l) with hx
  have hfin : (l45dKMono G '' ↑(l45dKBox G)).Finite := (Finset.finite_toSet _).image _
  have hfg : (l45dKM0 G).FG := Submodule.fg_span hfin
  have hone : (1 : l45dKB G) ∈ l45dKM0 G := by
    have h0 : (0 : Fin N → ℕ) ∈ l45dKBox G := by
      unfold l45dKBox
      rw [Fintype.mem_piFinset]
      intro l
      exact Finset.mem_range.mpr (hdeg l)
    have : l45dKMono G 0 = 1 := by simp [l45dKMono]
    rw [← this]
    exact l45dK_mono_mem h0
  have hstab : ∀ n ∈ l45dKM0 G, x * n ∈ l45dKM0 G := by
    have hle : l45dKM0 G ≤ (l45dKM0 G).comap (LinearMap.mulLeft P x) := by
      unfold l45dKM0
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      show x * l45dKMono G e ∈ l45dKM0 G
      have hsum : x * l45dKMono G e = ∑ l, algebraMap P (l45dKB G) (a l) *
          (algebraMap P (l45dKB G) c * (Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l) *
            l45dKMono G e)) := by
        rw [hx, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      rw [hsum]
      refine Submodule.sum_mem _ (fun l _ => ?_)
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (l45dK_closure c hdvd l he)
    exact fun n hn => hle hn
  exact l45dK_isIntegral_of_stable (l45dKM0 G) hfg hone x hstab

/-- Generic universal clearing (the determinant trick over `P[s]/(G_l(s_l))`). -/
theorem l45dK_clear_generic [IsDomain P] (G : Fin N → P[X]) (c : P) (a : Fin N → P)
    (hdvd : ∀ l, (G l).leadingCoeff ∣ c) (hdeg : ∀ l, 0 < (G l).natDegree) :
    ∃ (n : ℕ) (R : P[X]), R.leadingCoeff = c ^ n ∧
      ∀ (T : Type l45dv) [CommRing T] (φ : P →+* T) (s : Fin N → T),
        (∀ l, Polynomial.eval (s l) (Polynomial.map φ (G l)) = 0) →
        Polynomial.eval (∑ l, φ (a l) * s l) (Polynomial.map φ R) = 0 := by
  classical
  by_cases hc : c = 0
  · refine ⟨1, 0, by simp [hc], ?_⟩
    intro T _ φ s _
    simp
  · obtain ⟨q, hqm, hq⟩ := l45dK_integral hdeg c a hdvd
    refine ⟨q.natDegree, q.comp (Polynomial.C c * Polynomial.X), ?_, ?_⟩
    · have hne : (Polynomial.C c * Polynomial.X : P[X]).natDegree ≠ 0 := by
        rw [Polynomial.natDegree_C_mul_X c hc]
        exact one_ne_zero
      rw [Polynomial.leadingCoeff_comp hne, hqm.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C_mul_X]
    · intro T _ φ s hs
      let Ψ : MvPolynomial (Fin N) P →+* T := MvPolynomial.eval₂Hom φ s
      have hcomp : Ψ.comp MvPolynomial.C = φ := by
        ext p
        simp [Ψ]
      have hgen : ∀ l, Ψ (l45dKGen G l) = 0 := by
        intro l
        unfold l45dKGen
        rw [Polynomial.hom_eval₂, hcomp]
        have hXs : Ψ (MvPolynomial.X l) = s l := by simp [Ψ]
        rw [hXs]
        have := hs l
        rw [Polynomial.eval_map] at this
        exact this
      have hI : l45dKI G ≤ RingHom.ker Ψ :=
        Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hgen l)
      let ψ : l45dKB G →+* T := Ideal.Quotient.lift (l45dKI G) Ψ (fun p hp => hI hp)
      have hψC : ∀ p : P, ψ (algebraMap P (l45dKB G) p) = φ p := by
        intro p
        show Ψ (MvPolynomial.C p) = φ p
        exact DFunLike.congr_fun hcomp p
      have hψX : ∀ l, ψ (Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l)) = s l := by
        intro l
        show Ψ (MvPolynomial.X l) = s l
        simp [Ψ]
      have hcomp2 : ψ.comp (algebraMap P (l45dKB G)) = φ := RingHom.ext hψC
      have h1 := congrArg ψ hq
      rw [Polynomial.hom_eval₂, hcomp2, map_zero] at h1
      have hψx : ψ (algebraMap P (l45dKB G) c *
          ∑ l, algebraMap P (l45dKB G) (a l) * Ideal.Quotient.mk (l45dKI G) (MvPolynomial.X l)) =
          φ c * ∑ l, φ (a l) * s l := by
        rw [map_mul, hψC, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [map_mul, hψC, hψX]
      rw [hψx, ← Polynomial.eval_map] at h1
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simpa [Polynomial.map_mul, Polynomial.eval_mul] using h1

end L45dClear

/-- L4-5c core (universal clearing by the determinant trick). Let `G_l` be
polynomials in `T` over `P = M[δ, λ]` with positive degree and leading coefficients dividing
`c`. Then there is a polynomial `R` over `P` with leading coefficient `c ^ n` such that for
every `M`-algebra map `φ : P → M` and every `s` with `G_l^φ(s_l) = 0`, the value of `R^φ` at
`∑ Λs_l s_l` vanishes. Route: `B = P[s]/(G_l(s_l))` is generated by the monomials `s^e`,
`e_l < deg G_l`; `c · T · s^e` lies in their `P`-span (reduce `s_l^{d_l}` using
`c_l ∣ c`); the matrix `A` of this action gives `det(c T - A) · 1 = 0`, so `R := det(Y - A)`
composed with `c X` has leading coefficient `c^n` and vanishes at `T`. No localization is
needed, so points with `c(φ) = 0` are covered. -/
theorem l45c_clear_univ {h ν N : ℕ} (G : Fin N → Polynomial (MvPolynomial (Fin (h + 1 + ν)) M))
    (c : MvPolynomial (Fin (h + 1 + ν)) M) (Λs : Fin N → M)
    (hdvd : ∀ l, (G l).leadingCoeff ∣ c) (hdeg : ∀ l, 0 < (G l).natDegree) :
    ∃ (n : ℕ) (R : Polynomial (MvPolynomial (Fin (h + 1 + ν)) M)),
      R.leadingCoeff = c ^ n ∧
      ∀ (φ : MvPolynomial (Fin (h + 1 + ν)) M →ₐ[M] M) (s : Fin N → M),
        (∀ l, Polynomial.eval (s l) (Polynomial.map φ.toRingHom (G l)) = 0) →
        Polynomial.eval (∑ l, Λs l * s l) (Polynomial.map φ.toRingHom R) = 0 := by
  obtain ⟨n, R, hR, hgen⟩ := l45dK_clear_generic G c (fun l => MvPolynomial.C (Λs l)) hdvd hdeg
  refine ⟨n, R, hR, fun φ s hs => ?_⟩
  have hφ : ∀ l, φ.toRingHom (MvPolynomial.C (Λs l)) = Λs l := fun l => by simp
  have := hgen M φ.toRingHom s hs
  simpa [hφ] using this

/-- L4-5 helper (integral relation for `Λ_* ∘ s`, global over `V`). Route: each `s_l` is
integral over `M[δ, λ]` after clearing the leading coefficient `L_l(δ, λ)` of `Ψl`, whose
specialization at `δ₀` is the nonzero constant `eval δ₀ cl` (from `hint`, constancy in `λ`). The
resultant of `Ψl(s_l)` against `T - ∑ Λs_l s_l` (times powers of the `L_l`) gives `R` vanishing on
all of the image of `V`, with `T`-leading coefficient at `δ₀` a nonzero constant. -/
theorem l45c_integral_relation (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl) :
    ∃ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      (∀ x ∈ V, eval (l45Img S Λ Λs x) R = 0) ∧
      ∃ a : M, a ≠ 0 ∧ (l45Spec S δ₀ ν R).leadingCoeff = MvPolynomial.C a := by
  classical
  choose Ψ cl hV hlead using hint
  simp only [l45StrongLead] at hlead
  have hbr := fun l => l45c_lead_poly (ν := ν) (hlead l)
  have hdvd : ∀ l, (l45Poly S.h ν (Ψ l)).leadingCoeff ∣
      ∏ l', MvPolynomial.rename (Fin.castAdd ν) (cl l') := fun l => by
    rw [(hbr l).2]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  have hdeg : ∀ l, 0 < (l45Poly S.h ν (Ψ l)).natDegree := fun l => (hbr l).1
  obtain ⟨n, R0, hR0lc, hR0⟩ := l45c_clear_univ (fun l => l45Poly S.h ν (Ψ l))
    (∏ l', MvPolynomial.rename (Fin.castAdd ν) (cl l')) Λs hdvd hdeg
  obtain ⟨Rmv, hRmv⟩ := l45c_poly_surj R0
  refine ⟨Rmv, ?_, ?_⟩
  · intro x hx
    have hrel : ∀ l, Polynomial.eval (S.nonMark x l)
        (Polynomial.map (MvPolynomial.aeval
          (Fin.append (fun i => x (S.mark i)) (fun j => ∑ l', Λ j l' * S.nonMark x l'))).toRingHom
          (l45Poly S.h ν (Ψ l))) = 0 := by
      intro l
      rw [← l45c_eval_poly]
      exact hV l x hx
    have key := hR0 (MvPolynomial.aeval
          (Fin.append (fun i => x (S.mark i)) (fun j => ∑ l', Λ j l' * S.nonMark x l')))
      (fun l => S.nonMark x l) hrel
    unfold l45Img
    rw [l45c_eval_poly, hRmv]
    exact key
  · have hspec : l45Spec S δ₀ ν Rmv = Polynomial.map (l45Psi δ₀ ν) R0 := by
      rw [l45c_spec_poly S δ₀ Rmv, hRmv]
    have hcl0 : ∀ l, MvPolynomial.eval δ₀ (cl l) ≠ 0 := fun l => by
      obtain ⟨_, _, _, _, _, h0⟩ := hlead l
      exact h0
    have hne : (∏ l, MvPolynomial.eval δ₀ (cl l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l _ => hcl0 l)
    have hψc : l45Psi δ₀ ν (∏ l', MvPolynomial.rename (Fin.castAdd ν) (cl l')) =
        MvPolynomial.C (∏ l, MvPolynomial.eval δ₀ (cl l)) := by
      rw [map_prod]
      simp_rw [l45c_psi_rename]
      rw [← map_prod MvPolynomial.C]
    have hlc : l45Psi δ₀ ν R0.leadingCoeff ≠ 0 := by
      rw [hR0lc, map_pow, hψc]
      exact pow_ne_zero _ (by rwa [ne_eq, MvPolynomial.C_eq_zero])
    rw [hspec, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, hR0lc, map_pow, hψc]
    exact ⟨(∏ l, MvPolynomial.eval δ₀ (cl l)) ^ n, pow_ne_zero _ hne, by rw [map_pow]⟩

/-- L4-5c2 helper (a prime of the coordinate ring over `ker(ev_{δ₀})` gives a point). Route: the
residue field of `Q` is a domain finitely generated over `𝔽` and contains `𝔽(δ₀)` (the fraction
field of `𝔽[δ]/ker`, which is `𝔽[δ₀] ⊆ M`). Tensoring with `𝔽(δ₀)` gives a nonzero finitely
generated `𝔽(δ₀)`-algebra; a maximal ideal has residue field finite over `𝔽(δ₀)` (Zariski's
lemma), which embeds over `𝔽(δ₀)` into the algebraically closed `M`. The images of the
coordinates give `x ∈ M^m` with `δ(x) = δ₀`, vanishing on `I_𝔽(V)`, hence `x ∈ V` because
`V = zeroLocus (I_𝔽(V))` (`V` is `𝔽`-closed). -/
theorem l45c2_point_of_prime (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (δ₀ : Fin (S.h + 1) → M)
    (Q : PrimeSpectrum (MvPolynomial (Fin S.m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V))
    (hQ : PrimeSpectrum.comap (l45cMarkRing S V) Q =
      ⟨RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin (S.h + 1)) 𝔽 →ₐ[𝔽] M).toRingHom,
        RingHom.ker_isPrime _⟩) :
    (S.fibre V δ₀).Nonempty := by
  obtain ⟨x, hxV, hx⟩ := l45c2b_point S.mark V hV.1 δ₀ Q hQ
  exact ⟨x, hxV, hx⟩

/-- L4-5 helper (the fibre over `δ₀` is nonempty). Route: `δ(V)` is Zariski dense (`hdom`) and
constructible (Chevalley), so it contains a dense open set `D(g)`; `hδ₀` says `g(δ₀) ≠ 0`, so the
point `ker(ev_{δ₀})` lies in `D(g)` and is in the image; then `l45c2_point_of_prime`. -/
theorem l45c_fibre_nonempty (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) :
    (S.fibre V δ₀).Nonempty := by
  obtain ⟨g, hg0, hgen⟩ := l45c2_generic_open S hV hdom
  let δp : PrimeSpectrum (MvPolynomial (Fin (S.h + 1)) 𝔽) :=
    ⟨RingHom.ker (MvPolynomial.aeval δ₀ : MvPolynomial (Fin (S.h + 1)) 𝔽 →ₐ[𝔽] M).toRingHom,
      RingHom.ker_isPrime _⟩
  have hgp : g ∉ δp.asIdeal := fun hmem => hδ₀ g hg0 (RingHom.mem_ker.mp hmem)
  obtain ⟨Q, hQ⟩ := hgen δp hgp
  exact l45c2_point_of_prime S hV δ₀ Q hQ

/-! ### L4-5c3 helpers (haiku-probe42). Substitution `δ ↦ X`, `λ ↦ 0`, `T ↦ X` and its
monomial formula, used to extract the `δ`-polynomial `c` of `l45c_coeff_extract`. -/

/-- Substitution `δ ↦ X` (variables of `MvPolynomial (Fin (h+1)) M`), `λ ↦ 0`, `T ↦ X`. -/
noncomputable def l45cSigma (S : FrobSystem 𝔽) (ν : ℕ) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) M →+* Polynomial (MvPolynomial (Fin (S.h + 1)) M) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : MvPolynomial (Fin (S.h + 1)) M →+*
        Polynomial (MvPolynomial (Fin (S.h + 1)) M)).comp
      (MvPolynomial.C : M →+* MvPolynomial (Fin (S.h + 1)) M))
    (Fin.append (Fin.append (fun i => Polynomial.C (MvPolynomial.X i))
      (fun _ : Fin ν => (0 : Polynomial (MvPolynomial (Fin (S.h + 1)) M))))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial (MvPolynomial (Fin (S.h + 1)) M))))

/-- Restriction of an exponent to the `δ`-block. -/
noncomputable def l45cRes (S : FrobSystem 𝔽) {ν : ℕ} (μ : Fin (S.h + 1 + ν + 1) →₀ ℕ) :
    Fin (S.h + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => μ (Fin.castAdd 1 (Fin.castAdd ν i)))

private lemma l45c_pow_zero_block {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    (f : Fin n → ℕ) :
    (∏ j : Fin n, (0 : R) ^ f j) = if ∀ j, f j = 0 then 1 else 0 := by
  split_ifs with hf
  · simp [hf]
  · push_neg at hf
    obtain ⟨j, hj⟩ := hf
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

/-- Monomial formula for `l45cSigma`. -/
private lemma l45c_sigma_monomial (S : FrobSystem 𝔽) {ν : ℕ}
    (μ : Fin (S.h + 1 + ν + 1) →₀ ℕ) (a : M) :
    l45cSigma (M := M) S ν (MvPolynomial.monomial μ a) =
      if ∀ j : Fin ν, μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0 then
        Polynomial.C (MvPolynomial.monomial (l45cRes S μ) a) *
          Polynomial.X ^ μ (Fin.natAdd (S.h + 1 + ν) 0)
      else 0 := by
  have hδ : (∏ i : Fin (S.h + 1),
      (Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin (S.h + 1)) M)) ^
        μ (Fin.castAdd 1 (Fin.castAdd ν i))) =
      Polynomial.C (MvPolynomial.monomial (l45cRes S μ) (1 : M)) := by
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, l45cRes, map_prod, map_pow]
  unfold l45cSigma
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_add (a := S.h + 1 + ν) (b := 1),
    Fin.prod_univ_add (a := S.h + 1) (b := ν), Fin.prod_univ_one]
  simp only [Fin.append_left, Fin.append_right]
  rw [hδ, l45c_pow_zero_block]
  split_ifs with hlam
  · simp [RingHom.comp_apply, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial]
  · simp

/-- Coefficient of `T^D` in `l45cSigma Ψ`: a sum of monomials of `Ψ` with zero `λ`-exponents and
`T`-exponent `D`, restricted to the `δ`-block. -/
private lemma l45c_sigma_coeff (S : FrobSystem 𝔽) {ν : ℕ}
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (D : ℕ) :
    (l45cSigma (M := M) S ν Ψ).coeff D = ∑ μ ∈ Ψ.support,
      if (∀ j : Fin ν, μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0) ∧
          μ (Fin.natAdd (S.h + 1 + ν) 0) = D
      then MvPolynomial.monomial (l45cRes S μ) (Ψ.coeff μ) else 0 := by
  conv_lhs => rw [MvPolynomial.as_sum Ψ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [l45c_sigma_monomial]
  by_cases hlam : ∀ j : Fin ν, μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0
  · simp [hlam, Polynomial.coeff_C_mul_X_pow, eq_comm]
  · simp [hlam]

private lemma l45c_inFin_zero (k : ℕ) : InFin (𝔽 := 𝔽) k (0 : M) := by
  unfold InFin
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

/-- Two exponents with the same `δ`-block, zero `λ`-block and the same `T`-exponent agree. -/
private lemma l45c_res_inj (S : FrobSystem 𝔽) {ν D : ℕ}
    {μ₁ μ₂ : Fin (S.h + 1 + ν + 1) →₀ ℕ}
    (h₁ : (∀ j : Fin ν, μ₁ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0) ∧
      μ₁ (Fin.natAdd (S.h + 1 + ν) 0) = D)
    (h₂ : (∀ j : Fin ν, μ₂ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0) ∧
      μ₂ (Fin.natAdd (S.h + 1 + ν) 0) = D)
    (hr : l45cRes S μ₁ = l45cRes S μ₂) : μ₁ = μ₂ := by
  ext i
  refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun i'' => ?_) (fun j' => ?_) i'
    · have := DFunLike.congr_fun hr i''
      simpa [l45cRes] using this
    · rw [h₁.1 j', h₂.1 j']
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [h₁.2, h₂.2]

/-- L4-5 helper (coefficient extraction). If the `T`-leading coefficient of `Ψ(δ, λ, T)` at
`λ = 0`-free part specializes to the constant `b`, then `b = eval δ₀ c` for some `c` over
`𝔽_{Q^k}`: take `c` as the sum of the monomials of `Ψ` of `T`-top degree and `λ`-degree `0`,
with `δ`-exponents kept. -/
theorem l45c_coeff_extract (S : FrobSystem 𝔽) {ν : ℕ} (δ₀ : Fin (S.h + 1) → M) (k : ℕ)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨfin : ∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ))
    (b : M) (hb : (l45Spec S δ₀ ν Ψ).leadingCoeff = MvPolynomial.C b) :
    ∃ c : MvPolynomial (Fin (S.h + 1)) M, (∀ μ, InFin (𝔽 := 𝔽) k (c.coeff μ)) ∧
      eval δ₀ c = b := by
  -- Both `δ ↦ δ₀, λ ↦ 0` and `δ ↦ X, λ ↦ 0` agree on the `T`-coefficient at `δ₀`.
  have hΦ : (Polynomial.mapRingHom (MvPolynomial.eval δ₀)).comp (l45cSigma (M := M) S ν) =
      (Polynomial.mapRingHom (MvPolynomial.eval (0 : Fin ν → M))).comp (l45Spec S δ₀ ν) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [l45cSigma, l45Spec]
    · intro i
      refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i'' => ?_) (fun j' => ?_) i'
        · simp [l45cSigma, l45Spec]
        · simp [l45cSigma, l45Spec]
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [l45cSigma, l45Spec]
  have hΨ := DFunLike.congr_fun hΦ Ψ
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at hΨ
  have hcoeff := congrArg (fun p : Polynomial M => p.coeff (l45Spec S δ₀ ν Ψ).natDegree) hΨ
  simp only [Polynomial.coeff_map] at hcoeff
  have hlc : (l45Spec S δ₀ ν Ψ).coeff (l45Spec S δ₀ ν Ψ).natDegree = MvPolynomial.C b := hb
  rw [hlc, MvPolynomial.eval_C] at hcoeff
  refine ⟨(l45cSigma (M := M) S ν Ψ).coeff (l45Spec S δ₀ ν Ψ).natDegree, ?_, hcoeff⟩
  intro μ'
  rw [l45c_sigma_coeff, MvPolynomial.coeff_sum]
  by_cases hex : ∃ μ ∈ Ψ.support, ((∀ j : Fin ν, μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) = 0) ∧
      μ (Fin.natAdd (S.h + 1 + ν) 0) = (l45Spec S δ₀ ν Ψ).natDegree) ∧ l45cRes S μ = μ'
  · obtain ⟨μ0, hμ0, hP0, hr0⟩ := hex
    rw [Finset.sum_eq_single μ0]
    · rw [if_pos hP0, MvPolynomial.coeff_monomial, if_pos hr0]
      exact hΨfin μ0
    · intro μ _ hne
      split_ifs with hP
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hr
        exact hne (l45c_res_inj S hP hP0 (hr.trans hr0.symm))
      · simp
    · intro h0
      exact absurd hμ0 h0
  · push_neg at hex
    rw [Finset.sum_eq_zero]
    · exact l45c_inFin_zero k
    · intro μ hμ
      split_ifs with hP
      · rw [MvPolynomial.coeff_monomial, if_neg]
        exact fun hr => hex μ hμ hP hr
      · simp

/-- L4-5b (`lem:near`, leading coefficient). For the image equation `Ψ`, the `T`-leading
coefficient at `δ = δ₀` is `c(δ₀)` for a nonzero `c` over `𝔽_{Q^k}` depending on `δ` only, and the
`T`-degree is positive for every `λ`. Route: `Ψ` divides the integral relation of
`Λ_* ∘ s` over `𝔽'[δ, λ]` (from `hint`, sums of integral elements), whose specialization at `δ₀`
has a `λ`-free nonzero leading coefficient, so the `T`-leading coefficient of `Ψ(δ₀, λ, ·)` is a
nonzero constant; take `c` := the leading coefficient of `Ψ` at `λ = 0`; positive degree since a
nonzero polynomial in `(δ, λ)` alone cannot vanish on the image (the projection to `(δ, λ)` is
finite of full dimension, `hdim`, `hdom`). -/
theorem l45_leadingCoeff (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨfin : ∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ))
    (hΨ : l45ImageEq S V Λ Λs Ψ) :
    ∃ c : MvPolynomial (Fin (S.h + 1)) M, c ≠ 0 ∧ (∀ μ, InFin (𝔽 := 𝔽) k (c.coeff μ)) ∧
      ∀ lam : Fin ν → M,
        let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
        0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c := by
  obtain ⟨R, hRV, a, ha, hRlc⟩ := l45c_integral_relation S V δ₀ Λ Λs hint
  obtain ⟨Q, hQ⟩ := hΨ.2.2 R hRV
  have hmul : l45Spec S δ₀ ν R = l45Spec S δ₀ ν Ψ * l45Spec S δ₀ ν Q := by
    rw [hQ, map_mul]
  have hlcR : (l45Spec S δ₀ ν R).leadingCoeff = MvPolynomial.C a := hRlc
  have hdvd : (l45Spec S δ₀ ν Ψ).leadingCoeff ∣ MvPolynomial.C a :=
    ⟨(l45Spec S δ₀ ν Q).leadingCoeff, by
      rw [← hlcR, hmul, Polynomial.leadingCoeff_mul]⟩
  have hu : IsUnit (MvPolynomial.C a : MvPolynomial (Fin ν) M) :=
    (Units.mk0 a ha).isUnit.map MvPolynomial.C
  obtain ⟨b, hbu, hbC⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_dvd_unit hdvd hu)
  have hb0 : b ≠ 0 := hbu.ne_zero
  have hne : ∀ lam : Fin ν → M, MvPolynomial.eval lam ((l45Spec S δ₀ ν Ψ).leadingCoeff) ≠ 0 := by
    intro lam
    rw [hbC, MvPolynomial.eval_C]
    exact hb0
  have hlc_lam : ∀ lam : Fin ν → M,
      (Polynomial.map (MvPolynomial.eval lam) (l45Spec S δ₀ ν Ψ)).leadingCoeff = b := by
    intro lam
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hne lam), hbC, MvPolynomial.eval_C]
  have hdpos : 0 < (l45Spec S δ₀ ν Ψ).natDegree := by
    by_contra hcon
    have h0 : (l45Spec S δ₀ ν Ψ).natDegree = 0 := by omega
    obtain ⟨x, hx⟩ := l45c_fibre_nonempty S hV hdom δ₀ hδ₀
    have hvan : eval (l45Img S Λ Λs x) Ψ = 0 := hΨ.2.1 x hx.1
    have hpoint : (Fin.append (Fin.append δ₀
        (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ : Fin 1 => ∑ l, Λs l * S.nonMark x l))
        = l45Img S Λ Λs x := by
      unfold l45Img
      have hδ : (fun i => x (S.mark i)) = δ₀ := funext hx.2
      rw [hδ]
    have hnd : (Polynomial.map (MvPolynomial.eval (fun j => ∑ l, Λ j l * S.nonMark x l))
        (l45Spec S δ₀ ν Ψ)).natDegree = 0 := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hne (fun j => ∑ l, Λ j l * S.nonMark x l))]
      exact h0
    have hpC : Polynomial.map (MvPolynomial.eval (fun j => ∑ l, Λ j l * S.nonMark x l))
        (l45Spec S δ₀ ν Ψ) = Polynomial.C b := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnd]
      congr 1
      have := hlc_lam (fun j => ∑ l, Λ j l * S.nonMark x l)
      unfold Polynomial.leadingCoeff at this
      rw [hnd] at this
      exact this
    have hval : Polynomial.eval (∑ l, Λs l * S.nonMark x l)
        (Polynomial.map (MvPolynomial.eval (fun j => ∑ l, Λ j l * S.nonMark x l))
          (l45Spec S δ₀ ν Ψ)) = 0 := by
      rw [l45c_spec_eval, l45c_eval_T, hpoint, hvan]
    rw [hpC, Polynomial.eval_C] at hval
    exact hb0 hval
  obtain ⟨c, hcfin, hceval⟩ := l45c_coeff_extract S δ₀ k Ψ hΨfin b hbC
  refine ⟨c, ?_, hcfin, ?_⟩
  · intro hc
    rw [hc, map_zero] at hceval
    exact hb0 hceval.symm
  · intro lam
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [← l45c_spec_eval S δ₀ ν lam Ψ,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hne lam)]
      exact hdpos
    · rw [← l45c_spec_eval S δ₀ ν lam Ψ, hlc_lam lam, hceval]

/-! ### L4-5d helpers (haiku-probe56). Lying over the image hypersurface over `δ₀`. The image
map in polynomial form `l45d_poly`, its quotient `l45d_yy` in the coordinate ring of `V` over `M`,
the abstract lying-over core `l45d_lying_over` and the integrality input `l45d_integral`. -/

/-- L4-5d helper: the image coordinates as polynomials in the generic point `X` of `M^m`. -/
noncomputable def l45d_poly (S : FrobSystem 𝔽) {ν : ℕ}
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M) :
    Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M :=
  Fin.append (Fin.append (fun i => MvPolynomial.X (S.mark i))
    (fun j => ∑ l, MvPolynomial.C (Λ j l) * MvPolynomial.X (S.nonMarkIdx l)))
    (fun _ => ∑ l, MvPolynomial.C (Λs l) * MvPolynomial.X (S.nonMarkIdx l))

/-- L4-5d helper: the same coordinates in the coordinate ring `M[x] / I_M(V)` of `V`. -/
noncomputable def l45d_yy (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M) :
    Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M ⧸ MvPolynomial.vanishingIdeal M V :=
  fun k => Ideal.Quotient.mk _ (l45d_poly S Λ Λs k)

/-- L4-5d helper: evaluating `l45d_poly` at a point `x` gives `l45Img`. -/
theorem l45d_eval_poly (S : FrobSystem 𝔽) {ν : ℕ} (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M) (k : Fin (S.h + 1 + ν + 1)) :
    MvPolynomial.eval x (l45d_poly S Λ Λs k) = l45Img S Λ Λs x k := by
  unfold l45d_poly l45Img
  induction k using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp [FrobSystem.nonMark]
    | right j => simp [FrobSystem.nonMark]
  | right j => simp [FrobSystem.nonMark]

/-- L4-5d helper: evaluation of a substituted polynomial. -/
theorem l45d_eval_aeval {σ τ : Type*} (q : σ → MvPolynomial τ M) (R : MvPolynomial σ M)
    (x : τ → M) :
    MvPolynomial.eval x (MvPolynomial.aeval q R) =
      MvPolynomial.eval (fun k => MvPolynomial.eval x (q k)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

/-- L4-5d helper: evaluating the base change of a `𝔽`-polynomial. -/
theorem l45d_aeval_map {m : ℕ} (p : MvPolynomial (Fin m) 𝔽) (x : Fin m → M) :
    MvPolynomial.aeval x (MvPolynomial.map (algebraMap 𝔽 M) p) = MvPolynomial.aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp]

/-- L4-5d helper: substitution commutes with the quotient map to `M[x] / I_M(V)`. -/
theorem l45d_aeval_mk (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M)
    (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    MvPolynomial.aeval (l45d_yy S V Λ Λs) R =
      Ideal.Quotient.mk _ (MvPolynomial.aeval (l45d_poly S Λ Λs) R) := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, l45d_yy]

/-- Integrality of the localised `B_g` over `R_g`. -/
theorem l45d1_bg_integral {M R B Rg Bg : Type*} [CommRing M] [CommRing R] [CommRing B]
    [CommRing Rg] [CommRing Bg] [Algebra M R] [Algebra M B] [Algebra R B]
    [IsScalarTower M R B] [Algebra R Rg] [Algebra B Bg] [Algebra Rg Bg] [Algebra R Bg]
    [IsScalarTower R Rg Bg] [IsScalarTower R B Bg]
    {m' : ℕ} (z : Fin m' → B) (hz : Algebra.adjoin M (Set.range z) = ⊤) (gR : R)
    [IsLocalization.Away gR Rg] [IsLocalization.Away (algebraMap R B gR) Bg]
    (hint : ∀ j, ∃ k : ℕ, IsIntegral R (algebraMap R B gR ^ k * z j)) :
    Algebra.IsIntegral Rg Bg := by
  classical
  set g' : B := algebraMap R B gR with hg'
  set u : Rg := IsLocalization.Away.invSelf gR with hu
  have hmu : algebraMap R Rg gR * u = 1 := IsLocalization.Away.mul_invSelf gR
  -- `u` is inverse to `g'` in `Bg`
  have hmuB : algebraMap Rg Bg u * algebraMap B Bg g' = 1 := by
    have h1 : algebraMap B Bg g' = algebraMap Rg Bg (algebraMap R Rg gR) := by
      rw [hg', ← IsScalarTower.algebraMap_apply R B Bg, ← IsScalarTower.algebraMap_apply R Rg Bg]
    rw [h1, ← map_mul, mul_comm, hmu, map_one]
  -- every element of `B` is integral over `Rg` in `Bg`
  have hB : ∀ b ∈ Algebra.adjoin M (Set.range z), IsIntegral Rg (algebraMap B Bg b) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨k, hk⟩ := hint j
      have hk' : IsIntegral Rg (algebraMap B Bg (algebraMap R B gR ^ k * z j)) :=
        IsIntegral.tower_top (hk.map (IsScalarTower.toAlgHom R B Bg))
      have hEq : algebraMap B Bg (z j) =
          algebraMap Rg Bg u ^ k * algebraMap B Bg (algebraMap R B gR ^ k * z j) := by
        rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, hmuB, one_pow, one_mul]
      rw [hEq]
      exact (isIntegral_algebraMap.pow k).mul hk'
    | algebraMap c =>
      have h1 : algebraMap M B c = algebraMap R B (algebraMap M R c) :=
        IsScalarTower.algebraMap_apply M R B c
      have h2 : algebraMap B Bg (algebraMap M B c) = algebraMap Rg Bg (algebraMap R Rg (algebraMap M R c)) := by
        rw [h1, ← IsScalarTower.algebraMap_apply R B Bg, ← IsScalarTower.algebraMap_apply R Rg Bg]
      rw [h2]
      exact isIntegral_algebraMap
    | add x y _ _ hx hy =>
      rw [map_add]
      exact hx.add hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact hx.mul hy
  have hall : ∀ b : B, IsIntegral Rg (algebraMap B Bg b) := by
    intro b
    apply hB
    rw [hz]
    exact Algebra.mem_top
  refine ⟨fun x => ?_⟩
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj g' x
  have hx : x = algebraMap B Bg a * algebraMap Rg Bg u ^ n := by
    have hpow : (algebraMap Rg Bg u * algebraMap B Bg g') ^ n = 1 := by rw [hmuB, one_pow]
    calc x = x * (algebraMap Rg Bg u * algebraMap B Bg g') ^ n := by rw [hpow, mul_one]
      _ = x * algebraMap B Bg g' ^ n * algebraMap Rg Bg u ^ n := by rw [mul_pow]; ring
      _ = algebraMap B Bg a * algebraMap Rg Bg u ^ n := by rw [h]
  rw [hx]
  exact (hall a).mul (isIntegral_algebraMap.pow n)

/-- Lying over and Zariski: a point `φg` of `Rg` with integral `Bg` extends to `Bg → M`. -/
theorem l45d1_lying_zar {M Rg Bg : Type*} [Field M] [IsAlgClosed M] [CommRing Rg] [CommRing Bg]
    [Algebra M Rg] [Algebra M Bg] [Algebra Rg Bg] [IsScalarTower M Rg Bg]
    [Algebra.IsIntegral Rg Bg] [Algebra.FiniteType M Bg] (φg : Rg →ₐ[M] M)
    (ht : RingHom.ker (algebraMap Rg Bg) ≤ RingHom.ker φg) :
    ∃ χ : Bg →ₐ[M] M, ∀ x : Rg, χ (algebraMap Rg Bg x) = φg x := by
  classical
  have hsurj : Function.Surjective φg := fun c => ⟨algebraMap M Rg c, by simp⟩
  haveI hPmax : (RingHom.ker φg).IsMaximal := RingHom.ker_isMaximal_of_surjective φg hsurj
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker φg) ht
  haveI := hQmax
  haveI : Field (Bg ⧸ Q) := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType M (Bg ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ M Q) Ideal.Quotient.mk_surjective
  obtain ⟨ψ⟩ := l45c2b_zariski (K := M) (B := Bg ⧸ Q) (M := M)
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ M Q), ?_⟩
  intro x
  have hmem : x - algebraMap M Rg (φg x) ∈ RingHom.ker φg := by
    simp
  have hQx : algebraMap Rg Bg (x - algebraMap M Rg (φg x)) ∈ Q := by
    rw [← hQ] at hmem
    exact hmem
  have hdiff : algebraMap Rg Bg x - algebraMap M Bg (φg x) ∈ Q := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply M Rg Bg] at hQx
    exact hQx
  have e : Ideal.Quotient.mk Q (algebraMap Rg Bg x) = Ideal.Quotient.mk Q (algebraMap M Bg (φg x)) :=
    Ideal.Quotient.eq.mpr hdiff
  have e2 : Ideal.Quotient.mk Q (algebraMap M Bg (φg x)) = algebraMap M (Bg ⧸ Q) (φg x) :=
    (Ideal.Quotient.mkₐ M Q).commutes (φg x)
  have e3 : (Ideal.Quotient.mkₐ M Q) (algebraMap Rg Bg x) = algebraMap M (Bg ⧸ Q) (φg x) :=
    e.trans e2
  rw [AlgHom.comp_apply, e3]
  exact ψ.commutes (φg x)


/-- Finite fibre point: the point `φ` on `M[y]`. -/
theorem l45d1_phi {M B : Type*} [CommRing M] [CommRing B] [Algebra M B] {n : ℕ}
    (y : Fin n → B) (p : Fin n → M)
    (hker : ∀ R : MvPolynomial (Fin n) M, MvPolynomial.aeval (R := M) y R = 0 →
      MvPolynomial.eval p R = 0) :
    ∃ φ : (MvPolynomial.aeval (R := M) y).range →ₐ[M] M,
      ∀ P : MvPolynomial (Fin n) M,
        φ ⟨MvPolynomial.aeval y P, AlgHom.mem_range_self _ P⟩ = MvPolynomial.eval p P := by
  classical
  let f := (MvPolynomial.aeval (R := M) y).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have hI : ∀ a ∈ RingHom.ker f,
      MvPolynomial.aeval p a = 0 := by
    intro a ha
    have h0 : MvPolynomial.aeval y a = 0 := by
      have := congrArg Subtype.val (show f a = 0 from ha)
      simpa [f] using this
    have := hker a h0
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  let φ0 : (MvPolynomial (Fin n) M ⧸ RingHom.ker f) →ₐ[M] M :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval p) hI
  refine ⟨φ0.comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, ?_⟩
  intro P
  have hmk : (Ideal.quotientKerAlgEquivOfSurjective hf).symm
      ⟨MvPolynomial.aeval y P, AlgHom.mem_range_self _ P⟩ = Ideal.Quotient.mk _ P := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [f]
  simp [hmk, φ0]

/-- Core lying-over statement on the localisations at `g`. -/
theorem l45d1_core {M B R : Type*} [Field M] [IsAlgClosed M] [CommRing B] [CommRing R]
    [Algebra M B] [Algebra M R] [Algebra R B] [IsScalarTower M R B] {m' : ℕ}
    (z : Fin m' → B) (hz : Algebra.adjoin M (Set.range z) = ⊤)
    (gR : R) (φ : R →ₐ[M] M) (hφg : φ gR ≠ 0)
    (hker : ∀ r : R, algebraMap R B r = 0 → φ r = 0)
    (hint : ∀ j, ∃ k : ℕ, IsIntegral R (algebraMap R B gR ^ k * z j)) :
    ∃ χ : B →ₐ[M] M, ∀ r : R, χ (algebraMap R B r) = φ r := by
  classical
  let Rg := Localization.Away gR
  let Bg := Localization.Away (algebraMap R B gR)
  have hunit : IsUnit ((algebraMap B Bg).comp (algebraMap R B) gR) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (algebraMap R B gR)
  let ιg : Rg →+* Bg := IsLocalization.Away.lift gR hunit
  letI : Algebra Rg Bg := ιg.toAlgebra
  have hιg : ∀ r : R, algebraMap Rg Bg (algebraMap R Rg r) = algebraMap B Bg (algebraMap R B r) := by
    intro r
    exact IsLocalization.Away.lift_eq gR hunit r
  haveI : IsScalarTower R Rg Bg := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [hιg, IsScalarTower.algebraMap_apply R B Bg])
  have hMR : ∀ c : M, algebraMap M Bg c = algebraMap R Bg (algebraMap M R c) := fun c => by
    rw [IsScalarTower.algebraMap_apply M B Bg, IsScalarTower.algebraMap_apply M R B,
      IsScalarTower.algebraMap_apply R B Bg]
  haveI : IsScalarTower M Rg Bg := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hMR c, IsScalarTower.algebraMap_apply R Rg Bg, IsScalarTower.algebraMap_apply M R Rg])
  haveI : Algebra.FiniteType M Bg := by
    have h1 : Algebra.FiniteType M B := ⟨⟨Finset.univ.image z, by simpa [Set.image_univ] using hz⟩⟩
    have h2 : Algebra.FiniteType B Bg :=
      IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap R B gR)) Bg
    exact Algebra.FiniteType.trans h1 h2
  haveI : Algebra.IsIntegral Rg Bg := l45d1_bg_integral (Rg := Rg) (Bg := Bg) z hz gR hint
  let φg : Rg →ₐ[M] M := IsLocalization.Away.liftAlgHom gR (f := φ) (isUnit_iff_ne_zero.mpr hφg)
  have hφg_apply : ∀ r : R, φg (algebraMap R Rg r) = φ r := fun r => by
    simp [φg, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  have ht : RingHom.ker (algebraMap Rg Bg) ≤ RingHom.ker (φg : Rg →+* M) := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj gR x
    have hr' := congrArg (algebraMap Rg Bg) hr
    rw [map_mul, map_pow, hx, zero_mul, hιg] at hr'
    obtain ⟨⟨m, ⟨N, rfl⟩⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R B gR)) Bg _).mp hr'.symm
    have hNr : algebraMap R B (gR ^ N * r) = 0 := by
      rw [map_mul, map_pow]
      exact hN
    have hφr : φ r = 0 := by
      have h := hker _ hNr
      rw [map_mul, map_pow, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd (pow_eq_zero_iff'.mp h).1 hφg
      · exact h
    have hxn := congrArg φg hr
    rw [map_mul, map_pow, hφg_apply gR, hφg_apply r, hφr] at hxn
    rcases mul_eq_zero.mp hxn with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff'.mp h).1 hφg
  obtain ⟨χ, hχ⟩ := l45d1_lying_zar φg ht
  refine ⟨χ.comp (IsScalarTower.toAlgHom M B Bg), fun r => ?_⟩
  show χ (algebraMap B Bg (algebraMap R B r)) = φ r
  rw [← hιg r, hχ, hφg_apply]

/-- L4-5d helper (lying over for `M`-points, abstract core). Let `B` be an `M`-algebra generated by
`z`, and let `y` be elements of `B` whose relations are the polynomial relations vanishing at `p`
(`hker`). If `G(y)` is invertible at `p` and each generator `z_j` becomes integral over
`M[y]` after multiplying by a power of `G(y)` (`hint`), then there is an `M`-algebra map
`χ : B → M` with `χ(y_i) = p_i`. Route: `B[1/G(y)]` is integral over `M[y][1/G]`
(`hint`, `hgen`); `ker(M[y] → B) ⊆ (y - p)` by `hker`, so the maximal ideal `(y - p)` lies under
a prime `Q` of `B[1/G]` (`Ideal.exists_ideal_over_maximal_of_isIntegral`, maximal since
`M[y]/(y-p) = M`); `B[1/G]/Q` is a nonzero finitely generated `M`-algebra, so Zariski's lemma
(`l45c2b_zariski`, `M` algebraically closed) gives an `M`-map to `M`; compose with `B → B[1/G]`.
Proof: `l45d1_phi`, `l45d1_core`. -/
theorem l45d_lying_over {B : Type*} [CommRing B] [Algebra M B] {n m' : ℕ}
    (y : Fin n → B) (z : Fin m' → B) (hz : Algebra.adjoin M (Set.range z) = ⊤)
    (p : Fin n → M)
    (hker : ∀ R : MvPolynomial (Fin n) M, MvPolynomial.aeval (R := M) y R = 0 →
      MvPolynomial.eval p R = 0)
    (G : MvPolynomial (Fin n) M) (hG : MvPolynomial.eval p G ≠ 0)
    (hint : ∀ j, ∃ k : ℕ, IsIntegral ↥(MvPolynomial.aeval (R := M) y).range
      ((MvPolynomial.aeval (R := M) y G) ^ k * z j)) :
    ∃ χ : B →ₐ[M] M, ∀ i, χ (y i) = p i := by
  obtain ⟨φ, hφ⟩ := l45d1_phi y p hker
  let gR : (MvPolynomial.aeval (R := M) y).range :=
    ⟨MvPolynomial.aeval y G, AlgHom.mem_range_self _ G⟩
  have hφg : φ gR ≠ 0 := by
    show φ ⟨MvPolynomial.aeval y G, AlgHom.mem_range_self _ G⟩ ≠ 0
    rw [hφ]
    exact hG
  have hkerR : ∀ r : (MvPolynomial.aeval (R := M) y).range, algebraMap _ B r = 0 → φ r = 0 := by
    rintro ⟨r, hr⟩ h0
    obtain ⟨P, rfl⟩ := (MvPolynomial.aeval y).mem_range.mp hr
    show φ ⟨MvPolynomial.aeval y P, AlgHom.mem_range_self _ P⟩ = 0
    rw [hφ]
    exact hker P h0
  obtain ⟨χ, hχ⟩ := l45d1_core z hz gR φ hφg hkerR hint
  refine ⟨χ, fun i => ?_⟩
  have hi := hχ ⟨MvPolynomial.aeval y (MvPolynomial.X i), AlgHom.mem_range_self _ _⟩
  rw [hφ, MvPolynomial.eval_X] at hi
  simpa using hi

/-- L4-5d helper: an `M`-polynomial expression in elements of a subalgebra lies in it. -/
theorem l45d_aeval_mem_sub {σ A : Type*} [CommRing A] [Algebra M A] (R' : Subalgebra M A)
    (f : σ → A) (hf : ∀ i, f i ∈ R') (P : MvPolynomial σ M) :
    MvPolynomial.aeval f P ∈ R' := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact R'.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact R'.add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact R'.mul_mem hp (hf i)

/-- L4-5d helper: a substituted polynomial whose monomials have last exponent `< d` lies in the
`R'`-span of `1, s, …, s^(d-1)`, where `s` is the last image coordinate. -/
theorem l45d_aeval_span {n : ℕ} {A : Type*} [CommRing A] [Algebra M A] (R' : Subalgebra M A)
    (a : Fin (n + 1) → A) (ha : ∀ k : Fin n, a (Fin.castSucc k) ∈ R') (d : ℕ)
    (P : MvPolynomial (Fin (n + 1)) M) (hP : ∀ μ ∈ P.support, μ (Fin.last n) < d) :
    MvPolynomial.aeval a P ∈
      Submodule.span R' (Set.range fun j : Fin d => a (Fin.last n) ^ (j : ℕ)) := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  have hv' : v (Fin.last n) < d := hP v hv
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_castSucc]
  have hr : algebraMap M A (P.coeff v) * ∏ i : Fin n, a (Fin.castSucc i) ^ v (Fin.castSucc i) ∈ R' :=
    R'.mul_mem (R'.algebraMap_mem _) (R'.prod_mem fun i _ => R'.pow_mem (ha i) _)
  have hmem := Submodule.smul_mem
    (Submodule.span R' (Set.range fun j : Fin d => a (Fin.last n) ^ (j : ℕ))) ⟨_, hr⟩
    (Submodule.subset_span ⟨⟨v (Fin.last n), hv'⟩, rfl⟩)
  convert hmem using 1
  simp [Subalgebra.smul_def, smul_eq_mul]
  ring

/-- L4-5d helper: a relation `b s^d ∈ span(1, …, s^(d-1))` with `b ∈ R'` makes `b s` integral
over `R'` (monic relation for `z = b s`). -/
theorem l45d_int_of_rel {A : Type*} [CommRing A] [Algebra M A] (R' : Subalgebra M A)
    (s b : A) (hb : b ∈ R') (d : ℕ) (hd : 0 < d)
    (hN : b * s ^ d ∈ Submodule.span R' (Set.range fun j : Fin d => s ^ (j : ℕ))) :
    IsIntegral R' (b * s) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R').mp hN
  have hdeg : Polynomial.degree
      (∑ j : Fin d, Polynomial.C (c j * (⟨b, hb⟩ : R') ^ (d - 1 - j)) * Polynomial.X ^ (j : ℕ)) < d :=
    Polynomial.degree_sum_fin_lt _
  have h1 : (b * s) ^ d = b ^ (d - 1) * (b * s ^ d) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have key : (b * s) ^ d = ∑ j : Fin d, (c j : A) * b ^ (d - 1 - j) * (b * s) ^ (j : ℕ) := by
    rw [h1, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < d := j.isLt
    have hpow : b ^ (d - 1) = b ^ (d - 1 - j) * b ^ (j : ℕ) := by
      rw [← pow_add]
      congr 1
      omega
    have hcast : ∀ x : ↥R', algebraMap ↥R' A x = (x : A) := fun x => rfl
    rw [hpow, Algebra.smul_def, mul_pow, hcast]
    ring
  refine ⟨Polynomial.X ^ d -
    ∑ j : Fin d, Polynomial.C (c j * (⟨b, hb⟩ : R') ^ (d - 1 - j)) * Polynomial.X ^ (j : ℕ),
    Polynomial.monic_X_pow_sub hdeg, ?_⟩
  have hsum : Polynomial.eval₂ (algebraMap ↥R' A) (b * s)
      (∑ j : Fin d, Polynomial.C (c j * (⟨b, hb⟩ : R') ^ (d - 1 - j)) * Polynomial.X ^ (j : ℕ)) =
      ∑ j : Fin d, (c j : A) * b ^ (d - 1 - j) * (b * s) ^ (j : ℕ) := by
    have := map_sum (Polynomial.eval₂RingHom (algebraMap ↥R' A) (b * s))
      (fun j : Fin d => Polynomial.C (c j * (⟨b, hb⟩ : R') ^ (d - 1 - j)) * Polynomial.X ^ (j : ℕ))
      Finset.univ
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [Polynomial.eval₂_sub, hsum, Polynomial.eval₂_X_pow, key, sub_self]

/-- L4-5d helper: an element of a subalgebra is integral over it. -/
theorem l45d_isIntegral_of_mem {A : Type*} [CommRing A] [Algebra M A] (R' : Subalgebra M A)
    {w : A} (hw : w ∈ R') : IsIntegral R' w :=
  isIntegral_algebraMap (R := R') (x := (⟨w, hw⟩ : R'))

/-- L4-5d helper (integrality of one non-marking coordinate). For `l`, the relation
`Ψl(δ, λ, s_l) = 0` on `V` with the strong leading form `cl` (`l45StrongLead`) gives that
`cl(δ) · s_l` is integral over the image subring `R'`; hence `(∏ cl) · s_l` type products are. -/
theorem l45d_nonmark_int (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) (l : Fin (S.m - (S.h + 1)))
    (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (cl : MvPolynomial (Fin (S.h + 1)) M)
    (hΨ : ∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0)
    (hstr : l45StrongLead δ₀ Ψl cl) :
    IsIntegral ↥(MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range
      (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) *
        Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X (S.nonMarkIdx l))) := by
  classical
  obtain ⟨d, R, hd, hΨeq, hRdeg, _⟩ := hstr
  let q : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M := fun k =>
    if k = Fin.last _ then MvPolynomial.X (S.nonMarkIdx l) else l45d_poly S Λ Λs k
  let a : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M ⧸ MvPolynomial.vanishingIdeal M V :=
    fun k => Ideal.Quotient.mk _ (q k)
  let R' := (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range
  have hq_ne : ∀ k, k ≠ Fin.last _ → q k = l45d_poly S Λ Λs k := fun k hk => if_neg hk
  have ha_yy : ∀ k, k ≠ Fin.last _ → a k = l45d_yy S V Λ Λs k := fun k hk => by
    simp only [a, l45d_yy, hq_ne k hk]
  have ha_R : ∀ k : Fin (S.h + 1 + ν), a (Fin.castSucc k) ∈ R' := fun k => by
    rw [ha_yy _ (Fin.castSucc_lt_last k).ne]
    exact ⟨MvPolynomial.X (Fin.castSucc k), by simp⟩
  have ha_last : a (Fin.last _) = Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l)) := by
    simp [a, q]
  have hι : ∀ i : Fin (S.h + 1), Fin.castAdd 1 (Fin.castAdd ν i) ≠ Fin.last _ := fun i h => by
    have h1 := congrArg Fin.val h
    have h2 := i.isLt
    simp at h1
    omega
  have hcomp : ∀ P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.aeval q P) = MvPolynomial.aeval a P := by
    intro P
    have h := congrArg (fun φ => φ P)
      (MvPolynomial.comp_aeval (f := q) (Ideal.Quotient.mkₐ M (MvPolynomial.vanishingIdeal M V)))
    simpa [a] using h
  have hvan : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.aeval q Ψl) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x (MvPolynomial.aeval q Ψl) = 0
    have hfun : (fun k => MvPolynomial.eval x (q k)) = Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l) := by
      funext k
      induction k using Fin.lastCases with
      | last =>
        have e : Fin.last (S.h + 1 + ν) = Fin.natAdd (S.h + 1 + ν) (0 : Fin 1) := rfl
        conv_rhs => rw [e]
        rw [Fin.append_right]
        simp [q, FrobSystem.nonMark]
      | cast k' =>
        have hk : Fin.castSucc k' ≠ Fin.last _ := (Fin.castSucc_lt_last k').ne
        rw [hq_ne _ hk, l45d_eval_poly]
        unfold l45Img
        rw [show Fin.castSucc k' = Fin.castAdd 1 k' from rfl, Fin.append_left, Fin.append_left]
    rw [l45d_eval_aeval, hfun]
    exact hΨ x hx
  have hrel : MvPolynomial.aeval a Ψl = 0 := by
    rw [← hcomp]
    exact hvan
  have hb_eq : MvPolynomial.aeval a
      (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) =
      MvPolynomial.aeval (l45d_yy S V Λ Λs)
        (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) := by
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    have hfun' : a ∘ (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) =
        l45d_yy S V Λ Λs ∘ (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) :=
      funext fun i => ha_yy _ (hι i)
    rw [hfun']
  have hb : MvPolynomial.aeval a
      (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) ∈ R' := by
    rw [hb_eq]
    exact AlgHom.mem_range_self _ _
  rw [hΨeq, map_add, map_mul, map_pow, MvPolynomial.aeval_X] at hrel
  have hR := l45d_aeval_span R' a ha_R d R hRdeg
  have hN : MvPolynomial.aeval a
      (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) *
        a (Fin.last _) ^ d ∈
      Submodule.span R' (Set.range fun j : Fin d => a (Fin.last _) ^ (j : ℕ)) := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact Submodule.neg_mem _ hR
  have key := l45d_int_of_rel R' (a (Fin.last _)) _ hb d hd hN
  rw [← hb_eq, ← ha_last]
  exact key

/-- L4-5d helper (integrality of the image coordinates, concrete form). Route: each non-marking
coordinate `s_l` satisfies the relation `Ψl(δ, λ, s_l) = 0` of `hint`, with `T`-leading coefficient
`L_l(δ, λ)`; the `T`-leading coefficient `L_D(δ, λ)` of `Ψl` is constant `cl(δ₀)` on the `δ₀`
specialization (its values on the `λ`-line are nonzero constants: `a_D(a_D - c) = 0` on the infinite
field `M` forces `a_D` constant), so `G := ∏_l L_l(δ, λ)` is nonzero at `δ₀` for every `λ, T`,
and `s_l` is integral over `M[δ, λ][1/G]`. The marking coordinates `x_{mark i}` and the
linear forms `Λ(s)`, `Λ_*(s)` are in the image subring. Statement only; the proof is open. -/
theorem l45d_integral (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl) :
    ∃ G : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      (∀ (lam : Fin ν → M) (T : M),
        MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) G ≠ 0) ∧
      ∀ i : Fin S.m, ∃ k : ℕ,
        IsIntegral ↥(MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range
        ((MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs) G) ^ k *
          Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i)) := by
  classical
  choose Ψ cl hΨ hstr using hint
  have hcov : ∀ i : Fin S.m, (∃ j, S.mark j = i) ∨ (∃ l, S.nonMarkIdx l = i) := by
    intro i
    by_cases hi : (i : ℕ) < S.h + 1
    · exact Or.inl ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨i - (S.h + 1), ?_⟩, Fin.ext ?_⟩
      · have := i.isLt
        omega
      · simp [FrobSystem.nonMarkIdx]
        have := i.isLt
        omega
  have hyyR : ∀ k, l45d_yy S V Λ Λs k ∈ (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
    fun k => ⟨MvPolynomial.X k, by simp⟩
  refine ⟨∏ l, MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
    (cl l), ?_, ?_⟩
  · intro lam T
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro l _
    obtain ⟨_, _, _, _, _, hne⟩ := hstr l
    rw [MvPolynomial.eval_rename]
    have hc : (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) ∘
        (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) = δ₀ := by
      funext i
      simp
    rw [hc]
    exact hne
  · intro i
    refine ⟨1, ?_⟩
    rw [pow_one, map_prod]
    have hG : (∏ l, MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)
        (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) (cl l))) ∈
        (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
      Subalgebra.prod_mem _ (fun l _ => AlgHom.mem_range_self _ _)
    rcases hcov i with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · have hm : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X (S.mark j)) ∈
          (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range := by
        have e : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X (S.mark j)) =
            l45d_yy S V Λ Λs (Fin.castAdd 1 (Fin.castAdd ν j)) := by
          simp [l45d_yy, l45d_poly]
        rw [e]
        exact hyyR _
      exact l45d_isIntegral_of_mem _ (Subalgebra.mul_mem _ hG hm)
    · have hint' := l45d_nonmark_int S V δ₀ Λ Λs l (Ψ l) (cl l) (hΨ l) (hstr l)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      have hrest : (∏ l' ∈ Finset.univ.erase l, MvPolynomial.aeval (R := M)
          (l45d_yy S V Λ Λs) (MvPolynomial.rename (fun i : Fin (S.h + 1) =>
            Fin.castAdd 1 (Fin.castAdd ν i)) (cl l'))) ∈
          (MvPolynomial.aeval (R := M) (l45d_yy S V Λ Λs)).range :=
        Subalgebra.prod_mem _ (fun l' _ => AlgHom.mem_range_self _ _)
      have := (l45d_isIntegral_of_mem _ hrest).mul hint'
      convert this using 1
      ring

/-- L4-5c (`lem:near`, roots come from the fibre). Every root `T` of `Ψ(δ₀, λ, ·)` is
`Λ_*(s x)` for some `x` in the marked fibre with `Λ(s x) = λ`. Route: the map
`x ↦ (δ, Λ s x, Λ_* s x)` from `V` to `Z(Ψ)` is finite near `δ = δ₀` (integrality from `hint`,
leading coefficient `c(δ₀) ≠ 0`), hence closed with image `Z(Ψ)` there (lying over:
`Ideal.exists_ideal_over_maximal_of_isIntegral`). -/
theorem l45_lyingOver (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨ : l45ImageEq S V Λ Λs Ψ)
    (c : MvPolynomial (Fin (S.h + 1)) M)
    (hlead : ∀ lam : Fin ν → M,
        let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
        0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c) :
    ∀ lam : Fin ν → M,
      let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
      ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
        (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T := by
  intro lam
  dsimp only
  intro T hT
  obtain ⟨G, hGne, hGint⟩ := l45d_integral S V δ₀ Λ Λs hint
  have hgen : Algebra.adjoin M (Set.range (fun i : Fin S.m =>
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i))) = ⊤ := by
    rw [eq_top_iff]
    rintro b -
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction g using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add g h hg hh => rw [map_add]; exact add_mem hg hh
    | mul_X g i hg => rw [map_mul]; exact mul_mem hg (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hker : ∀ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      MvPolynomial.aeval (l45d_yy S V Λ Λs) R = 0 →
        MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) R = 0 := by
    intro R hR
    have hR' : ∀ x ∈ V, MvPolynomial.eval (l45Img S Λ Λs x) R = 0 := by
      intro x hx
      have hmk : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
          (MvPolynomial.aeval (l45d_poly S Λ Λs) R) = 0 := by
        rw [← l45d_aeval_mk]
        exact hR
      have hv := (MvPolynomial.mem_vanishingIdeal_iff.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hmk)) x hx
      have hv' : MvPolynomial.eval x (MvPolynomial.aeval (l45d_poly S Λ Λs) R) = 0 := hv
      rw [l45d_eval_aeval] at hv'
      have hfun : (fun k => MvPolynomial.eval x (l45d_poly S Λ Λs k)) = l45Img S Λ Λs x :=
        funext (l45d_eval_poly S Λ Λs x)
      rw [hfun] at hv'
      exact hv'
    obtain ⟨Q, hQ⟩ := hΨ.2.2 R hR'
    have hΨp : MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) Ψ = 0 := by
      rw [← l45c_eval_T S δ₀ ν lam T Ψ]
      exact hT
    rw [hQ, map_mul, hΨp, zero_mul]
  obtain ⟨χ, hχ⟩ := l45d_lying_over (l45d_yy S V Λ Λs)
    (fun i : Fin S.m => Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) (MvPolynomial.X i))
    hgen (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T)) hker G (hGne lam T) hGint
  set x : Fin S.m → M := fun i => χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
    (MvPolynomial.X i)) with hxdef
  have hcomp : χ.comp (Ideal.Quotient.mkₐ M (MvPolynomial.vanishingIdeal M V)) =
      MvPolynomial.aeval x := MvPolynomial.algHom_ext (fun i => by simp [hxdef])
  have hkey : ∀ g : MvPolynomial (Fin S.m) M,
      χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V) g) = MvPolynomial.eval x g := by
    intro g
    have := DFunLike.congr_fun hcomp g
    exact this
  have hl : ∀ k, l45Img S Λ Λs x k = Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T) k := by
    intro k
    rw [← l45d_eval_poly S Λ Λs x k, ← hkey]
    exact hχ k
  have hxV : x ∈ V := by
    obtain ⟨I0, hI0⟩ := hV.1
    rw [hI0, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hmapV : MvPolynomial.map (algebraMap 𝔽 M) p ∈ MvPolynomial.vanishingIdeal M V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      rw [hI0, MvPolynomial.mem_zeroLocus_iff] at hy
      rw [l45d_aeval_map]
      exact hy p hp
    have h0 : χ (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal M V)
        (MvPolynomial.map (algebraMap 𝔽 M) p)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmapV, map_zero]
    rw [hkey] at h0
    have h1 : MvPolynomial.aeval x (MvPolynomial.map (algebraMap 𝔽 M) p) = 0 := h0
    rw [l45d_aeval_map] at h1
    exact h1
  refine ⟨x, ⟨hxV, fun i => ?_⟩, ?_, ?_⟩
  · have h1 := hl (Fin.castAdd 1 (Fin.castAdd ν i))
    simpa [l45Img, Fin.append_left] using h1
  · funext j
    have h2 := hl (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j))
    simpa [l45Img, Fin.append_left, Fin.append_right] using h2
  · have h3 := hl (Fin.natAdd (S.h + 1 + ν) 0)
    simpa [l45Img, Fin.append_right] using h3

/-- L4-5. Hypersurface equation. With `Λ` as in L4-2 and any linear form `Λ_*` over `𝔽_{Q^k}`,
there is `Ψ(δ, λ, T)` with coefficients in `𝔽_{Q^k}`, total degree `≤ Δ`, vanishing on the
image of `V` under `(δ, Λ∘s, Λ_*∘s)`, whose leading coefficient in `T` is `c(δ)` for a nonzero
polynomial `c` over `𝔽_{Q^k}` (so `|c(δ₀)| ≥ 1` at a marking, A2b), and such that for `δ = δ₀` every root `T` of `Ψ(δ₀, λ, ·)` is `Λ_*(s x)` for some
`x ∈ V_{δ₀}` with `Λ(s x) = λ`; moreover `Ψ(δ₀, λ, ·)` has positive degree in `T`. Variables:
`Fin (h+1)` (δ), then `Fin ν` (λ), then the last one (`T`). -/
theorem exists_hypersurface_eq (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hfin : ∀ lam : Fin ν → M,
      ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (Λs : Fin (S.m - (S.h + 1)) → M) (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l)) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (c : MvPolynomial (Fin (S.h + 1)) M),
      (∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) ∧ Ψ.totalDegree ≤ Δ ∧
      c ≠ 0 ∧ (∀ μ, InFin (𝔽 := 𝔽) k (c.coeff μ)) ∧
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ = 0) ∧
      ∀ lam : Fin ν → M,
        let p : Polynomial M := MvPolynomial.eval₂ Polynomial.C
          (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
            (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ
        0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c ∧
        ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
          (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T := by
  obtain ⟨Ψ, hΨfin, hΨdeg, hΨ⟩ :=
    l45_hypersurface S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs
  obtain ⟨c, hcne, hcfin, hlead⟩ :=
    l45_leadingCoeff S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs Ψ hΨfin hΨ
  have hroot := l45_lyingOver S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ hfin hint Λs hΛs Ψ hΨ c hlead
  refine ⟨Ψ, c, hΨfin, hΨdeg, hcne, hcfin, hΨ.2.1, ?_⟩
  intro lam
  exact ⟨(hlead lam).1, (hlead lam).2, hroot lam⟩

/-- L4-2c Noether-position predicate (split of `l42c_noether`; restated 2026-12-23). For a fixed
`Λ` and marking `δ₀`, every non-marking coordinate `s_l` satisfies on `V` a relation `Ψl` over
`M[δ, λ]` whose `T`-leading part is `cl(δ) T^d`, with `cl ≠ 0` and `cl(δ₀) ≠ 0`, and whose
remaining terms have `T`-degree `< d`. The coefficients of `cl` are evaluations at `Λ` of
polynomials over `𝔽` in the entries of `Λ`; in particular they lie in `𝔽_{Q^k}` when the entries
of `Λ` do. (The earlier version asked for `cl` with coefficients in `𝔽`; that is false for
general `Λ ∈ M^{ν×s}`, e.g. for `V = {δ s₁² + s₁ s₂ + 1 = 0}` and `Λ = (θ, 1)` the kernel of
`M[δ,λ,T] → M[V]` is generated by `(δ - θ) T² + λ T + 1`.) -/
def l42c_NP (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (δ₀ : Fin (S.h + 1) → M)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) : Prop :=
  ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
    (cl : MvPolynomial (Fin (S.h + 1)) M),
    cl ≠ 0 ∧ MvPolynomial.eval δ₀ cl ≠ 0 ∧
    (∀ μ : Fin (S.h + 1) →₀ ℕ, ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
      cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ∧
    (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
    ∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) M), 0 < d ∧
      Ψl = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
      (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)

/-- Relaxed degree bound for the bad-locus polynomial `B` of `l42c_noether_chow` (owner-approved
2026-12-23, message 2066): `(max 1 Δ * (m + 1)) ^ c`, where `c` depends only on the system `S`.
The exponent `c` is always taken to satisfy `1 ≤ c`, so the bound is at least `max 1 Δ`. -/
def l42cBound (S : FrobSystem 𝔽) (Δ c : ℕ) : ℕ :=
  (max 1 Δ * (S.m + 1)) ^ c

/-- The relaxed bound dominates `Δ` whenever the exponent is positive. -/
private lemma le_l42cBound (S : FrobSystem 𝔽) {Δ c : ℕ} (hc : 1 ≤ c) :
    Δ ≤ l42cBound S Δ c := by
  unfold l42cBound
  have hbase1 : 1 ≤ max 1 Δ * (S.m + 1) := by
    have h1 : 1 ≤ max 1 Δ := le_max_left _ _
    have h2 : 1 ≤ S.m + 1 := Nat.succ_pos S.m
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hΔ : Δ ≤ max 1 Δ * (S.m + 1) := by
    calc Δ ≤ max 1 Δ := le_max_right _ _
      _ = max 1 Δ * 1 := (mul_one _).symm
      _ ≤ max 1 Δ * (S.m + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
  calc Δ ≤ max 1 Δ * (S.m + 1) := hΔ
    _ = (max 1 Δ * (S.m + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (max 1 Δ * (S.m + 1)) ^ c := Nat.pow_le_pow_right hbase1 hc

/-- Evaluation of a polynomial in the generic matrix entries over `𝔽` at a matrix `Λ` over `M`. -/
noncomputable def l42cEv {ν : ℕ} {s : ℕ} (Λ : Fin ν → Fin s → M) :
    MvPolynomial (Fin ν × Fin s) 𝔽 →+* M :=
  MvPolynomial.eval₂Hom (algebraMap 𝔽 M) (fun il => Λ il.1 il.2)

/-- Polynomial ring of the generic matrix entries `Λ_{j,l}` over `𝔽`. -/
abbrev L42Lam (S : FrobSystem 𝔽) (ν : ℕ) : Type _ :=
  MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽

/-- L4-2c: the shape-and-vanishing predicate of a universal Noether relation (no degree bound):
`Ψ` over `𝔽[Λ][δ, λ, T]` has `T`-leading part `cl(δ) T^d` with `cl ≠ 0`, lower terms of `T`-degree
`< d`, and vanishes on `V` after evaluating `Λ` at every matrix over `M`. -/
def l42cRel (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1)))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) : Prop :=
  cl ≠ 0 ∧
    (∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), 0 < d ∧
      Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
      (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
    ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
      eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
        (MvPolynomial.map (l42cEv Λ) Ψ) = 0

/-- L4-2c helper A0: the vanishing predicate of `l42cRel` (membership in the ideal `𝔞` of universal
relations among `(δ, λ, T = s_l)` on `V`, polynomial in the generic matrix `Λ` over `𝔽`). -/
def l42cKer (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1)))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) : Prop :=
  ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
    eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
      (MvPolynomial.map (l42cEv Λ) Ψ) = 0


/-- Column index of the `(δ, λ, T)`-monomials in helper B: exponent vectors with entries `≤ B`. -/
abbrev L42Col (S : FrobSystem 𝔽) (ν B : ℕ) : Type _ :=
  Fin (S.h + 1 + ν + 1) → Fin (B + 1)

/-- The monomial of `(δ, λ, T)` with exponent vector `f`. -/
noncomputable def l42cMon {n B : ℕ} (f : Fin n → Fin (B + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))

/-- The `δ`-exponent part of a column (exponents of the marking variables). -/
noncomputable def l42cDelta (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B) :
    Fin (S.h + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k => (f (Fin.castAdd 1 (Fin.castAdd ν k)) : ℕ))

/-- The `λ`-exponents of a column all vanish. -/
private def l42cLamFree (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B) : Prop :=
  ∀ j : Fin ν, (f (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) : ℕ) = 0

/-- Admissible columns for the `T`-degree `d`: total degree `≤ B`, and either the `T`-exponent is
`< d`, or it equals `d` and the column is `λ`-free (the shape of `rename cl * T^d + R`). -/
private def l42cAllowed (S : FrobSystem 𝔽) (ν B d : ℕ) (f : L42Col S ν B) : Prop :=
  (∑ i, (f i : ℕ)) ≤ B ∧
    ((f (Fin.last (S.h + 1 + ν)) : ℕ) < d ∨
      ((f (Fin.last (S.h + 1 + ν)) : ℕ) = d ∧ l42cLamFree S ν B f))

/-- L4-2c helper B0 (dimension count). From `dim V = h+1+ν` and the ambient dimension `m`:
`h + 1 + ν ≤ m`. -/
private lemma l42c_nu_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {ν : ℕ} (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) :
    S.h + 1 + ν ≤ S.m := by
  have hdimR : ringKrullDim (MvPolynomial (Fin S.m) M) = (S.m : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := M) (ι := Fin S.m),
      ringKrullDim_eq_zero_of_field M]
    simp
  have hle : Var.dim V ≤ (S.m : WithBot ℕ∞) := by
    unfold Var.dim
    exact (ringKrullDim_quotient_le _).trans hdimR.le
  rw [hdim] at hle
  exact_mod_cast hle

/-- L4-2c helper B1 (row count). The Hilbert function bound `HF_V(B) ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}`
from `Var.HF_le`. -/
private lemma l42c_HF_bound (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (B : ℕ) :
    Var.HF 𝔽 V B ≤ 2 ^ S.m * (max 1 Δ) ^ S.m * (B + 1) ^ (S.h + 1 + ν) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, Var.deg V = δ :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top Δ) hdeg) |>.imp
      fun _ h => h.symm
  have hδΔ : δ ≤ Δ := by
    have := hdeg
    rw [hδ] at this
    exact_mod_cast this
  refine (Var.HF_le (F := 𝔽) hV.1 hV.2.1 hdim hδ B).trans ?_
  have : max 1 δ ≤ max 1 Δ := max_le_max le_rfl hδΔ
  gcongr

/-- L4-2c helper B2 (numerics). `r · B` with `r ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}` and
`h+1+ν ≤ m` is below `(max 1 Δ (B+1)(m+1))^{3m+1}`. -/
private lemma l42c_arith (S : FrobSystem 𝔽) (Δ ν B : ℕ) (hν : S.h + 1 + ν ≤ S.m) :
    2 ^ S.m * (max 1 Δ) ^ S.m * (B + 1) ^ (S.h + 1 + ν) * B ≤
      (max 1 Δ * (B + 1) * (S.m + 1)) ^ (3 * S.m + 1) := by
  set D := max 1 Δ
  set X := D * (B + 1) * (S.m + 1) with hX
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDX : D ≤ X := by
    rw [hX, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hBX : B + 1 ≤ X := by
    rw [hX, mul_comm D, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hmX : S.m + 1 ≤ X := by
    rw [hX]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hX1 : 1 ≤ X := le_trans (by omega) hmX
  have h2 : 2 ^ S.m ≤ X ^ S.m :=
    Nat.pow_le_pow_left (le_trans (by have := S.hm; omega) hmX) _
  have h3 : D ^ S.m ≤ X ^ S.m := Nat.pow_le_pow_left hDX _
  have h4 : (B + 1) ^ (S.h + 1 + ν) ≤ X ^ S.m :=
    (Nat.pow_le_pow_left hBX _).trans (Nat.pow_le_pow_right hX1 hν)
  have h5 : B ≤ X := by omega
  calc 2 ^ S.m * D ^ S.m * (B + 1) ^ (S.h + 1 + ν) * B
      ≤ X ^ S.m * X ^ S.m * X ^ S.m * X := by gcongr
    _ = X ^ (3 * S.m + 1) := by ring

section l42cLinAlg

open Matrix

/-- Columns outside `S0` replaced by zero. -/
private noncomputable def l42cZeroCols {R : Type*} [Zero R] {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (S0 : Finset (Fin c)) : Matrix (Fin r) (Fin c) R :=
  fun i l => if l ∈ S0 then A i l else 0

private lemma l42c_cramer_core {F : Type*} [Field F] {n r c ρ d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c) (hC0 : ∀ q, C0 q ∈ S0)
    (hΔ : (A.submatrix R0 C0).det ≠ 0)
    (hrk : ((l42cZeroCols A S0).map
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))).rank ≤ ρ)
    (j : Fin c) (hjS : j ∈ S0) (hj : j ∉ Set.range C0) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v j ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ ρ * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set Ab := l42cZeroCols A S0 with hAb
  have hdb : ∀ i l, (Ab i l).totalDegree ≤ d := by
    intro i l
    simp only [hAb, l42cZeroCols]
    split_ifs
    · exact hd i l
    · simp
  have hsub : Ab.submatrix R0 C0 = A.submatrix R0 C0 := by
    ext x y
    simp [hAb, l42cZeroCols, hC0 y]
  have hrank : ∀ (R1 : Fin (ρ + 1) ↪ Fin r) (C1 : Fin (ρ + 1) ↪ Fin c),
      (Ab.submatrix R1 C1).det = 0 := by
    intro R1 C1
    by_contra hne
    have hne' : ((Ab.map φ).submatrix R1 C1).det ≠ 0 := by
      have : ((Ab.map φ).submatrix R1 C1) = (Ab.submatrix R1 C1).map φ := rfl
      have hdm : ((Ab.submatrix R1 C1).map φ).det = φ (Ab.submatrix R1 C1).det := by
        simpa using (RingHom.map_det φ (Ab.submatrix R1 C1)).symm
      rw [this, hdm]
      exact fun h => hne (hφ (by rw [h, map_zero]))
    have hunit : IsUnit ((Ab.map φ).submatrix R1 C1) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne')
    have h1 := Matrix.rank_of_isUnit _ hunit
    have h2 := Matrix.rank_submatrix_le (Ab.map φ) R1 C1
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨v, hAv, hvj, hvout, hvdeg⟩ :=
    Var.exists_cramer_kernel Ab hdb R0 C0 (by rwa [hsub]) hrank j hj
  have hsupp : ∀ k, k ∉ S0 → v k = 0 := by
    intro k hk
    refine hvout k ?_ ?_
    · rintro ⟨q, rfl⟩
      exact hk (hC0 q)
    · rintro rfl
      exact hk hjS
  refine ⟨v, ?_, hsupp, by rw [hvj, hsub]; exact hΔ, hvdeg⟩
  rw [← hAv]
  funext i
  simp only [Matrix.mulVec, dotProduct, hAb, l42cZeroCols]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ S0
  · simp [hl]
  · simp [hl, hsupp l hl]

/-- A nonzero minor of `A.map φ` uses only columns where `A` is not identically zero. -/
private lemma l42c_minor_cols {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) {r c ρ : ℕ}
    (A : Matrix (Fin r) (Fin c) R) (S0 : Finset (Fin c))
    (R0 : Fin ρ ↪ Fin r) (C0 : Fin ρ ↪ Fin c)
    (hΔ : ((l42cZeroCols A S0).map φ |>.submatrix R0 C0).det ≠ 0) (q : Fin ρ) : C0 q ∈ S0 := by
  by_contra hq
  apply hΔ
  refine Matrix.det_eq_zero_of_column_eq_zero q fun i => ?_
  simp [l42cZeroCols, hq]

/-- Variant (a) of the Cramer reduction: a kernel vector supported on `S0` with nonzero entry
`j` can be replaced by one with entries of degree `≤ r * d`. -/
private lemma l42c_cramer_of_ker {F : Type*} [Field F] {n r c d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (v0 : Fin c → MvPolynomial (Fin n) F) (hv0 : A *ᵥ v0 = 0)
    (hsupp : ∀ k, k ∉ S0 → v0 k = 0) (j : Fin c) (hjS : j ∈ S0) (hvj : v0 j ≠ 0) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v j ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set S1 := S0.erase j
  obtain ⟨Az, hAz⟩ : ∃ Az, Az = (l42cZeroCols A S1).map φ := ⟨_, rfl⟩
  obtain ⟨R0, C0, hdet, -⟩ := Var.exists_nonzero_maximal_minor Az
  have hC1 : ∀ q, C0 q ∈ S1 := l42c_minor_cols φ A S1 R0 C0 (hAz ▸ hdet)
  have hsubK : Az.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
    ext x y
    simp [hAz, l42cZeroCols, hC1 y]
  have hΔ : (A.submatrix R0 C0).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hsubK]
    have hdm : ((A.submatrix R0 C0).map φ).det = φ (A.submatrix R0 C0).det := by
      simpa using (RingHom.map_det φ (A.submatrix R0 C0)).symm
    rw [hdm, h0, map_zero]
  have hj : j ∉ Set.range C0 := by
    rintro ⟨q, hq⟩
    have := hC1 q
    rw [hq] at this
    simp [S1] at this
  -- column `j` lies in the span of the columns of `Az`
  obtain ⟨Ab, hAb⟩ : ∃ Ab, Ab = (l42cZeroCols A S0).map φ := ⟨_, rfl⟩
  set w : Fin c → FractionRing (MvPolynomial (Fin n) F) := fun l => -((φ (v0 j))⁻¹ * φ (v0 l))
  have hφvj : φ (v0 j) ≠ 0 := fun h => hvj (hφ (by rw [h, map_zero]))
  have hw : ∀ i, (Az *ᵥ w) i = φ (A i j) := by
    intro i
    have h0 : ∑ l, A i l * v0 l = 0 := by
      have := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct] using this
    have h0' : ∑ l, φ (A i l) * φ (v0 l) = 0 := by
      have := congrArg φ h0
      simpa [map_sum, map_mul] using this
    have hsplit : ∑ l, Az i l * φ (v0 l) = ∑ l, φ (A i l) * φ (v0 l) - φ (A i j) * φ (v0 j) := by
      refine eq_sub_of_add_eq ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add (Finset.univ : Finset (Fin c)) (fun l => φ (A i l) * φ (v0 l))
          (Finset.mem_univ j)]
      have hAzj : Az i j = 0 := by simp [hAz, l42cZeroCols, S1]
      rw [hAzj, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      by_cases hlS : l ∈ S0
      · simp [hAz, l42cZeroCols, S1, hlj, hlS]
      · simp [hAz, l42cZeroCols, S1, hlS, hsupp l hlS]
    simp only [Matrix.mulVec, dotProduct, w]
    have : ∑ l, Az i l * -((φ (v0 j))⁻¹ * φ (v0 l)) =
        -((φ (v0 j))⁻¹ * ∑ l, Az i l * φ (v0 l)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [this, hsplit, h0']
    field_simp
    ring
  have key : ∀ u i, (Ab *ᵥ u) i = (Az *ᵥ u) i + u j * φ (A i j) := by
    intro u i
    simp only [hAb, hAz, Matrix.mulVec, dotProduct, Matrix.map_apply, l42cZeroCols]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin c)) _ (Finset.mem_univ j)]
    have hrest : ∑ x ∈ Finset.univ.erase j, φ (if x ∈ S0 then A i x else 0) * u x =
        ∑ x ∈ Finset.univ.erase j, φ (if x ∈ S1 then A i x else 0) * u x := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      simp [S1, hlj]
    rw [hrest]
    simp [S1, hjS]
    ring
  have hrk : Ab.rank ≤ Az.rank := by
    rw [Matrix.rank, Matrix.rank]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨u + u j • w, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, hw, smul_eq_mul, key]
  obtain ⟨v, hAv, hvS, hvj', hvdeg⟩ :=
    l42c_cramer_core A hd S0 R0 C0 (fun q => Finset.mem_of_mem_erase (hC1 q)) hΔ
      (by rw [← hAb]; exact hrk.trans (le_of_eq rfl)) j hjS hj
  refine ⟨v, hAv, hvS, hvj', fun k => (hvdeg k).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Matrix.rank_le_height Az)

/-- Variant (b) (pigeonhole): more admissible columns than rows give a nonzero kernel vector with
entries of degree `≤ r * d`. -/
private lemma l42c_cramer_of_card {F : Type*} [Field F] {n r c d : ℕ}
    (A : Matrix (Fin r) (Fin c) (MvPolynomial (Fin n) F)) (hd : ∀ i j, (A i j).totalDegree ≤ d)
    (S0 : Finset (Fin c)) (hcard : r < S0.card) :
    ∃ v : Fin c → MvPolynomial (Fin n) F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v ≠ 0 ∧
      ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set φ := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set Ab := (l42cZeroCols A S0).map φ with hAb
  obtain ⟨R0, C0, hdet, -⟩ := Var.exists_nonzero_maximal_minor Ab
  have hC0 : ∀ q, C0 q ∈ S0 := l42c_minor_cols φ A S0 R0 C0 hdet
  have hsubK : Ab.submatrix R0 C0 = (A.submatrix R0 C0).map φ := by
    ext x y
    simp [hAb, l42cZeroCols, hC0 y]
  have hΔ : (A.submatrix R0 C0).det ≠ 0 := by
    intro h0
    apply hdet
    rw [hsubK]
    have hdm : ((A.submatrix R0 C0).map φ).det = φ (A.submatrix R0 C0).det := by
      simpa using (RingHom.map_det φ (A.submatrix R0 C0)).symm
    rw [hdm, h0, map_zero]
  have hρ : Ab.rank ≤ r := Matrix.rank_le_height Ab
  obtain ⟨j, hjS, hj⟩ : ∃ j ∈ S0, j ∉ Set.range C0 := by
    by_contra hcon
    push Not at hcon
    have hsub : S0 ⊆ Finset.univ.map C0 := by
      intro k hk
      obtain ⟨q, rfl⟩ := hcon k hk
      simp
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨v, hAv, hvS, hvj', hvdeg⟩ := l42c_cramer_core A hd S0 R0 C0 hC0 hΔ le_rfl j hjS hj
  refine ⟨v, hAv, hvS, fun h => hvj' (by rw [h]; rfl), fun k => (hvdeg k).trans ?_⟩
  exact Nat.mul_le_mul_right _ hρ

/-- Transport of the Cramer reductions to arbitrary finite column and variable types: given
`A` over `F[τ]` with entries of degree `≤ d` and a column set `S0`, either (a) a kernel vector
supported on `S0` with nonzero entry `j`, or (b) `r < #S0`, yields a kernel vector supported on
`S0`, nonzero (at `j` in case (a)), with entries of degree `≤ r * d`. -/
private lemma l42c_linalg_gen {F : Type*} [Field F] {τ σ : Type*} [Fintype τ] [Fintype σ] [DecidableEq σ]
    {r d : ℕ} (A : Matrix (Fin r) σ (MvPolynomial τ F)) (hd : ∀ i f, (A i f).totalDegree ≤ d)
    (S0 : Finset σ) (j : σ) (hjS : j ∈ S0)
    (hyp : (∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0) ∨
      r < S0.card) :
    ∃ v : σ → MvPolynomial τ F, A *ᵥ v = 0 ∧ (∀ k, k ∉ S0 → v k = 0) ∧ v ≠ 0 ∧
      ((∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0) →
        v j ≠ 0) ∧ ∀ k, (v k).totalDegree ≤ r * d := by
  classical
  set eσ := Fintype.equivFin σ
  set eτ := Fintype.equivFin τ
  set ψ := MvPolynomial.renameEquiv F eτ
  set A' : Matrix (Fin r) (Fin (Fintype.card σ)) (MvPolynomial (Fin (Fintype.card τ)) F) :=
    Matrix.of fun i k => ψ (A i (eσ.symm k)) with hA'
  have hd' : ∀ i k, (A' i k).totalDegree ≤ d := by
    intro i k
    simp only [hA', Matrix.of_apply, ψ, MvPolynomial.renameEquiv_apply]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hd _ _)
  set S0' := S0.map eσ.toEmbedding
  have hmem : ∀ k, k ∈ S0' ↔ eσ.symm k ∈ S0 := by
    intro k
    simp [S0']
  -- transport back
  have back : ∀ v' : Fin (Fintype.card σ) → MvPolynomial (Fin (Fintype.card τ)) F,
      A' *ᵥ v' = 0 → A *ᵥ (fun f => ψ.symm (v' (eσ f))) = 0 := by
    intro v' hv'
    funext i
    have h := congrArg ψ.symm (congrFun hv' i)
    simp only [Matrix.mulVec, dotProduct, hA', Matrix.of_apply, map_sum, map_mul,
      AlgEquiv.symm_apply_apply, Pi.zero_apply, map_zero] at h ⊢
    rw [← h]
    exact (Equiv.sum_comp eσ.symm _).symm.trans (by simp)
  have hdegback : ∀ p, (ψ.symm p).totalDegree = p.totalDegree := by
    intro p
    simp only [ψ, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.totalDegree_renameEquiv _ _
  by_cases ha : ∃ v0 : σ → MvPolynomial τ F, A *ᵥ v0 = 0 ∧ (∀ k, k ∉ S0 → v0 k = 0) ∧ v0 j ≠ 0
  · obtain ⟨v0, hv0, hsupp, hvj⟩ := ha
    obtain ⟨v', hAv', hvS', hvj', hvdeg'⟩ :=
      l42c_cramer_of_ker A' hd' S0' (fun k => ψ (v0 (eσ.symm k))) (by
        funext i
        have h := congrArg ψ (congrFun hv0 i)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h
        simp only [Matrix.mulVec, dotProduct, hA', Matrix.of_apply, Pi.zero_apply]
        rw [← h]
        exact (Equiv.sum_comp eσ.symm (fun f => ψ (A i f) * ψ (v0 f)))) (fun k hk => by
          rw [hsupp _ ((hmem k).not.mp hk), map_zero]) (eσ j) (by simp [hmem, hjS])
        (by simpa using hvj)
    refine ⟨fun f => ψ.symm (v' (eσ f)), back v' hAv', fun k hk => ?_, ?_, fun _ => ?_,
      fun k => by rw [hdegback]; exact hvdeg' _⟩
    · show ψ.symm (v' (eσ k)) = 0
      rw [hvS' _ (by simpa [hmem] using hk), map_zero]
    · intro h
      exact hvj' (by simpa using congrFun h j)
    · simpa using hvj'
  · have hcard : r < S0.card := hyp.resolve_left ha
    obtain ⟨v', hAv', hvS', hvne', hvdeg'⟩ :=
      l42c_cramer_of_card A' hd' S0' (by simpa [S0'] using hcard)
    refine ⟨fun f => ψ.symm (v' (eσ f)), back v' hAv', fun k hk => ?_, ?_, fun h => (ha h).elim,
      fun k => by rw [hdegback]; exact hvdeg' _⟩
    · show ψ.symm (v' (eσ k)) = 0
      rw [hvS' _ (by simpa [hmem] using hk), map_zero]
    · intro h
      apply hvne'
      funext k
      have := congrFun h (eσ.symm k)
      simpa using this

end l42cLinAlg

/-- L4-2c helper B3 (Cramer on a column subset, pure linear algebra over a polynomial ring over a
field). If `v0` is a kernel vector of `A` supported on `S0` with `v0 j ≠ 0`, `j ∈ S0`, then there is
a kernel vector `v` supported on `S0` with `v j ≠ 0` and entries of total degree `≤ r · B`. Proof:
`exists_nonzero_maximal_minor` over the fraction field of the polynomial ring to pick a maximal
minor on `S0 \ {j}` (column `j` is dependent on it), then `exists_cramer_kernel` (Hermann.lean),
after clearing to the polynomial ring. Sorried; statement-first. -/
private lemma l42c_linalg {F : Type*} [Field F] {τ : Type*} [Fintype τ] {r B : ℕ} {σ : Type*}
    [Fintype σ] [DecidableEq σ]
    (A : Matrix (Fin r) σ (MvPolynomial τ F)) (hA : ∀ i f, (A i f).totalDegree ≤ B)
    (S0 : Finset σ) (v0 : σ → MvPolynomial τ F) (hv0 : A.mulVec v0 = 0)
    (hsupp : ∀ f, f ∉ S0 → v0 f = 0) (j : σ) (hj : j ∈ S0) (hvj : v0 j ≠ 0) :
    ∃ v : σ → MvPolynomial τ F, A.mulVec v = 0 ∧ (∀ f, f ∉ S0 → v f = 0) ∧ v j ≠ 0 ∧
      ∀ f, (v f).totalDegree ≤ r * B := by
  obtain ⟨v, hAv, hvS, -, hvj', hvdeg⟩ :=
    l42c_linalg_gen A hA S0 j hj (Or.inl ⟨v0, hv0, hsupp, hvj⟩)
  exact ⟨v, hAv, hvS, hvj' ⟨v0, hv0, hsupp, hvj⟩, hvdeg⟩

private lemma l42cMon_apply {n B : ℕ} (f : Fin n → Fin (B + 1)) (i : Fin n) :
    l42cMon f i = (f i : ℕ) := by
  simp [l42cMon]

private lemma l42c_finsupp_sum_eq {n : ℕ} (μ : Fin n →₀ ℕ) :
    (μ.sum fun _ e => e) = ∑ i, μ i :=
  Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)

private lemma l42cMon_sum {n B : ℕ} (f : Fin n → Fin (B + 1)) :
    ((l42cMon f).sum fun _ e => e) = ∑ i, (f i : ℕ) := by
  rw [l42c_finsupp_sum_eq]
  simp [l42cMon_apply]

section l42cMat

open Matrix

/-- All coefficients (in `𝔽[κ]`) of `q` have total degree `≤ k`. -/
private def l42cCD {ι κ : Type*} (q : MvPolynomial ι (MvPolynomial κ 𝔽)) (k : ℕ) : Prop :=
  ∀ γ, (q.coeff γ).totalDegree ≤ k

private lemma l42cCD_mono {ι κ : Type*} {q : MvPolynomial ι (MvPolynomial κ 𝔽)} {a b : ℕ}
    (h : l42cCD q a) (hab : a ≤ b) : l42cCD q b := fun γ => (h γ).trans hab

private lemma l42cCD_C {ι κ : Type*} {p : MvPolynomial κ 𝔽} {a : ℕ} (h : p.totalDegree ≤ a) :
    l42cCD (C p : MvPolynomial ι (MvPolynomial κ 𝔽)) a := by
  classical
  intro γ
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

private lemma l42cCD_X {ι κ : Type*} (i : ι) : l42cCD (X i : MvPolynomial ι (MvPolynomial κ 𝔽)) 0 := by
  classical
  intro γ
  rw [coeff_X]
  split_ifs <;> simp

private lemma l42cCD_one {ι κ : Type*} : l42cCD (1 : MvPolynomial ι (MvPolynomial κ 𝔽)) 0 := by
  classical
  intro γ
  rw [coeff_one]
  split_ifs <;> simp

private lemma l42cCD_zero {ι κ : Type*} (a : ℕ) : l42cCD (0 : MvPolynomial ι (MvPolynomial κ 𝔽)) a := by
  intro γ
  simp

private lemma l42cCD_sum {ι κ α : Type*} (s : Finset α) (f : α → MvPolynomial ι (MvPolynomial κ 𝔽))
    {a : ℕ} (h : ∀ i ∈ s, l42cCD (f i) a) : l42cCD (∑ i ∈ s, f i) a := by
  intro γ
  rw [coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi γ)

private lemma l42cCD_mul {ι κ : Type*} {p q : MvPolynomial ι (MvPolynomial κ 𝔽)} {a b : ℕ}
    (hp : l42cCD p a) (hq : l42cCD q b) : l42cCD (p * q) (a + b) := by
  classical
  intro γ
  rw [coeff_mul]
  exact (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun x _ => (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _)))

private lemma l42cCD_pow {ι κ : Type*} {p : MvPolynomial ι (MvPolynomial κ 𝔽)} {a : ℕ}
    (hp : l42cCD p a) (k : ℕ) : l42cCD (p ^ k) (k * a) := by
  induction k with
  | zero => simpa using (l42cCD_one (𝔽 := 𝔽) (ι := ι) (κ := κ))
  | succ k ih =>
    rw [pow_succ]
    exact l42cCD_mono (l42cCD_mul ih hp) (by ring_nf; omega)

private lemma l42cCD_prod {ι κ α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → MvPolynomial ι (MvPolynomial κ 𝔽)) (a : α → ℕ) (h : ∀ i ∈ s, l42cCD (f i) (a i)) :
    l42cCD (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (l42cCD_one (𝔽 := 𝔽) (ι := ι) (κ := κ))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact l42cCD_mul (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma l42cMon_injective {n B : ℕ} : Function.Injective (l42cMon (n := n) (B := B)) := by
  intro f g h
  funext i
  have := congrArg (fun μ : Fin n →₀ ℕ => μ i) h
  simp only [l42cMon] at this
  exact Fin.ext (by simpa using this)

/-- A polynomial of total degree `≤ B` is the sum of its monomials indexed by exponent vectors
with entries `≤ B`. -/
private lemma l42c_sum_mon {R : Type*} [CommSemiring R] {n B : ℕ} (Ψ : MvPolynomial (Fin n) R)
    (hΨ : Ψ.totalDegree ≤ B) :
    Ψ = ∑ f : Fin n → Fin (B + 1), monomial (l42cMon f) (Ψ.coeff (l42cMon f)) := by
  classical
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ f : Fin n → Fin (B + 1), l42cMon f = ν
  · obtain ⟨f, rfl⟩ := h
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hg
      rw [if_neg]
      exact fun h' => hg (l42cMon_injective h')
    · simp
  · rw [Finset.sum_eq_zero fun g _ => if_neg fun h' => h ⟨g, h'⟩]
    by_contra hne
    apply h
    have hsupp : ν ∈ Ψ.support := mem_support_iff.mpr hne
    have hdeg := (le_totalDegree hsupp).trans hΨ
    have hsum : ν.sum (fun _ e => e) = ∑ j, ν j := Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [hsum] at hdeg
    refine ⟨fun i => ⟨ν i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hdeg)⟩, ?_⟩
    ext i
    simp [l42cMon]

private lemma l42c_coeff_mon_eq_zero {R : Type*} [CommSemiring R] {n B : ℕ} (Ψ : MvPolynomial (Fin n) R)
    (hΨ : Ψ.totalDegree ≤ B) (f : Fin n → Fin (B + 1)) (hf : B < ∑ i, (f i : ℕ)) :
    Ψ.coeff (l42cMon f) = 0 := by
  by_contra hne
  have := le_totalDegree (mem_support_iff.mpr hne)
  rw [l42cMon_sum] at this
  omega

/-- A linear map `𝔽[x] → 𝔽^{HF_V(B)}` whose kernel on `𝔽[x]_{≤B}` is `I_𝔽(V) ∩ 𝔽[x]_{≤B}`. -/
private lemma l42c_proj {Ω : Type*} [Field Ω] [Algebra 𝔽 Ω] {m : ℕ} (V : Set (Fin m → Ω)) (B : ℕ) :
    ∃ Pr : MvPolynomial (Fin m) 𝔽 →ₗ[𝔽] (Fin (Var.HF 𝔽 V B) → 𝔽),
      ∀ p : MvPolynomial (Fin m) 𝔽, p.totalDegree ≤ B →
        (Pr p = 0 ↔ ∀ x ∈ V, aeval x p = 0) := by
  classical
  set I := vanishingIdeal 𝔽 V
  set W := (restrictTotalDegree (Fin m) 𝔽 B).map (Ideal.Quotient.mkₐ 𝔽 I).toLinearMap
  have hW : Module.finrank 𝔽 W = Var.HF 𝔽 V B := rfl
  let b := Module.finBasisOfFinrankEq 𝔽 W hW
  let π₀ : restrictTotalDegree (Fin m) 𝔽 B →ₗ[𝔽] (Fin (Var.HF 𝔽 V B) → 𝔽) :=
    b.equivFun.toLinearMap ∘ₗ ((Ideal.Quotient.mkₐ 𝔽 I).toLinearMap.submoduleMap _)
  obtain ⟨Pr, hPr⟩ := LinearMap.exists_extend π₀
  refine ⟨Pr, fun p hp => ?_⟩
  have hpm : p ∈ restrictTotalDegree (Fin m) 𝔽 B := (mem_restrictTotalDegree _ _ _).mpr hp
  have h1 : Pr p = π₀ ⟨p, hpm⟩ := by
    rw [← hPr]
    rfl
  rw [h1]
  simp only [π₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  rw [← Subtype.coe_inj]
  change (Ideal.Quotient.mkₐ 𝔽 I p) = 0 ↔ _
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact MvPolynomial.mem_vanishingIdeal_iff

/-- L4-2c matrix lemma (generic form). Let `y_i ∈ 𝔽[x][Λ]` have `Λ`-degree `≤ 1` and coefficients of
`x`-degree `≤ 1`. There is a matrix `A` over `𝔽[Λ]`, rows indexed by `HF_V(B)`, columns by exponent
vectors, entries of `Λ`-degree `≤ B`, such that a polynomial `Ψ` over `𝔽[Λ]` of total degree `≤ B`
vanishes at `y(x, Λ)` for all `Λ ∈ M` and `x ∈ V` iff its coefficient vector lies in the kernel
of `A`. -/
private lemma l42c_matrix_gen {Ω : Type*} [Field Ω] [Infinite Ω] [Algebra 𝔽 Ω] {σΛ : Type*} {m n : ℕ}
    (V : Set (Fin m → Ω)) (B : ℕ) (y : Fin n → MvPolynomial σΛ (MvPolynomial (Fin m) 𝔽))
    (hyc : ∀ i, l42cCD (y i) 1) (hyd : ∀ i, (y i).totalDegree ≤ 1) :
    ∃ A : Matrix (Fin (Var.HF 𝔽 V B)) (Fin n → Fin (B + 1)) (MvPolynomial σΛ 𝔽),
      (∀ i f, (A i f).totalDegree ≤ B) ∧
      ∀ Ψ : MvPolynomial (Fin n) (MvPolynomial σΛ 𝔽), Ψ.totalDegree ≤ B →
        ((∀ Λ : σΛ → Ω, ∀ x ∈ V,
            eval (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ (y i))
              (MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) Λ) Ψ) = 0) ↔
          A *ᵥ (fun f => Ψ.coeff (l42cMon f)) = 0) := by
  classical
  obtain ⟨Pr, hPr⟩ := l42c_proj (𝔽 := 𝔽) V B
  set P := MvPolynomial (Fin m) 𝔽
  let G : (Fin n → Fin (B + 1)) → MvPolynomial σΛ P := fun f => ∏ i, y i ^ (f i : ℕ)
  have hGc : ∀ f, l42cCD (G f) (∑ i, (f i : ℕ)) := by
    intro f
    have := l42cCD_prod Finset.univ (fun i => y i ^ (f i : ℕ)) (fun i => (f i : ℕ) * 1)
      (fun i _ => l42cCD_pow (hyc i) _)
    simpa using this
  have hGd : ∀ f, (G f).totalDegree ≤ ∑ i, (f i : ℕ) := by
    intro f
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (f i : ℕ) (hyd i)
  let A : Matrix (Fin (Var.HF 𝔽 V B)) (Fin n → Fin (B + 1)) (MvPolynomial σΛ 𝔽) :=
    Matrix.of fun r f => if ∑ i, (f i : ℕ) ≤ B then
      ∑ γ ∈ (G f).support, monomial γ (Pr ((G f).coeff γ) r) else 0
  have hAcoeff : ∀ r f γ, ∑ i, (f i : ℕ) ≤ B → (A r f).coeff γ = Pr ((G f).coeff γ) r := by
    intro r f γ hf
    simp only [A, Matrix.of_apply, if_pos hf, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.mp hγ, map_zero, Pi.zero_apply]
  have hAdeg : ∀ r f, (A r f).totalDegree ≤ B := by
    intro r f
    simp only [A, Matrix.of_apply]
    split_ifs with hf
    · refine totalDegree_finsetSum_le fun γ hγ => ?_
      refine (totalDegree_monomial_le _ _).trans ?_
      exact (le_totalDegree hγ).trans ((hGd f).trans hf)
    · simp
  refine ⟨A, hAdeg, fun Ψ hΨ => ?_⟩
  set c : (Fin n → Fin (B + 1)) → MvPolynomial σΛ 𝔽 := fun f => Ψ.coeff (l42cMon f)
  let Φ : MvPolynomial σΛ P := ∑ f, MvPolynomial.map (algebraMap 𝔽 P) (c f) * G f
  -- (E1) evaluation
  have hE1 : ∀ (Λ : σΛ → Ω) (x : Fin m → Ω),
      eval (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ (y i))
        (MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) Λ) Ψ) =
      eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ := by
    intro Λ x
    have hcomp : (eval₂Hom (algebraMap 𝔽 Ω) x).comp (algebraMap 𝔽 P) = algebraMap 𝔽 Ω := by
      ext a
      simp [P]
    conv_lhs => rw [l42c_sum_mon Ψ hΨ]
    simp only [Φ, map_sum, map_monomial, eval₂_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [eval_monomial, eval₂_mul, eval₂_map, hcomp, eval₂_prod]
    simp only [eval₂_pow]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [l42cMon]
  -- (E2) vanishing coefficientwise
  have hE2 : (∀ Λ : σΛ → Ω, ∀ x ∈ V, eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ = 0) ↔
      ∀ γ, ∀ x ∈ V, aeval x (Φ.coeff γ) = 0 := by
    constructor
    · intro H γ x hx
      have h0 : MvPolynomial.map (eval₂Hom (algebraMap 𝔽 Ω) x) Φ = 0 :=
        MvPolynomial.funext fun Λ => by rw [eval_map, map_zero]; exact H Λ x hx
      have := congrArg (fun q => q.coeff γ) h0
      simpa [coeff_map, aeval_def] using this
    · intro H Λ x hx
      rw [eval₂_eq]
      refine Finset.sum_eq_zero fun γ _ => ?_
      have := H γ x hx
      rw [aeval_def] at this
      simp [this]
  -- (E3) degree of coefficients
  have hE3 : ∀ γ, (Φ.coeff γ).totalDegree ≤ B := by
    refine l42cCD_sum _ _ fun f _ => ?_
    by_cases hcf : c f = 0
    · rw [hcf, map_zero, zero_mul]
      exact l42cCD_zero _
    · have hf : ∑ i, (f i : ℕ) ≤ B := by
        by_contra hlt
        exact hcf (l42c_coeff_mon_eq_zero Ψ hΨ f (by omega))
      have hmap : l42cCD (MvPolynomial.map (algebraMap 𝔽 P) (c f)) 0 := by
        intro γ
        rw [coeff_map]
        simp [P, MvPolynomial.algebraMap_eq]
      exact l42cCD_mono (l42cCD_mul hmap (hGc f)) (by omega)
  -- (E5) the matrix computes the projections of the coefficients
  have hE5 : ∀ r γ, ((A *ᵥ c) r).coeff γ = Pr (Φ.coeff γ) r := by
    intro r γ
    simp only [Matrix.mulVec, dotProduct, coeff_sum, Φ, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∑ i, (f i : ℕ) ≤ B
    · rw [mul_comm, coeff_mul, coeff_mul, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [hAcoeff r f ab.2 hf, coeff_map, ← Algebra.smul_def, map_smul]
      rfl
    · have hc0 : c f = 0 := l42c_coeff_mon_eq_zero Ψ hΨ f (by omega)
      rw [hc0]
      simp
  -- assemble
  constructor
  · intro H
    have H' : ∀ Λ : σΛ → Ω, ∀ x ∈ V, eval₂ (eval₂Hom (algebraMap 𝔽 Ω) x) Λ Φ = 0 :=
      fun Λ x hx => (hE1 Λ x).symm.trans (H Λ x hx)
    have H2 := hE2.mp H'
    funext r
    ext γ
    rw [hE5, (hPr _ (hE3 γ)).mpr (H2 γ)]
    simp
  · intro H Λ x hx
    rw [hE1]
    refine hE2.mpr (fun γ => (hPr _ (hE3 γ)).mp ?_) Λ x hx
    funext r
    have := congrArg (fun q => q.coeff γ) (congrFun H r)
    simpa [hE5] using this

end l42cMat

/-- L4-2c helper B6 (kernel equivalence with the Hilbert-function row space). For every `l`
and `B` there is a matrix `A` over `𝔽[Λ]` with rows indexed by `HF_V(B)` and entries of
`Λ`-degree `≤ B` such that, for every `Ψ` of total degree `≤ B`, the vanishing of `Ψ` on `V` at all
matrices `Λ` over `M` is equivalent to `A · (coefficients of Ψ) = 0`. Uses `span_vanishing_le_of_perfect`
(Galois descent, `𝔽` finite hence perfect), a projection `𝔽[x]_{≤B} → 𝔽^{HF_V(B)}` with kernel
`I_𝔽(V) ∩ 𝔽[x]_{≤B}`, and `MvPolynomial.funext` over the infinite field `M`. Sorried;
statement-first. -/
private lemma l42c_matrix (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (ν B : ℕ) (l : Fin (S.m - (S.h + 1))) :
    ∃ A : Matrix (Fin (Var.HF 𝔽 V B)) (L42Col S ν B) (L42Lam S ν),
      (∀ i f, (A i f).totalDegree ≤ B) ∧
      ∀ Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν), Ψ.totalDegree ≤ B →
        ((∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
            eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
              (MvPolynomial.map (l42cEv Λ) Ψ) = 0) ↔
          A.mulVec (fun f => Ψ.coeff (l42cMon f)) = 0) := by
  classical
  set y : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin ν × Fin (S.m - (S.h + 1)))
      (MvPolynomial (Fin S.m) 𝔽) :=
    Fin.append (Fin.append (fun i => C (X (S.mark i)))
      (fun j => ∑ l', X (j, l') * C (X (S.nonMarkIdx l')))) (fun _ => C (X (S.nonMarkIdx l)))
    with hy
  have hy1 : ∀ i, y (Fin.castAdd 1 (Fin.castAdd ν i)) = C (X (S.mark i)) := fun i => by
    rw [hy, Fin.append_left, Fin.append_left]
  have hy2 : ∀ j, y (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j)) =
      ∑ l', X (j, l') * C (X (S.nonMarkIdx l')) := fun j => by
    rw [hy, Fin.append_left, Fin.append_right]
  have hy3 : ∀ k : Fin 1, y (Fin.natAdd (S.h + 1 + ν) k) = C (X (S.nonMarkIdx l)) := fun k => by
    rw [hy, Fin.append_right]
  clear_value y
  have hyc : ∀ i, l42cCD (y i) 1 := by
    intro i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1]
      exact l42cCD_C (by simp)
    · rw [hy2]
      refine l42cCD_sum _ _ fun l' _ => ?_
      exact l42cCD_mono (l42cCD_mul (l42cCD_X (𝔽 := 𝔽) (κ := Fin S.m) (j, l'))
        (l42cCD_C (a := 1) (by simp))) (by omega)
    · rw [hy3]
      exact l42cCD_C (by simp)
  have hyd : ∀ i, (y i).totalDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1, totalDegree_C]; omega
    · rw [hy2]
      refine totalDegree_finsetSum_le fun l' _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      simp
    · rw [hy3, totalDegree_C]; omega
  obtain ⟨A, hAdeg, hA⟩ := l42c_matrix_gen V B y hyc hyd
  refine ⟨A, hAdeg, fun Ψ hΨ => ?_⟩
  rw [← hA Ψ hΨ]
  have hpt : ∀ (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M),
      (fun i => eval₂ (eval₂Hom (algebraMap 𝔽 M) x) (fun il => Λ il.1 il.2) (y i)) =
      Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l) := by
    intro Λ x
    funext i
    refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i) (fun k => ?_) i
    rotate_left
    · rw [hy1]
      simp
    · rw [hy2]
      simp [FrobSystem.nonMark, eval₂_sum]
    · rw [hy3]
      simp [FrobSystem.nonMark]
  constructor
  · intro H Λ' x hx
    have := H (fun j l' => Λ' (j, l')) x hx
    rw [← hpt] at this
    exact this
  · intro H Λ x hx
    have := H (fun il => Λ il.1 il.2) x hx
    rw [hpt] at this
    exact this

/-- L4-2c helper A2a (building a polynomial from coefficients on a column set of bounded degree). -/
private lemma l42c_build_simple {R : Type*} [CommSemiring R] {n E : ℕ}
    (S0 : Finset (Fin n → Fin (E + 1))) (hS0 : ∀ f ∈ S0, ∑ i, (f i : ℕ) ≤ E)
    (v : (Fin n → Fin (E + 1)) → R) (hv : ∀ f, f ∉ S0 → v f = 0) :
    ∃ Ψ : MvPolynomial (Fin n) R, (∀ f, Ψ.coeff (l42cMon f) = v f) ∧ Ψ.totalDegree ≤ E := by
  classical
  refine ⟨∑ f ∈ S0, monomial (l42cMon f) (v f), fun f => ?_, ?_⟩
  · rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases hf : f ∈ S0
    · rw [Finset.sum_eq_single f]
      · simp
      · intro g _ hg
        rw [if_neg]
        exact fun h' => hg (l42cMon_injective h')
      · intro h; exact (h hf).elim
    · rw [hv f hf]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [if_neg]
      intro h'
      exact hf (l42cMon_injective h' ▸ hg)
  · refine totalDegree_finsetSum_le fun f hf => ?_
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (show ((l42cMon f).sum fun _ e => e) ≤ E by rw [l42cMon_sum]; exact hS0 f hf)

/-- L4-2c helper A2b (numerics of the pigeonhole). With `t = 2^m D^m (2n)^n` and `E = n t`,
`2^m D^m (E+1)^(n-1) < t^n` and `E ≤ (D (m+1))^(4m+3)` when `1 ≤ n ≤ m+1`, `1 ≤ D`. -/
private lemma l42c_ker_arith (m D k : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hk : k + 1 ≤ m + 1) :
    2 ^ m * D ^ m * ((k + 1) * (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) + 1) ^ k <
        (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) ^ (k + 1) ∧
      (k + 1) * (2 ^ m * D ^ m * (2 * (k + 1)) ^ (k + 1)) ≤ (D * (m + 1)) ^ (4 * m + 3) := by
  set a := 2 ^ m * D ^ m with ha
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set t := a * (2 * (k + 1)) ^ (k + 1) with ht
  have ht' : t = a * (2 * (k + 1)) ^ k * (2 * (k + 1)) := by rw [ht, pow_succ]; ring
  have hb1 : 1 ≤ a * (2 * (k + 1)) ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · have hE : (k + 1) * t + 1 ≤ 2 * (k + 1) * t := by nlinarith
    calc a * ((k + 1) * t + 1) ^ k ≤ a * (2 * (k + 1) * t) ^ k := by gcongr
      _ = a * (2 * (k + 1)) ^ k * t ^ k := by rw [mul_pow]; ring
      _ < t * t ^ k := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          rw [ht']
          nlinarith
      _ = t ^ (k + 1) := by ring
  · set X := D * (m + 1) with hX
    have hm1 : m + 1 ≤ X := by rw [hX]; nlinarith
    have hDX : D ≤ X := by rw [hX]; nlinarith
    have hX1 : 1 ≤ X := le_trans (by omega) hm1
    have h2X : 2 ≤ X := le_trans (by omega) hm1
    have h2 : 2 ^ m ≤ X ^ m := Nat.pow_le_pow_left h2X _
    have h2' : 2 ^ (k + 1) ≤ X ^ (m + 1) :=
      (Nat.pow_le_pow_right (by omega) hk).trans (Nat.pow_le_pow_left h2X _)
    have h3 : (k + 1) ^ (k + 1) ≤ X ^ (m + 1) :=
      (Nat.pow_le_pow_left (by omega : k + 1 ≤ X) _).trans (Nat.pow_le_pow_right hX1 hk)
    calc (k + 1) * (a * (2 * (k + 1)) ^ (k + 1))
        = (k + 1) * (2 ^ m * D ^ m * (2 ^ (k + 1) * (k + 1) ^ (k + 1))) := by rw [ha, mul_pow]
      _ ≤ X * (X ^ m * X ^ m * (X ^ (m + 1) * X ^ (m + 1))) := by
          have hk1 : k + 1 ≤ X := by omega
          have hD' : D ^ m ≤ X ^ m := Nat.pow_le_pow_left hDX _
          gcongr
      _ = X ^ (4 * m + 3) := by ring

/-- L4-2c helper A2 (pigeonhole). The ideal `𝔞` of `l42cKer` contains a nonzero element of
`(δ, λ, T)`-degree at most `l42cBound S Δ c`.  Proof: the map from `𝔽(Λ)[δ,λ,T]_{≤E}` (dimension
`C(E+h+ν+2, h+ν+2)`) to `𝔽(Λ) ⊗ 𝔽[x]_{≤E}/I(V)_{≤E}` (dimension `≤ HF_V(E) ≤ 2^m (max 1 Δ)^m
(E+1)^{h+1+ν}` by `Var.HF_le`; `λ_j = Σ Λ_{jl} s_l` has degree 1) has a kernel once `E ≳ (max 1 Δ)^m`;
clear denominators in `𝔽[Λ]`. -/
private theorem l42c_ker_small (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ Ψ₁ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν),
        Ψ₁ ≠ 0 ∧ l42cKer S V ν l Ψ₁ ∧ Ψ₁.totalDegree ≤ l42cBound S Δ c := by
  refine ⟨4 * S.m + 3, by omega, ?_⟩
  intro V hV Δ ν hdeg hdim l
  classical
  have hk := l42c_nu_le (M := M) S hdim
  have hD : 1 ≤ max 1 Δ := le_max_left _ _
  obtain ⟨harith1, harith2⟩ := l42c_ker_arith S.m (max 1 Δ) (S.h + 1 + ν) hD (by have := S.hm; omega) (by omega)
  set t := 2 ^ S.m * (max 1 Δ) ^ S.m * (2 * (S.h + 1 + ν + 1)) ^ (S.h + 1 + ν + 1) with ht
  set E := (S.h + 1 + ν + 1) * t with hE
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have htE : t ≤ E + 1 := by rw [hE]; nlinarith
  obtain ⟨A, hAdeg, hA⟩ := l42c_matrix S hV ν E l
  let emb : (Fin (S.h + 1 + ν + 1) → Fin t) ↪ L42Col S ν E :=
    ⟨fun g i => Fin.castLE htE (g i), fun g g' h => funext fun i => Fin.ext (by
      simpa using congrArg Fin.val (congrFun h i))⟩
  set S0 : Finset (L42Col S ν E) := Finset.univ.map emb with hS0def
  have hcardS0 : S0.card = t ^ (S.h + 1 + ν + 1) := by
    simp [hS0def, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS0 : ∀ f ∈ S0, ∑ i, (f i : ℕ) ≤ E := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp hf
    calc ∑ i, ((emb g i : Fin (E + 1)) : ℕ) = ∑ i, ((g i : Fin t) : ℕ) := rfl
      _ ≤ ∑ _i : Fin (S.h + 1 + ν + 1), t := Finset.sum_le_sum fun i _ => (g i).isLt.le
      _ = E := by simp [hE]
  have hHF := l42c_HF_bound S hV Δ ν hdeg hdim E
  have hcard : Var.HF 𝔽 V E < S0.card := by
    rw [hcardS0]
    exact lt_of_le_of_lt hHF harith1
  have hj : emb (fun _ => ⟨0, ht1⟩) ∈ S0 := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨v, hAv, hvS, hvne, -, -⟩ := l42c_linalg_gen A hAdeg S0 _ hj (Or.inr hcard)
  obtain ⟨Ψ, hcoeff, hdegΨ⟩ := l42c_build_simple S0 hS0 v hvS
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro h0
    apply hvne
    funext f
    rw [← hcoeff f, h0]
    simp
  · refine (hA Ψ hdegΨ).mpr ?_
    rw [show (fun f => Ψ.coeff (l42cMon f)) = v from funext hcoeff]
    exact hAv
  · refine hdegΨ.trans ?_
    unfold l42cBound
    exact harith2

section L42cReduce

open Polynomial

/-- Pseudo-division by a nonzero polynomial over a domain. -/
private theorem l42c_pseudoDiv {D : Type*} [CommRing D] [IsDomain D] (q : D[X]) (hq : q ≠ 0) :
    ∀ F : D[X], ∃ (k : ℕ) (Q R : D[X]),
      Polynomial.C q.leadingCoeff ^ k * F = Q * q + R ∧ R.degree < q.degree := by
  intro F
  induction hn : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  by_cases hlt : F.degree < q.degree
  · exact ⟨0, 0, F, by simp, hlt⟩
  push Not at hlt
  have hF : F ≠ 0 := by
    rintro rfl
    simp at hlt
    exact hq hlt
  have hle : q.natDegree ≤ F.natDegree := natDegree_le_natDegree hlt
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hlF : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  set p1 := Polynomial.C q.leadingCoeff * F with hp1
  set p2 := Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree) * q with hp2
  have hd1 : p1.degree = F.degree := by
    rw [hp1, degree_C_mul hlq]
  have hd2 : p2.degree = F.degree := by
    rw [hp2, degree_mul, degree_mul, degree_C hlF, degree_X_pow, zero_add,
      degree_eq_natDegree hq, degree_eq_natDegree hF]
    norm_cast
    omega
  have hp1ne : p1 ≠ 0 := by
    rw [hp1]; exact mul_ne_zero (by simpa using hlq) hF
  have hlc : p1.leadingCoeff = p2.leadingCoeff := by
    rw [hp1, hp2, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_C, leadingCoeff_X_pow, mul_one, mul_comm]
  have hdeg : (p1 - p2).degree < F.degree := by
    have := degree_sub_lt_left (hd1.trans hd2.symm) hp1ne hlc
    rwa [hd1] at this
  by_cases h0 : p1 - p2 = 0
  · refine ⟨1, Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree), 0, ?_, ?_⟩
    · rw [pow_one, add_zero]
      have : p1 = p2 := sub_eq_zero.mp h0
      rw [← hp1, this]
    · rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by simpa using hq)
  have hnlt : (p1 - p2).natDegree < n := by
    rw [← hn]
    exact natDegree_lt_natDegree h0 hdeg
  obtain ⟨k, Q, R, hQR, hR⟩ := ih _ hnlt (p1 - p2) rfl
  refine ⟨k + 1, Q + Polynomial.C q.leadingCoeff ^ k * (Polynomial.C F.leadingCoeff * Polynomial.X ^ (F.natDegree - q.natDegree)),
    R, ?_, hR⟩
  rw [pow_succ]
  have : Polynomial.C q.leadingCoeff ^ k * (p1 - p2) = Q * q + R := hQR
  rw [hp1, hp2] at this
  linear_combination this

/-- Core of the minimal-polynomial reduction: in a prime ideal `𝔟` of `D[X]` (`D` a UFD) that
contains no nonzero constants, a nonzero element `F₁` has a prime factor `P ∈ 𝔟` of positive degree
dividing every element of `𝔟`. -/
private theorem l42c_prime_generator {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    (𝔟 : Ideal D[X]) (h𝔟 : 𝔟.IsPrime) (hC : ∀ c : D, Polynomial.C c ∈ 𝔟 → c = 0)
    (F₁ : D[X]) (hF₁ : F₁ ∈ 𝔟) (hF₁ne : F₁ ≠ 0) :
    ∃ P ∈ 𝔟, 0 < P.natDegree ∧ ∀ F ∈ 𝔟, P ∣ F := by
  classical
  have hex : ∃ n, ∃ G ∈ 𝔟, G ≠ 0 ∧ G.natDegree = n := ⟨_, F₁, hF₁, hF₁ne, rfl⟩
  set n := Nat.find hex with hn
  obtain ⟨G, hG, hGne, hGn⟩ := Nat.find_spec hex
  have hmin : ∀ H ∈ 𝔟, H ≠ 0 → n ≤ H.natDegree := fun H hH hHne =>
    Nat.find_min' hex ⟨H, hH, hHne, rfl⟩
  -- an irreducible factor of `G` lying in `𝔟`
  have hGnu : ¬ IsUnit G := fun hu => h𝔟.ne_top (Ideal.eq_top_of_isUnit_mem _ hG hu)
  have hprod : (UniqueFactorizationMonoid.factors G).prod ∈ 𝔟 := by
    obtain ⟨c, hc⟩ := (UniqueFactorizationMonoid.factors_prod hGne).symm.dvd
    rw [hc]; exact 𝔟.mul_mem_right _ hG
  obtain ⟨P, hPf, hP𝔟⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem h𝔟 _).mp hprod
  have hPirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hPf
  have hPdvd : P ∣ G := UniqueFactorizationMonoid.dvd_of_mem_factors hPf
  have hPne : P ≠ 0 := hPirr.ne_zero
  have hPn : P.natDegree = n := by
    refine le_antisymm ?_ (hmin P hP𝔟 hPne)
    exact (natDegree_le_of_dvd hPdvd hGne).trans (le_of_eq (hGn.trans hn.symm))
  have hPpos : 0 < P.natDegree := by
    by_contra h0
    push Not at h0
    have hPC : P = Polynomial.C (P.coeff 0) := eq_C_of_natDegree_le_zero h0
    have := hC _ (hPC ▸ hP𝔟)
    exact hPne (by rw [hPC, this, Polynomial.C_0])
  refine ⟨P, hP𝔟, hPpos, fun F hF => ?_⟩
  obtain ⟨k, Q, R, hQR, hR⟩ := l42c_pseudoDiv P hPne F
  have hR𝔟 : R ∈ 𝔟 := by
    have h1 : Polynomial.C P.leadingCoeff ^ k * F ∈ 𝔟 := 𝔟.mul_mem_left _ hF
    have : R = Polynomial.C P.leadingCoeff ^ k * F - Q * P := by rw [hQR]; ring
    rw [this]; exact 𝔟.sub_mem h1 (𝔟.mul_mem_left _ hP𝔟)
  have hR0 : R = 0 := by
    by_contra hRne
    have h1 := hmin R hR𝔟 hRne
    have h2 : R.natDegree < P.natDegree := natDegree_lt_natDegree hRne hR
    omega
  rw [hR0, add_zero] at hQR
  have hPprime : Prime P := hPirr.prime
  have hdvd : P ∣ Polynomial.C P.leadingCoeff ^ k * F := ⟨Q, by rw [hQR, mul_comm]⟩
  rcases hPprime.dvd_or_dvd hdvd with h | h
  · exfalso
    have hc : P ∣ Polynomial.C P.leadingCoeff := hPprime.dvd_of_dvd_pow h
    have hlne : Polynomial.C P.leadingCoeff ≠ 0 := by simpa using hPne
    have := natDegree_le_of_dvd hc hlne
    rw [natDegree_C] at this
    omega
  · exact h


open MvPolynomial in
/-- The last variable as the polynomial variable. -/
noncomputable def l42cEquivLast (R : Type*) [CommRing R] (N : ℕ) :
    MvPolynomial (Fin (N + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin N) R) :=
  (MvPolynomial.renameEquiv R (finRotate (N + 1))).trans (MvPolynomial.finSuccEquiv R N)

open MvPolynomial in
private theorem l42cEquivLast_natDegree {R : Type*} [CommRing R] {N : ℕ}
    (Ψ : MvPolynomial (Fin (N + 1)) R) :
    (l42cEquivLast R N Ψ).natDegree = MvPolynomial.degreeOf (Fin.last N) Ψ := by
  simp only [l42cEquivLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
  rw [MvPolynomial.natDegree_finSuccEquiv, ← finRotate_last,
    MvPolynomial.degreeOf_rename_of_injective (finRotate (N + 1)).injective]

open MvPolynomial in
private theorem l42cEquivLast_rename_castSucc {R : Type*} [CommRing R] {N : ℕ}
    (p : MvPolynomial (Fin N) R) :
    l42cEquivLast R N (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  simp only [l42cEquivLast, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_rename]
  have hf : (⇑(finRotate (N + 1)) ∘ Fin.castSucc) = Fin.succ := by
    funext i
    apply Fin.ext
    rw [Function.comp_apply, coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  rw [hf]
  induction p using MvPolynomial.induction_on with
  | C a => simpa [Polynomial.algebraMap_apply] using (MvPolynomial.finSuccEquiv R N).commutes a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

open MvPolynomial in
private theorem l42cEquivLast_X_last {R : Type*} [CommRing R] {N : ℕ} :
    l42cEquivLast R N (MvPolynomial.X (Fin.last N)) = Polynomial.X := by
  simp [l42cEquivLast, MvPolynomial.finSuccEquiv_X_zero]


open MvPolynomial in
private theorem l42c_degreeOf_mul {R : Type*} [CommRing R] [IsDomain R] {N : ℕ} (j : Fin N)
    {a b : MvPolynomial (Fin N) R} (ha : a ≠ 0) (hb : b ≠ 0) :
    MvPolynomial.degreeOf j (a * b) = MvPolynomial.degreeOf j a + MvPolynomial.degreeOf j b := by
  rcases N with _ | n
  · exact j.elim0
  have key : ∀ p : MvPolynomial (Fin (n + 1)) R, MvPolynomial.degreeOf j p =
      (MvPolynomial.finSuccEquiv R n (MvPolynomial.rename (Equiv.swap j 0) p)).natDegree := by
    intro p
    rw [MvPolynomial.natDegree_finSuccEquiv]
    have := MvPolynomial.degreeOf_rename_of_injective (p := p) (Equiv.swap j 0).injective j
    rw [Equiv.swap_apply_left] at this
    exact this.symm
  have hinj : ∀ p : MvPolynomial (Fin (n + 1)) R, p ≠ 0 →
      MvPolynomial.finSuccEquiv R n (MvPolynomial.rename (Equiv.swap j 0) p) ≠ 0 := by
    intro p hp h
    apply hp
    have h1 := (MvPolynomial.finSuccEquiv R n).injective (h.trans (map_zero _).symm)
    exact MvPolynomial.rename_injective _ (Equiv.swap j 0).injective (h1.trans (map_zero _).symm)
  rw [key, key a, key b, map_mul, map_mul, Polynomial.natDegree_mul (hinj a ha) (hinj b hb)]

open MvPolynomial in
private theorem l42c_dvd_rename {R : Type*} [CommRing R] [IsDomain R] {k N : ℕ} (f : Fin k → Fin N)
    (hf : Function.Injective f) {a : MvPolynomial (Fin N) R} {c : MvPolynomial (Fin k) R}
    (hc : c ≠ 0) (h : a ∣ MvPolynomial.rename f c) :
    ∃ c' : MvPolynomial (Fin k) R, a = MvPolynomial.rename f c' := by
  classical
  obtain ⟨b, hb⟩ := h
  have hrc : MvPolynomial.rename f c ≠ 0 := by
    intro h0; apply hc
    exact MvPolynomial.rename_injective f hf (h0.trans (map_zero _).symm)
  have ha : a ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hrc hb
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hrc hb
  have hvars : (↑a.vars : Set (Fin N)) ⊆ Set.range f := by
    intro j hj
    have hj' : MvPolynomial.degreeOf j a ≠ 0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
    have h2 : MvPolynomial.degreeOf j (MvPolynomial.rename f c) ≠ 0 := by
      rw [hb, l42c_degreeOf_mul j ha hb0]; omega
    have h3 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr h2
    have h4 := MvPolynomial.vars_rename f c h3
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h4
    exact ⟨i, hi⟩
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range a f hf hvars
  exact ⟨q, hq.symm⟩

open MvPolynomial in
/-- Reduction of a universal relation to a divisor of a small element of a prime relation ideal. -/
private theorem l42c_reduce_core {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {k ν : ℕ} (𝔞 : Ideal (MvPolynomial (Fin (k + ν + 1)) R)) (h𝔞 : 𝔞.IsPrime)
    (hindep : ∀ Q ∈ 𝔞, (∀ μ ∈ Q.support, μ (Fin.last (k + ν)) = 0) → Q = 0)
    (Ψ₀ : MvPolynomial (Fin (k + ν + 1)) R) (h0𝔞 : Ψ₀ ∈ 𝔞)
    (cl₀ : MvPolynomial (Fin k) R) (hcl₀ : cl₀ ≠ 0) (d₀ : ℕ)
    (R₀ : MvPolynomial (Fin (k + ν + 1)) R) (hd₀ : 0 < d₀)
    (hΨ₀ : Ψ₀ = MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) cl₀ *
      MvPolynomial.X (Fin.last (k + ν)) ^ d₀ + R₀)
    (hR₀ : ∀ μ ∈ R₀.support, μ (Fin.last (k + ν)) < d₀)
    (Ψ₁ : MvPolynomial (Fin (k + ν + 1)) R) (h1𝔞 : Ψ₁ ∈ 𝔞) (h1ne : Ψ₁ ≠ 0) :
    ∃ Ψ ∈ 𝔞, ∃ cl : MvPolynomial (Fin k) R, cl ≠ 0 ∧
      (∃ (d : ℕ) (R' : MvPolynomial (Fin (k + ν + 1)) R), 0 < d ∧
        Ψ = MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) cl *
          MvPolynomial.X (Fin.last (k + ν)) ^ d + R' ∧
        ∀ μ ∈ R'.support, μ (Fin.last (k + ν)) < d) ∧
      Ψ.totalDegree ≤ Ψ₁.totalDegree := by
  classical
  set e := l42cEquivLast R (k + ν) with he
  have hren : ∀ c : MvPolynomial (Fin k) R,
      MvPolynomial.rename (fun i : Fin k => Fin.castAdd 1 (Fin.castAdd ν i)) c =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd ν) c) := by
    intro c; rw [MvPolynomial.rename_rename]; rfl
  have hsymmC : ∀ c, e.symm (Polynomial.C c) = MvPolynomial.rename Fin.castSucc c := by
    intro c; rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_rename_castSucc]
  have hsymmX : e.symm Polynomial.X = MvPolynomial.X (Fin.last (k + ν)) := by
    rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_X_last]
  have hsupp : ∀ (Q : MvPolynomial (Fin (k + ν + 1)) R), ∀ μ ∈ Q.support,
      μ (Fin.last (k + ν)) ≤ (e Q).natDegree := by
    intro Q μ hμ
    rw [he, l42cEquivLast_natDegree]
    exact MvPolynomial.monomial_le_degreeOf _ hμ
  let 𝔟 : Ideal (Polynomial (MvPolynomial (Fin (k + ν)) R)) := 𝔞.comap e.symm.toRingHom
  have hmem : ∀ F, F ∈ 𝔟 ↔ e.symm F ∈ 𝔞 := fun F => Iff.rfl
  have h𝔟 : 𝔟.IsPrime := Ideal.comap_isPrime _ _
  have hC : ∀ c, Polynomial.C c ∈ 𝔟 → c = 0 := by
    intro c hc
    rw [hmem, hsymmC] at hc
    have h0 := hindep _ hc (fun μ hμ => by
      have := hsupp _ μ hμ
      rw [← hsymmC, AlgEquiv.apply_symm_apply, Polynomial.natDegree_C] at this
      omega)
    exact MvPolynomial.rename_injective _ (Fin.castSucc_injective _) (h0.trans (map_zero _).symm)
  have hF1 : e Ψ₁ ∈ 𝔟 := by rw [hmem, AlgEquiv.symm_apply_apply]; exact h1𝔞
  have hF1ne : e Ψ₁ ≠ 0 := by
    intro h; apply h1ne; exact e.injective (h.trans (map_zero _).symm)
  obtain ⟨P, hP𝔟, hPpos, hPdvd⟩ := l42c_prime_generator 𝔟 h𝔟 hC (e Ψ₁) hF1 hF1ne
  have hPne : P ≠ 0 := by rintro rfl; simp at hPpos
  -- leading coefficient of `e Ψ₀`
  have hF0 : e Ψ₀ = Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl₀) * Polynomial.X ^ d₀ +
      e R₀ := by
    rw [hΨ₀, map_add, map_mul, map_pow, hren, he, l42cEquivLast_rename_castSucc,
      l42cEquivLast_X_last]
  have hR₀deg : (e R₀).degree < (Polynomial.C (MvPolynomial.rename (Fin.castAdd ν) cl₀) *
      Polynomial.X ^ d₀ : Polynomial _).degree := by
    have hc0 : MvPolynomial.rename (Fin.castAdd ν) cl₀ ≠ 0 := by
      intro h0; apply hcl₀
      exact MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _) (h0.trans (map_zero _).symm)
    rw [Polynomial.degree_C_mul_X_pow d₀ hc0]
    have hnat : (e R₀).natDegree < d₀ := by
      rw [he, l42cEquivLast_natDegree, MvPolynomial.degreeOf_lt_iff hd₀]
      exact hR₀
    by_cases hz : e R₀ = 0
    · rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hz]; exact_mod_cast hnat
  have hlc0 : (e Ψ₀).leadingCoeff = MvPolynomial.rename (Fin.castAdd ν) cl₀ := by
    rw [hF0, add_comm (Polynomial.C _ * _) (e R₀), Polynomial.leadingCoeff_add_of_degree_lt hR₀deg,
      Polynomial.leadingCoeff_C_mul_X_pow]
  obtain ⟨G, hG⟩ := hPdvd (e Ψ₀) (by rw [hmem, AlgEquiv.symm_apply_apply]; exact h0𝔞)
  have hlcdvd : P.leadingCoeff ∣ MvPolynomial.rename (Fin.castAdd ν) cl₀ := by
    rw [← hlc0, hG, Polynomial.leadingCoeff_mul]; exact dvd_mul_right _ _
  obtain ⟨cl, hcl⟩ := l42c_dvd_rename (Fin.castAdd ν) (Fin.castAdd_injective _ _) hcl₀ hlcdvd
  have hclne : cl ≠ 0 := by
    rintro rfl; rw [map_zero, Polynomial.leadingCoeff_eq_zero] at hcl; exact hPne hcl
  refine ⟨e.symm P, hP𝔟, cl, hclne, ⟨P.natDegree, e.symm P.eraseLead, hPpos, ?_, ?_⟩, ?_⟩
  · conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [map_add, map_mul, map_pow, hsymmC, hsymmX, hcl, hren, add_comm (e.symm P.eraseLead)]
  · intro μ hμ
    have h1 := hsupp _ μ hμ
    rw [AlgEquiv.apply_symm_apply] at h1
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · omega
    · rw [h, map_zero] at hμ; simp at hμ
  · obtain ⟨H, hH⟩ := hPdvd (e Ψ₁) hF1
    have hΨ₁ : Ψ₁ = e.symm P * e.symm H := by
      rw [← map_mul, ← hH, AlgEquiv.symm_apply_apply]
    have hH0 : e.symm H ≠ 0 := by
      intro h; rw [h, mul_zero] at hΨ₁; exact h1ne hΨ₁
    have hP0 : e.symm P ≠ 0 := by
      intro h; rw [h, zero_mul] at hΨ₁; exact h1ne hΨ₁
    rw [hΨ₁, MvPolynomial.totalDegree_mul_of_isDomain hP0 hH0]
    omega

/-- Evaluating a polynomial over `𝔽[Λ]` at algebraically independent elements of `A` is
injective into `A[Λ]`. -/
private theorem l42c_eval_ne_zero {𝔽 A : Type*} [Field 𝔽] [CommRing A] [IsDomain A] [Algebra 𝔽 A]
    {ι : Type*} {k : ℕ} (δa : Fin k → A) (hδ : AlgebraicIndependent 𝔽 δa)
    (cl : MvPolynomial (Fin k) (MvPolynomial ι 𝔽)) (hcl : cl ≠ 0) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 A)) (fun i => MvPolynomial.C (δa i)) cl ≠ 0 := by
  classical
  let y : Fin k ⊕ ι → MvPolynomial ι A :=
    Sum.elim (fun i => MvPolynomial.C (δa i)) MvPolynomial.X
  have hy : AlgebraicIndependent 𝔽 y := by
    have h := hδ.sumElim_comp (MvPolynomial.algebraicIndependent_X ι A)
    have h2 := h.comp (Equiv.sumComm (Fin k) ι) (Equiv.injective _)
    convert h2 using 1
    funext z
    rcases z with z | z <;> rfl
  have heq : MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 A))
      (fun i => MvPolynomial.C (δa i)) cl =
      MvPolynomial.aeval y ((MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).symm cl) := by
    obtain ⟨Q, rfl⟩ := (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).surjective cl
    rw [AlgEquiv.symm_apply_apply]
    change ((MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 A))
      (fun i => MvPolynomial.C (δa i))).comp
      (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).toRingEquiv.toRingHom) Q =
      (MvPolynomial.aeval y).toRingHom Q
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.algebraMap_eq]
    · intro i
      rcases i with i | i <;> simp [y]
  rw [heq]
  intro h0
  apply hcl
  have := (algebraicIndependent_iff_injective_aeval.mp hy) (h0.trans (map_zero _).symm)
  exact (MvPolynomial.sumAlgEquiv 𝔽 (Fin k) ι).symm.injective (this.trans (map_zero _).symm)

/-- Algebraic independence of a family of the right size over which `A[Λ]` is algebraic. -/
private theorem l42c_indep_of_rel {𝔽 A : Type*} [Field 𝔽] [CommRing A] [IsDomain A] [Algebra 𝔽 A]
    {ι κ : Type} [Fintype ι] [Fintype κ] {m n : ℕ} (a : Fin m → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := 𝔽) a))
    (htr : Algebra.trdeg 𝔽 A = n) (hcard : Fintype.card κ = n + Fintype.card ι)
    (w : κ → MvPolynomial ι A) (hX : ∀ i, ∃ k, w k = MvPolynomial.X i)
    (hrel : ∀ j, ∃ p : Polynomial (MvPolynomial κ 𝔽),
      p.map (MvPolynomial.aeval w).toRingHom ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom (MvPolynomial.C (a j)) p = 0) :
    AlgebraicIndependent 𝔽 w := by
  classical
  let B := MvPolynomial ι A
  let R' : Subalgebra 𝔽 B := Algebra.adjoin 𝔽 (Set.range w)
  have hR'mem : ∀ q, MvPolynomial.aeval w q ∈ R' := fun q => by
    show _ ∈ Algebra.adjoin 𝔽 (Set.range w)
    rw [← MvPolynomial.aeval_range]; exact ⟨q, rfl⟩
  let ψ : MvPolynomial κ 𝔽 →ₐ[𝔽] R' := (MvPolynomial.aeval w).codRestrict R' hR'mem
  let T : Subalgebra 𝔽 B := (Subalgebra.algebraicClosure R' B).restrictScalars 𝔽
  have hmemT : ∀ b : B, b ∈ T ↔ IsAlgebraic R' b := fun b => Iff.rfl
  have hR'T : ∀ b ∈ R', b ∈ T := fun b hb => by
    rw [hmemT]; exact isAlgebraic_algebraMap (⟨b, hb⟩ : R')
  have hgen : ∀ j, MvPolynomial.C (a j) ∈ T := by
    intro j
    obtain ⟨p, hp0, hp⟩ := hrel j
    rw [hmemT]
    refine ⟨p.map ψ.toRingHom, ?_, ?_⟩
    · intro h
      apply hp0
      have h2 := congrArg (Polynomial.map (R'.val.toRingHom)) h
      rw [Polynomial.map_map, Polynomial.map_zero] at h2
      exact h2
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hp
  have hall : ∀ b : B, b ∈ T := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C x =>
      obtain ⟨p, rfl⟩ := ha x
      have : MvPolynomial.C (MvPolynomial.aeval a p) =
          MvPolynomial.aeval (fun j => (MvPolynomial.C (a j) : B)) p := by
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      rw [this]
      have hle : Algebra.adjoin 𝔽 (Set.range (fun j => (MvPolynomial.C (a j) : B))) ≤ T :=
        Algebra.adjoin_le (Set.range_subset_iff.mpr hgen)
      exact hle (by rw [← MvPolynomial.aeval_range]; exact ⟨p, rfl⟩)
    | add p q hp hq => exact T.add_mem hp hq
    | mul_X p i hp =>
      refine T.mul_mem hp (hR'T _ ?_)
      obtain ⟨k, hk⟩ := hX i
      rw [← hk]; exact Algebra.subset_adjoin ⟨k, rfl⟩
  haveI : Algebra.IsAlgebraic R' B := ⟨fun b => (hmemT b).mp (hall b)⟩
  have hB : Algebra.trdeg 𝔽 B = (n : Cardinal) + Cardinal.lift (Cardinal.mk ι) := by
    rw [← trdeg_add_eq (A := B) 𝔽 A, htr, MvPolynomial.trdeg_of_isDomain]
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite 𝔽 w ?_).1
  rw [hB]
  simp [Cardinal.mk_fintype, hcard]

end L42cReduce

/-- The substitution `δ ↦ x_mark`, `λ_j ↦ Σ Λ_{jl} s_l`, `T ↦ s_l`, into polynomials in the generic
matrix `Λ` with coefficients in `𝔽[x]`. -/
noncomputable def l42cSubst (S : FrobSystem 𝔽) (ν : ℕ) (l : Fin (S.m - (S.h + 1))) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν) →+*
      MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (MvPolynomial (Fin S.m) 𝔽) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽)))
    (Fin.append (Fin.append (fun i => MvPolynomial.C (MvPolynomial.X (S.mark i)))
      (fun j => ∑ l', MvPolynomial.X (j, l') * MvPolynomial.C (MvPolynomial.X (S.nonMarkIdx l'))))
      (fun _ => MvPolynomial.C (MvPolynomial.X (S.nonMarkIdx l))))

private lemma l42cSubst_eval (S : FrobSystem 𝔽) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (x : Fin S.m → M)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    MvPolynomial.eval₂ (MvPolynomial.aeval (R := 𝔽) x).toRingHom (fun il => Λ il.1 il.2)
      (l42cSubst S ν l Ψ) =
    eval (Fin.append (Fin.append (fun i => x (S.mark i))
      (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
      (MvPolynomial.map (l42cEv Λ) Ψ) := by
  let g : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (MvPolynomial (Fin S.m) 𝔽) →+* M :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval (R := 𝔽) x).toRingHom (fun il => Λ il.1 il.2)
  change (g.comp (l42cSubst S ν l)) Ψ = ((MvPolynomial.eval _).comp
    (MvPolynomial.map (l42cEv Λ))) Ψ
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, l42cSubst, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
      MvPolynomial.eval_C, g, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, l42cEv]
    congr 1
    ext a
    simp
  · intro i
    simp only [RingHom.comp_apply, l42cSubst, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      MvPolynomial.eval_X, g, MvPolynomial.coe_eval₂Hom]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
      · simp
      · simp [FrobSystem.nonMark]
    · simp [FrobSystem.nonMark]

abbrev l42cA (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Type _ :=
  MvPolynomial (Fin S.m) 𝔽 ⧸ MvPolynomial.vanishingIdeal 𝔽 V

abbrev l42cB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) : Type _ :=
  MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) (l42cA S V)

/-- The map `𝔽[Λ][δ, λ, T] → A[Λ]`, `A = 𝔽[x]/I_𝔽(V)`, whose kernel is the ideal of universal
relations of `(δ, λ, s_l)` on `V`. -/
noncomputable def l42cPhi (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) :
    MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν) →+* l42cB S V ν :=
  (MvPolynomial.map (Ideal.Quotient.mk _)).comp (l42cSubst S ν l)

theorem l42c_ker_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    l42cKer S V ν l Ψ ↔ l42cPhi S V ν l Ψ = 0 := by
  classical
  let I := MvPolynomial.vanishingIdeal 𝔽 V
  constructor
  · intro h
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [l42cPhi, RingHom.comp_apply, MvPolynomial.coeff_map]
    change _ = (0 : MvPolynomial (Fin S.m) 𝔽 ⧸ I)
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (MvPolynomial.mem_vanishingIdeal_iff.mpr ?_)
    intro x hx
    have hmap : MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
        (l42cSubst S ν l Ψ) = 0 := by
      apply MvPolynomial.funext
      intro f
      rw [MvPolynomial.eval_map, map_zero]
      have := h (fun j l' => f (j, l')) x hx
      rw [← l42cSubst_eval] at this
      exact this
    have : (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
        (l42cSubst S ν l Ψ)).coeff α = 0 := by rw [hmap]; rfl
    rw [MvPolynomial.coeff_map] at this
    exact this
  · intro h Λ x hx
    rw [← l42cSubst_eval]
    have hc : ∀ α, (l42cSubst S ν l Ψ).coeff α ∈ I := by
      intro α
      have : (l42cPhi S V ν l Ψ).coeff α = 0 := by rw [h]; rfl
      rw [l42cPhi, RingHom.comp_apply, MvPolynomial.coeff_map] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [MvPolynomial.eval₂_eq]
    refine Finset.sum_eq_zero fun α _ => ?_
    have := (MvPolynomial.mem_vanishingIdeal_iff.mp (hc α)) x hx
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    rw [this, zero_mul]

/-- The universal relations among `(δ, λ, s_l)` on `V` form a prime ideal. -/
private theorem l42c_ker_ideal (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (l : Fin (S.m - (S.h + 1))) :
    ∃ 𝔞 : Ideal (MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), 𝔞.IsPrime ∧
      ∀ Ψ, Ψ ∈ 𝔞 ↔ l42cKer S V ν l Ψ := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  refine ⟨RingHom.ker (l42cPhi S V ν l), RingHom.ker_isPrime _, fun Ψ => ?_⟩
  rw [RingHom.mem_ker, l42c_ker_iff]

/-- The images of `δ, λ` (left) and of the generic matrix entries (right) in `A[Λ]`. -/
noncomputable def l42cW (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) :
    Fin (S.h + 1 + ν) ⊕ (Fin ν × Fin (S.m - (S.h + 1))) → l42cB S V ν :=
  Sum.elim (Fin.append (fun i => MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.mark i))))
    (fun j => ∑ l', MvPolynomial.X (j, l') *
      MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l')))))
    (fun il => MvPolynomial.X il)

private lemma l42cPhi_rename (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Q : MvPolynomial (Fin (S.h + 1 + ν)) (L42Lam S ν)) :
    l42cPhi S V ν l (MvPolynomial.rename Fin.castSucc Q) =
      MvPolynomial.aeval (l42cW S V ν)
        ((MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν)) _).symm Q) := by
  obtain ⟨Q, rfl⟩ := (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
    (Fin ν × Fin (S.m - (S.h + 1)))).surjective Q
  rw [AlgEquiv.symm_apply_apply]
  change ((l42cPhi S V ν l).comp ((MvPolynomial.rename Fin.castSucc).toRingHom.comp
    (MvPolynomial.sumAlgEquiv 𝔽 _ _).toRingEquiv.toRingHom)) Q =
    (MvPolynomial.aeval (l42cW S V ν)).toRingHom Q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_C_inl,
      AlgHom.toRingHom_eq_coe, MvPolynomial.rename_C, MvPolynomial.aeval_C, l42cPhi, l42cSubst,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.map_C]
    rfl
  · intro i
    rcases i with i | il
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_X_inl,
        AlgHom.toRingHom_eq_coe, MvPolynomial.rename_X, MvPolynomial.aeval_X, l42cPhi, l42cSubst,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, l42cW, Sum.elim_inl]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [show (Fin.castAdd ν a).castSucc = Fin.castAdd 1 (Fin.castAdd ν a) from rfl,
          Fin.append_left, Fin.append_left, Fin.append_left]
        simp
      · rw [show (Fin.natAdd (S.h + 1) b).castSucc = Fin.castAdd 1 (Fin.natAdd (S.h + 1) b) from rfl,
          Fin.append_left, Fin.append_right, Fin.append_right]
        simp
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, MvPolynomial.sumAlgEquiv_X_inr,
        AlgHom.toRingHom_eq_coe, MvPolynomial.rename_C, MvPolynomial.aeval_X, l42cPhi, l42cSubst,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, l42cW, Sum.elim_inr, MvPolynomial.map_X]


/-- Polynomial form of `l42cPhi`: `T` is the polynomial variable, evaluated at `s_l`. -/
lemma l42cPhi_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ)
    (l : Fin (S.m - (S.h + 1))) (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) :
    l42cPhi S V ν l Ψ = Polynomial.eval₂ (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))
      ((l42cEquivLast _ _ Ψ).map
        (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
          (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom) := by
  let σ : MvPolynomial (Fin (S.h + 1 + ν)) (L42Lam S ν) →+* _ :=
    (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
      (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom
  have hren : ∀ Q, Polynomial.eval₂ (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))
      ((l42cEquivLast _ _ (MvPolynomial.rename Fin.castSucc Q)).map σ) =
      l42cPhi S V ν l (MvPolynomial.rename Fin.castSucc Q) := by
    intro Q
    rw [l42cEquivLast_rename_castSucc, Polynomial.map_C, Polynomial.eval₂_C, l42cPhi_rename]
    rfl
  change l42cPhi S V ν l Ψ = ((Polynomial.eval₂RingHom (MvPolynomial.aeval (l42cW S V ν)).toRingHom
      (MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X (S.nonMarkIdx l))))).comp
      ((Polynomial.mapRingHom σ).comp (l42cEquivLast _ _).toRingEquiv.toRingHom)) Ψ
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 := hren (MvPolynomial.C r)
    rw [MvPolynomial.rename_C] at h1
    exact h1.symm
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_toRingEquiv, l42cEquivLast_X_last, Polynomial.coe_mapRingHom,
        Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      simp only [l42cPhi, l42cSubst, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      rw [show Fin.last (S.h + 1 + ν) = Fin.natAdd (S.h + 1 + ν) (0 : Fin 1) from rfl,
        Fin.append_right, MvPolynomial.map_C]
    · have h1 := hren (MvPolynomial.X i')
      rw [MvPolynomial.rename_X] at h1
      exact h1.symm

/-- `MarkDominant` says the marking coordinates are algebraically independent in `A`. -/
private lemma l42c_mark_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hdom : S.MarkDominant V) :
    AlgebraicIndependent 𝔽 (fun i : Fin (S.h + 1) =>
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
        l42cA S V)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP
  apply hdom P
  intro x hx
  have hmk : MvPolynomial.aeval (fun i : Fin (S.h + 1) =>
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
        l42cA S V)) P =
      Ideal.Quotient.mkₐ 𝔽 (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.rename S.mark P) := by
    rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ 𝔽 (MvPolynomial.vanishingIdeal 𝔽 V)),
      MvPolynomial.aeval_rename]
    rfl
  rw [hmk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    MvPolynomial.mem_vanishingIdeal_iff] at hP
  have := hP x hx
  rwa [MvPolynomial.aeval_rename] at this

/-- The image of a nonzero `λ`-free leading coefficient `cl(δ)` in `A[Λ]` is nonzero. -/
private lemma l42c_phi_lead_ne (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) (hcl : cl ≠ 0) :
    l42cPhi S V ν l (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
      cl) ≠ 0 := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  have heq : l42cPhi S V ν l (MvPolynomial.rename
      (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl) =
      MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 (l42cA S V)))
        (fun i => MvPolynomial.C (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)
          (MvPolynomial.X (S.mark i)))) cl := by
    change ((l42cPhi S V ν l).comp (MvPolynomial.rename
      (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))).toRingHom) cl =
      (MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 (l42cA S V))) _) cl
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, l42cPhi, l42cSubst, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, MvPolynomial.map_map]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, l42cPhi, l42cSubst, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Fin.append_left, MvPolynomial.map_C]
  rw [heq]
  exact l42c_eval_ne_zero _ (l42c_mark_indep S V hdom) cl hcl

open scoped TensorProduct in
/-- Base-change invariance of the dimension of the coordinate ring of a closed set
(copy of `AffinoidCore.l9a_dim_zeroLocus_eq_aux`, not imported here). -/
private lemma l42c_dim_zeroLocus_eq_aux {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    [Algebra F K] {m : ℕ} (I : Ideal (MvPolynomial (Fin m) F)) :
    Var.dim (MvPolynomial.zeroLocus K I) = ringKrullDim (MvPolynomial (Fin m) F ⧸ I) := by
  classical
  let R := MvPolynomial (Fin m) F
  let B := MvPolynomial (Fin m) K
  let φ : R →+* B := MvPolynomial.map (algebraMap F K)
  have hzero : MvPolynomial.zeroLocus K I = MvPolynomial.zeroLocus K (I.map φ) := by
    ext x
    change (∀ p ∈ I, (MvPolynomial.aeval (R := F) x) p = 0) ↔
      (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := K) x) p = 0)
    have hcomap : Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := F) x).toRingHom := by
      ext q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q]
    constructor
    · intro h p hp
      have hI : I ≤ Ideal.comap φ
          (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) := by
        rw [hcomap]
        exact h
      have hle : I.map φ ≤ RingHom.ker
          (MvPolynomial.aeval (R := K) x).toRingHom :=
        (Ideal.map_le_iff_le_comap).mpr hI
      exact hle hp
    · intro h q hq
      have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
      have hz := h (φ q) hmem
      rwa [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q] at hz
  have hrad : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) =
      (I.map φ).radical := by
    rw [hzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) (I := I.map φ)
  let e1 : (R ⧸ I) ⊗[F] K ≃+* (R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K)) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := F) (S := F) (T := K) (A := R) I).toRingEquiv
  let ρ : R ⊗[F] K ≃+* B :=
    (Algebra.TensorProduct.comm F R K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv F K).toRingEquiv
  have hρ : ∀ q : R, ρ (algebraMap R (R ⊗[F] K) q) = φ q := by
    intro q
    change (MvPolynomial.algebraTensorAlgEquiv F K)
      ((Algebra.TensorProduct.comm F R K) (algebraMap R (R ⊗[F] K) q)) = φ q
    have h1 : algebraMap R (R ⊗[F] K) q = q ⊗ₜ[F] (1 : K) := rfl
    rw [h1, Algebra.TensorProduct.comm_tmul]
    rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) F K) ((1 : K) ⊗ₜ[F] q) =
        (1 : K) • MvPolynomial.map (algebraMap F K) q from
      MvPolynomial.algebraTensorAlgEquiv_tmul (R := F) (A := K) (σ := Fin m) (1 : K) q]
    simp [φ]
  have hmap' : ρ.toRingHom.comp (algebraMap R (R ⊗[F] K)) = φ := by
    apply RingHom.ext
    intro q
    exact hρ q
  have hmap : I.map φ = (I.map (algebraMap R (R ⊗[F] K))).map ρ := by
    rw [← hmap']
    exact (Ideal.map_map (algebraMap R (R ⊗[F] K)) ρ.toRingHom).symm
  let e2 : (R ⊗[F] K ⧸ I.map (algebraMap R (R ⊗[F] K))) ≃+* (B ⧸ I.map φ) :=
    Ideal.quotientEquiv (I.map (algebraMap R (R ⊗[F] K))) (I.map φ) ρ hmap
  have hdim : ringKrullDim (B ⧸ I.map φ) = ringKrullDim (R ⧸ I) := by
    calc ringKrullDim (B ⧸ I.map φ)
        = ringKrullDim ((R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K))) :=
          (ringKrullDim_eq_of_ringEquiv e2).symm
      _ = ringKrullDim ((R ⧸ I) ⊗[F] K) :=
          (ringKrullDim_eq_of_ringEquiv e1).symm
      _ = ringKrullDim (K ⊗[F] (R ⧸ I)) :=
          ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm F (R ⧸ I) K).toRingEquiv
      _ = ringKrullDim (R ⧸ I) :=
          TauCeti.ringKrullDim_tensorProduct_field_of_finiteType K (R ⧸ I)
  have hrad_dim : ringKrullDim (B ⧸ (I.map φ).radical) = ringKrullDim (B ⧸ I.map φ) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  unfold Var.dim
  rw [hrad, hrad_dim]
  exact hdim

/-- `trdeg 𝔽 A = dim V` for the `𝔽`-coordinate ring `A` of `V`. -/
theorem l42c_trdeg_A (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) :
    Algebra.trdeg 𝔽 (l42cA S V) = (S.h + 1 + ν : ℕ) := by
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  have hVeq : MvPolynomial.zeroLocus M (MvPolynomial.vanishingIdeal 𝔽 V) = V := by
    obtain ⟨J, hJ⟩ := hV.1
    apply Set.Subset.antisymm
    · rw [hJ]
      intro x hx p hp
      apply hx
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      exact hy p hp
    · intro x hx p hp
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hp) x hx
  have hdimA : ringKrullDim (l42cA S V) = (S.h + 1 + ν : ℕ) := by
    rw [← hdim, ← hVeq, l42c_dim_zeroLocus_eq_aux, hVeq]
  exact (Var.ringKrullDim_eq_trdeg_of_fg (F := 𝔽) _).mp hdimA

/-- `δ, λ, Λ` are algebraically independent over `𝔽` in `A[Λ]` once every coordinate satisfies a
universal relation (transcendence degree count). -/
private theorem l42c_W_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (hall : ∀ l' : Fin (S.m - (S.h + 1)), ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l' Ψ cl) :
    AlgebraicIndependent 𝔽 (l42cW S V ν) := by
  classical
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  let I := MvPolynomial.vanishingIdeal 𝔽 V
  refine l42c_indep_of_rel (𝔽 := 𝔽) (A := l42cA S V) (m := S.m) (n := S.h + 1 + ν)
    (fun j => Ideal.Quotient.mk I (MvPolynomial.X j)) ?_ (l42c_trdeg_A S V hV ν hdim) ?_
    (l42cW S V ν) (fun il => ⟨Sum.inr il, rfl⟩) ?_
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨p, ?_⟩
    have := DFunLike.congr_fun (MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ 𝔽 I)) p
    exact this.symm
  · simp [Fintype.card_sum, Fintype.card_prod]
  · intro j
    by_cases hj : (j : ℕ) < S.h + 1
    · refine ⟨Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inl (Fin.castAdd ν ⟨j, hj⟩))), ?_, ?_⟩
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _
      · have hm : S.mark ⟨j, hj⟩ = j := Fin.ext rfl
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, l42cW,
          Sum.elim_inl, Fin.append_left, hm]
        exact sub_self _
    · let l' : Fin (S.m - (S.h + 1)) := ⟨(j : ℕ) - (S.h + 1), by have := j.isLt; omega⟩
      have hjl : S.nonMarkIdx l' = j := by
        apply Fin.ext; simp [l', FrobSystem.nonMarkIdx]; omega
      obtain ⟨Ψ, cl, hcl, ⟨d, R, hd, hΨ, hR⟩, hvan⟩ := hall l'
      have hφ : l42cPhi S V ν l' Ψ = 0 := (l42c_ker_iff S V ν l' Ψ).mp hvan
      rw [l42cPhi_eq] at hφ
      refine ⟨(l42cEquivLast _ _ Ψ).map (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
          (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom, ?_, ?_⟩
      swap
      · rw [← hjl]; exact hφ
      · -- the coefficient at `d` is the image of `cl(δ)`, which is nonzero
        intro h0
        set e := l42cEquivLast (L42Lam S ν) (S.h + 1 + ν)
        have hcoeff : (e Ψ).coeff d = MvPolynomial.rename (Fin.castAdd ν) cl := by
          have hre : (e R).natDegree < d := by
            rw [l42cEquivLast_natDegree, MvPolynomial.degreeOf_lt_iff hd]; exact hR
          rw [hΨ, map_add, map_mul, map_pow, show (fun i : Fin (S.h + 1) =>
              Fin.castAdd 1 (Fin.castAdd ν i)) = Fin.castSucc ∘ Fin.castAdd ν from rfl,
            ← MvPolynomial.rename_rename, l42cEquivLast_rename_castSucc, l42cEquivLast_X_last,
            Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
            Polynomial.coeff_eq_zero_of_natDegree_lt hre, add_zero]
        have h1 := congrArg (fun p : Polynomial (l42cB S V ν) => p.coeff d) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
        rw [hcoeff] at h1
        apply l42c_phi_lead_ne S V hV hdom ν l' cl hcl
        rw [show (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) =
            Fin.castSucc ∘ Fin.castAdd ν from rfl, ← MvPolynomial.rename_rename, l42cPhi_rename]
        exact h1

/-- L4-2c helper A3 (independence of `δ, λ`). If every coordinate has a universal relation
(`l42cRel`, i.e. `x` is integral over `𝔽(Λ)[δ,λ]` up to a `δ`-denominator), then no nonzero
`T`-free polynomial lies in `𝔞`: `(δ, λ)` are algebraically independent over `𝔽(Λ)` on `V`, because
`trdeg 𝔽(Λ)(V) = dim V = h+1+ν` (`ringKrullDim_eq_trdeg_of_fg`, flat base change to `𝔽(Λ)`). -/
private theorem l42c_ker_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (hall : ∀ l' : Fin (S.m - (S.h + 1)), ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l' Ψ cl)
    (l : Fin (S.m - (S.h + 1)))
    (Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) (hQ : Q ≠ 0)
    (hQT : ∀ μ ∈ Q.support, μ (Fin.last (S.h + 1 + ν)) = 0) : ¬ l42cKer S V ν l Q := by
  classical
  intro hK
  rw [l42c_ker_iff] at hK
  have hvars : (↑Q.vars : Set (Fin (S.h + 1 + ν + 1))) ⊆ Set.range Fin.castSucc := by
    intro j hj
    refine Fin.lastCases (fun hj => ?_) (fun i _ => ⟨i, rfl⟩) j hj
    exfalso
    have h1 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
    have h2 : MvPolynomial.degreeOf (Fin.last (S.h + 1 + ν)) Q < 1 := by
      rw [MvPolynomial.degreeOf_lt_iff one_pos]
      intro μ hμ; rw [hQT μ hμ]; exact one_pos
    omega
  obtain ⟨Q', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range Q Fin.castSucc
    (Fin.castSucc_injective _) hvars
  rw [l42cPhi_rename] at hK
  have hind := l42c_W_indep S V hV hdom ν hdim hall
  have h0 := (algebraicIndependent_iff_injective_aeval.mp hind) (hK.trans (map_zero _).symm)
  have h1 := (MvPolynomial.sumAlgEquiv 𝔽 _ _).symm.injective (h0.trans (map_zero _).symm)
  exact hQ (by rw [h1, map_zero])

/-- L4-2c helper A4 (Gauss/minimal polynomial reduction; pure algebra). Given `δ, λ` independent
(helper A3's conclusion), a universal relation `(Ψ₀, cl₀)` with `λ`-free leading coefficient and any
nonzero `Ψ₁ ∈ 𝔞`, there is a universal relation `(Ψ, cl)` with `Ψ.totalDegree ≤ Ψ₁.totalDegree`.
Proof: `𝔞` is prime (`V` irreducible over `𝔽`) and `𝔞 ∩ 𝔽(Λ)[δ,λ] = 0`, so over
`K' = 𝔽(Λ)(δ,λ)` the ideal `𝔞 K'[T]` is generated by the minimal polynomial `μ` of `T`; let `P` be
its primitive part in the UFD `𝔽(Λ)[δ,λ][T]` (Gauss). Then `P ∣ Ψ₁` and `P ∣ Ψ₀`, so
`deg P ≤ deg Ψ₁`, `lc_T(P) ∣ cl₀` is `λ`-free, and `P` times a common denominator in `𝔽[Λ]` is `Ψ`. -/
private theorem l42c_ker_reduce (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (ν : ℕ) (l : Fin (S.m - (S.h + 1)))
    (hindep : ∀ Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν), Q ≠ 0 →
      (∀ μ ∈ Q.support, μ (Fin.last (S.h + 1 + ν)) = 0) → ¬ l42cKer S V ν l Q)
    (Ψ₀ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl₀ : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)) (h0 : l42cRel S V ν l Ψ₀ cl₀)
    (Ψ₁ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)) (h1ne : Ψ₁ ≠ 0)
    (h1 : l42cKer S V ν l Ψ₁) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      l42cRel S V ν l Ψ cl ∧ Ψ.totalDegree ≤ Ψ₁.totalDegree := by
  classical
  obtain ⟨𝔞, h𝔞, hmem⟩ := l42c_ker_ideal S V hV ν l
  obtain ⟨hcl0, ⟨d₀, R₀, hd₀, hΨ₀, hR₀⟩, hvan0⟩ := h0
  obtain ⟨Ψ, hΨ𝔞, cl, hcl, hshape, hdeg⟩ := l42c_reduce_core (k := S.h + 1) (ν := ν) 𝔞 h𝔞
    (fun Q hQ hQT => by
      by_contra hne
      exact hindep Q hne hQT ((hmem Q).mp hQ))
    Ψ₀ ((hmem _).mpr hvan0) cl₀ hcl0 d₀ R₀ hd₀ hΨ₀ hR₀ Ψ₁ ((hmem _).mpr h1) h1ne
  exact ⟨Ψ, cl, ⟨hcl, hshape, (hmem Ψ).mp hΨ𝔞⟩, hdeg⟩

/-- Every coordinate index is a marking or a non-marking index. -/
private lemma l42c_mark_or_nonMark (S : FrobSystem 𝔽) (i : Fin S.m) :
    (∃ j, S.mark j = i) ∨ ∃ l', S.nonMarkIdx l' = i := by
  by_cases hi : (i : ℕ) < S.h + 1
  · exact Or.inl ⟨⟨i, hi⟩, Fin.ext (by simp [FrobSystem.mark])⟩
  · refine Or.inr ⟨⟨(i : ℕ) - (S.h + 1), by have := i.2; omega⟩, Fin.ext ?_⟩
    simp [FrobSystem.nonMarkIdx]
    omega

/-- The `𝔽`-coordinate ring of `V` is generated by the marking and non-marking coordinates. -/
private lemma l42c_gen (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Algebra.adjoin 𝔽 (Set.range (fun i : Fin (S.h + 1) =>
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
          l42cA S V)) ∪
      Set.range (fun l' : Fin (S.m - (S.h + 1)) =>
        (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.nonMarkIdx l')) :
          l42cA S V))) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    rcases l42c_mark_or_nonMark S i with ⟨j, rfl⟩ | ⟨l', rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨l', rfl⟩

/-- The evaluation of `l42cPhi_eq` is the evaluation `chiA` of `NoetherTransport`. -/
private lemma l42c_chiA_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (ν : ℕ) :
    (MvPolynomial.aeval (l42cW S V ν)).toRingHom.comp
      (MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1 + ν))
        (Fin ν × Fin (S.m - (S.h + 1)))).symm.toAlgHom.toRingHom =
      NoetherTransport.chiA (ν := ν)
        (fun i : Fin (S.h + 1) =>
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V) (MvPolynomial.X (S.mark i)) :
            l42cA S V))
        (fun l' : Fin (S.m - (S.h + 1)) =>
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal 𝔽 V)
            (MvPolynomial.X (S.nonMarkIdx l')) : l42cA S V)) := by
  apply MvPolynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp [NoetherTransport.chiA]
    · intro il
      simp [NoetherTransport.chiA, l42cW]
  · intro i
    change MvPolynomial.aeval (l42cW S V ν)
      ((MvPolynomial.sumAlgEquiv 𝔽 _ _).symm (MvPolynomial.X i)) = _
    rw [MvPolynomial.sumAlgEquiv_symm_X, MvPolynomial.aeval_X]
    simp [NoetherTransport.chiA, l42cW]

/-- L4-2c helper A1 (generic Noether position, no degree bound; this is the old
`l42c_generic_finite`). Every non-marking coordinate satisfies a universal relation of the shape of
`l42cRel`.  Proof: `NoetherTransport.exists_relation` (which applies
`GenericNoether.exists_universal_relation_of_generic_finite` to `K = 𝔽(δ)` and the localization
`B` of the coordinate ring at `𝔽[δ] ∖ 0`, a domain of Krull dimension `ν` by `l42c_trdeg_A`, and
clears the `𝔽[δ]`-denominators), then `l42cPhi_eq` and `l42c_ker_iff`. -/
private theorem l42c_universal_unbounded (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (ν : ℕ)
    (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (l : Fin (S.m - (S.h + 1))) :
    ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)), l42cRel S V ν l Ψ cl := by
  classical
  haveI : (MvPolynomial.vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  obtain ⟨cl, hcl, D, P, hD, hPD, hPhigh, hPev⟩ :=
    NoetherTransport.exists_relation (𝔽 := 𝔽) (A := l42cA S V) (k := S.h + 1) (ν := ν)
      (Nat.succ_pos _) _ (l42c_mark_indep S V hdom) _ (l42c_gen S V)
      (l42c_trdeg_A S V hV ν hdim) l
  set e := l42cEquivLast (L42Lam S ν) (S.h + 1 + ν) with he
  have hren : ∀ c : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν),
      MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) c =
        MvPolynomial.rename Fin.castSucc (MvPolynomial.rename (Fin.castAdd ν) c) := by
    intro c; rw [MvPolynomial.rename_rename]; rfl
  have hsymmC : ∀ c, e.symm (Polynomial.C c) = MvPolynomial.rename Fin.castSucc c := by
    intro c; rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_rename_castSucc]
  have hsymmX : e.symm Polynomial.X = MvPolynomial.X (Fin.last (S.h + 1 + ν)) := by
    rw [AlgEquiv.symm_apply_eq, he, l42cEquivLast_X_last]
  have hsupp : ∀ (Q : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν)), ∀ μ ∈ Q.support,
      μ (Fin.last (S.h + 1 + ν)) ≤ (e Q).natDegree := by
    intro Q μ hμ
    rw [he, l42cEquivLast_natDegree]
    exact MvPolynomial.monomial_le_degreeOf _ hμ
  have hcl' : MvPolynomial.rename (Fin.castAdd ν) cl ≠ 0 := by
    intro h0; apply hcl
    exact MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _) (h0.trans (map_zero _).symm)
  have hdeg : P.natDegree = D := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact hPhigh j (by exact_mod_cast hj)
    · rw [hPD]; exact hcl'
  have hlead : P.leadingCoeff = MvPolynomial.rename (Fin.castAdd ν) cl := by
    rw [Polynomial.leadingCoeff, hdeg, hPD]
  refine ⟨e.symm P, cl, hcl, ⟨P.natDegree, e.symm P.eraseLead, by omega, ?_, ?_⟩, ?_⟩
  · conv_lhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow P]
    rw [map_add, map_mul, map_pow, hsymmC, hsymmX, hlead, hren, add_comm (e.symm P.eraseLead)]
  · intro μ hμ
    have h1 := hsupp _ μ hμ
    rw [AlgEquiv.apply_symm_apply] at h1
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with h | h
    · omega
    · rw [h, map_zero] at hμ; simp at hμ
  · refine (l42c_ker_iff S V ν l _).mpr ?_
    rw [l42cPhi_eq, AlgEquiv.apply_symm_apply, Polynomial.eval₂_map, l42c_chiA_eq]
    exact hPev

/-- L4-2c helper A (effective Noether position, degree in the `(δ, λ, T)` variables only).
The universal relation of `l42c_universal` can be chosen with total degree (in `δ, λ, T`, with
coefficients in `𝔽[Λ]`) at most `l42cBound S Δ c`; no bound on the `Λ`-degrees is claimed.
Suggested proof (see the proof sketch in the commit message / board): (i) pigeonhole with
`Var.HF_le` (`HF_V(E) ≤ 2^m (max 1 Δ)^m (E+1)^{h+1+ν}`) gives a nonzero element `Ψ₁` of the kernel
of `𝔽(Λ)[δ,λ,T]_{≤E} → 𝔽(Λ)[V]` once `E ≳ Δ^m`; (ii) the relation ideal `𝔭` of
`(δ, λ, T)` in `𝔽[Λ][V]` is a height-one prime of a UFD, hence principal `(P)`; `Ψ₁ ∈ 𝔭` so
`deg P ≤ E`; (iii) `GenericNoether.exists_universal_relation_of_generic_finite` (with
`K = 𝔽(δ)`) gives a relation with leading coefficient `cl₀(δ, Λ)` free of `λ`, and `P ∣` it
forces the `T`-leading coefficient of `P` to be free of `λ`. -/
private theorem l42c_relation_bounded (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
        (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
        l42cRel S V ν l Ψ cl ∧ Ψ.totalDegree ≤ l42cBound S Δ c := by
  obtain ⟨c, hc, hsmall⟩ := l42c_ker_small (M := M) S
  refine ⟨c, hc, ?_⟩
  intro V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ₁, h1ne, h1, h1deg⟩ := hsmall V hV Δ ν hdeg hdim l
  have hall := fun l' => l42c_universal_unbounded (M := M) S V hV hdom ν hdim l'
  obtain ⟨Ψ₀, cl₀, h0⟩ := hall l
  have hindep := fun Q hQ hQT => l42c_ker_indep (M := M) S V hV hdom ν hdim hall l Q hQ hQT
  obtain ⟨Ψ, cl, hrel, hdegΨ⟩ := l42c_ker_reduce (M := M) S V hV ν l hindep Ψ₀ cl₀ h0 Ψ₁ h1ne h1
  exact ⟨Ψ, cl, hrel, hdegΨ.trans h1deg⟩

/-- The embedding of the `δ` variables into the `(δ, λ, T)` variables is injective. -/
private lemma l42c_emb_injective (h ν : ℕ) :
    Function.Injective
      (fun i : Fin (h + 1) => (Fin.castAdd 1 (Fin.castAdd ν i) : Fin (h + 1 + ν + 1))) := by
  intro a b hab
  simpa [Fin.ext_iff] using hab

/-- A `λ`-free column is the monomial `δ^{δpart} T^{f_T}`. -/
private lemma l42cMon_split (S : FrobSystem 𝔽) (ν B : ℕ) (f : L42Col S ν B)
    (hf : l42cLamFree S ν B f) :
    l42cMon f = Finsupp.mapDomain (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
        (l42cDelta S ν B f) +
      Finsupp.single (Fin.last (S.h + 1 + ν)) (f (Fin.last (S.h + 1 + ν)) : ℕ) := by
  ext i
  rw [Finsupp.add_apply, l42cMon_apply]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same, zero_add]
    rintro ⟨k, hk⟩
    simp [Fin.ext_iff] at hk
    omega
  · refine Fin.addCases (fun k => ?_) (fun j => ?_) i'
    · have hk : (Fin.castSucc (Fin.castAdd ν k) : Fin (S.h + 1 + ν + 1)) =
          (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) k := rfl
      rw [hk, Finsupp.mapDomain_apply_of_injective (l42c_emb_injective _ _),
        Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      simp [l42cDelta]
    · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      · rw [add_zero]
        exact hf j
      · rintro ⟨k, hk⟩
        simp [Fin.ext_iff] at hk
        omega

/-- L4-2c helper B4 (coefficients of a shaped relation). If `Ψ = rename cl * T^d + R` with
`T`-degree of `R` below `d` and `Ψ.totalDegree ≤ B`, then: (i) the coefficient of every column not
admissible for `d` vanishes; (ii) on `λ`-free columns with `T`-exponent `d`, the coefficient is
`cl.coeff` of the `δ`-part; (iii) each nonzero coefficient of `cl` is realised by such a column.
Sorried; statement-first. -/
private lemma l42c_shape_coeff (S : FrobSystem 𝔽) (ν B d : ℕ)
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν))
    (R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
    (hΨ : Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl *
      MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R)
    (hR : ∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d) (hdeg : Ψ.totalDegree ≤ B) :
    (∀ f : L42Col S ν B, ¬ l42cAllowed S ν B d f → Ψ.coeff (l42cMon f) = 0) ∧
    (∀ f : L42Col S ν B, l42cLamFree S ν B f → (f (Fin.last (S.h + 1 + ν)) : ℕ) = d →
      Ψ.coeff (l42cMon f) = cl.coeff (l42cDelta S ν B f)) ∧
    (∀ α : Fin (S.h + 1) →₀ ℕ, cl.coeff α ≠ 0 → ∃ f : L42Col S ν B,
      l42cAllowed S ν B d f ∧ l42cLamFree S ν B f ∧
      (f (Fin.last (S.h + 1 + ν)) : ℕ) = d ∧ l42cDelta S ν B f = α) := by
  classical
  set emb : Fin (S.h + 1) → Fin (S.h + 1 + ν + 1) :=
    fun i => Fin.castAdd 1 (Fin.castAdd ν i) with hemb
  set T : Fin (S.h + 1 + ν + 1) := Fin.last (S.h + 1 + ν) with hTdef
  have hinj : Function.Injective emb := l42c_emb_injective _ _
  have hcoeff : ∀ μ : Fin (S.h + 1 + ν + 1) →₀ ℕ, d ≤ μ T →
      Ψ.coeff μ = (MvPolynomial.rename emb cl).coeff (μ - Finsupp.single T d) := by
    intro μ hμ
    have hRμ : R.coeff μ = 0 := by
      by_contra h
      exact absurd (hR μ (MvPolynomial.mem_support_iff.mpr h)) (not_lt.mpr hμ)
    rw [hΨ, MvPolynomial.coeff_add, hRμ, add_zero, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_mul_monomial', if_pos (Finsupp.single_le_iff.mpr hμ), mul_one]
  have hTnot : T ∉ Set.range emb := by
    rintro ⟨k, hk⟩
    simp [emb, T, Fin.ext_iff] at hk
    omega
  have hLnot : ∀ j : Fin ν, Fin.castAdd 1 (Fin.natAdd (S.h + 1) j) ∉ Set.range emb := by
    rintro j ⟨k, hk⟩
    simp [emb, Fin.ext_iff] at hk
    omega
  have hsplit : ∀ f : L42Col S ν B, l42cLamFree S ν B f → (f T : ℕ) = d →
      l42cMon f - Finsupp.single T d = Finsupp.mapDomain emb (l42cDelta S ν B f) := by
    intro f hf hd
    rw [l42cMon_split S ν B f hf, ← hTdef, hd, add_tsub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    by_cases hB : (∑ i, (f i : ℕ)) ≤ B
    · have hdT : d ≤ (f T : ℕ) := by
        by_contra h
        exact hf ⟨hB, Or.inl (not_le.mp h)⟩
      rw [hcoeff _ (by rw [l42cMon_apply]; exact hdT)]
      apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      exfalso
      rcases lt_or_eq_of_le hdT with hlt | heq
      · have h1 := congrArg (fun μ => μ T) hu
        simp only [Finsupp.mapDomain_of_notMem_range u T hTnot, Finsupp.tsub_apply,
          Finsupp.single_eq_same, l42cMon_apply] at h1
        omega
      · have hnl : ¬ l42cLamFree S ν B f := fun hl => hf ⟨hB, Or.inr ⟨heq.symm, hl⟩⟩
        simp only [l42cLamFree, not_forall] at hnl
        obtain ⟨j, hj⟩ := hnl
        have h1 := congrArg (fun μ => μ (Fin.castAdd 1 (Fin.natAdd (S.h + 1) j))) hu
        simp only [Finsupp.mapDomain_of_notMem_range u _ (hLnot j), Finsupp.tsub_apply,
          l42cMon_apply] at h1
        rw [Finsupp.single_eq_of_ne (by simp [T, Fin.ext_iff]; omega)] at h1
        omega
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have := l42cMon_sum f
      simp only [Finsupp.sum] at this
      rw [this]
      omega
  · intro f hf hd
    rw [hcoeff _ (by rw [l42cMon_apply, hd]), hsplit f hf hd,
      MvPolynomial.coeff_rename_mapDomain _ hinj]
  · intro α hα
    set μ : Fin (S.h + 1 + ν + 1) →₀ ℕ := Finsupp.mapDomain emb α + Finsupp.single T d with hμ
    have hμT : μ T = d := by
      simp [μ, Finsupp.mapDomain_of_notMem_range α T hTnot]
    have hμc : Ψ.coeff μ = cl.coeff α := by
      rw [hcoeff μ hμT.ge, hμ, add_tsub_cancel_right, MvPolynomial.coeff_rename_mapDomain _ hinj]
    have hmem : μ ∈ Ψ.support := MvPolynomial.mem_support_iff.mpr (by rw [hμc]; exact hα)
    have hμB : ∑ i, μ i ≤ B := by
      rw [← l42c_finsupp_sum_eq]
      exact (MvPolynomial.le_totalDegree hmem).trans hdeg
    have hle : ∀ i, μ i ≤ B := fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hμB
    refine ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (hle i)⟩, ?_, ?_, ?_, ?_⟩
    · refine ⟨hμB, Or.inr ⟨hμT, ?_⟩⟩
      intro j
      have hj2 := j.2
      simp [μ, Finsupp.mapDomain_of_notMem_range α _ (hLnot j), T, Fin.ext_iff,
        Finsupp.single_apply] <;> omega
    · intro j
      have hj2 := j.2
      simp [μ, Finsupp.mapDomain_of_notMem_range α _ (hLnot j), T, Fin.ext_iff,
        Finsupp.single_apply] <;> omega
    · exact hμT
    · ext k
      have hk : (Fin.castAdd 1 (Fin.castAdd ν k) : Fin (S.h + 1 + ν + 1)) = emb k := rfl
      simp only [l42cDelta, Finsupp.coe_equivFunOnFinite_symm]
      rw [hk, hμ, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinj,
        Finsupp.single_eq_of_ne (by simp [emb, T, Fin.ext_iff]; omega), add_zero]

/-- L4-2c helper B5 (rebuilding a relation from admissible coefficients). Given coefficients
`v` supported on the columns admissible for `d`, with `(v f).totalDegree ≤ D`, the polynomial
`Ψ' = ∑ f, monomial (l42cMon f) (v f)` has the shape `rename cl' * T^d + R'` with `cl'` the
`λ`-free part, `Ψ'.totalDegree ≤ B`, `Ψ'.coeff (l42cMon f) = v f`, the coefficients of `cl'` have
total degree `≤ D`, and `cl'.coeff (l42cDelta f) = v f` on `λ`-free columns with `T`-exponent `d`.
Sorried; statement-first. -/
private lemma l42c_build (S : FrobSystem 𝔽) (ν B d D : ℕ) (v : L42Col S ν B → L42Lam S ν)
    (hv : ∀ f, ¬ l42cAllowed S ν B d f → v f = 0) (hvD : ∀ f, (v f).totalDegree ≤ D) :
    ∃ (Ψ' : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl' : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      (∀ f, Ψ'.coeff (l42cMon f) = v f) ∧
      (∃ R : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν),
        Ψ' = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) cl' *
          MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
        (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
      Ψ'.totalDegree ≤ B ∧
      (∀ β, (cl'.coeff β).totalDegree ≤ D) ∧
      (∀ f, l42cLamFree S ν B f → (f (Fin.last (S.h + 1 + ν)) : ℕ) = d →
        cl'.coeff (l42cDelta S ν B f) = v f) := by
  classical
  set emb : Fin (S.h + 1) → Fin (S.h + 1 + ν + 1) :=
    fun i => Fin.castAdd 1 (Fin.castAdd ν i) with hemb
  set T : Fin (S.h + 1 + ν + 1) := Fin.last (S.h + 1 + ν) with hTdef
  set G : Finset (L42Col S ν B) :=
    Finset.univ.filter (fun f => l42cLamFree S ν B f ∧ (f T : ℕ) = d) with hG
  set L : Finset (L42Col S ν B) := Finset.univ.filter (fun f => (f T : ℕ) < d) with hL
  have hmonInj : Function.Injective (fun f : L42Col S ν B => l42cMon f) := by
    intro f g h
    funext i
    apply Fin.ext
    have := congrArg (fun μ => μ i) h
    simpa [l42cMon_apply] using this
  have hδinj : ∀ f ∈ G, ∀ g ∈ G, l42cDelta S ν B f = l42cDelta S ν B g → f = g := by
    intro f hf g hg hfg
    obtain ⟨hfl, hfd⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hgl, hgd⟩ := (Finset.mem_filter.mp hg).2
    apply hmonInj
    show l42cMon f = l42cMon g
    rw [l42cMon_split S ν B f hfl, l42cMon_split S ν B g hgl, ← hTdef, hfd, hgd, hfg]
  refine ⟨∑ f, MvPolynomial.monomial (l42cMon f) (v f),
    ∑ f ∈ G, MvPolynomial.monomial (l42cDelta S ν B f) (v f), ?_,
    ⟨∑ f ∈ L, MvPolynomial.monomial (l42cMon f) (v f), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g) (fun f _ hfg => if_neg
      (fun h => hfg (hmonInj h))), if_pos rfl]
  · have hG' : ∑ f ∈ Finset.univ.filter (fun f => ¬ (f T : ℕ) < d),
          MvPolynomial.monomial (l42cMon f) (v f) =
        ∑ f ∈ G, MvPolynomial.monomial (l42cMon f) (v f) := by
      rw [Finset.sum_filter, hG, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hvf : v f = 0
      · simp [hvf]
      have ha : l42cAllowed S ν B d f := by
        by_contra h
        exact hvf (hv f h)
      by_cases hlt : (f T : ℕ) < d
      · rw [if_neg (not_not.mpr hlt), if_neg (fun h => by omega)]
      · rcases ha.2 with h | h
        · exact absurd h hlt
        · rw [if_pos hlt, if_pos ⟨h.2, h.1⟩]
    have hren : MvPolynomial.rename emb (∑ f ∈ G, MvPolynomial.monomial (l42cDelta S ν B f) (v f)) *
        MvPolynomial.X T ^ d = ∑ f ∈ G, MvPolynomial.monomial (l42cMon f) (v f) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      obtain ⟨hfl, hfd⟩ := (Finset.mem_filter.mp hf).2
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one, l42cMon_split S ν B f hfl, ← hTdef, hfd]
    rw [hren, ← hG', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f => (f T : ℕ) < d)]
    exact add_comm _ _
  · intro μ hμ
    obtain ⟨f, hfL, hμf⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμf), l42cMon_apply]
    exact (Finset.mem_filter.mp hfL).2
  · refine MvPolynomial.totalDegree_finsetSum_le fun f _ => ?_
    by_cases hvf : v f = 0
    · simp [hvf]
    rw [MvPolynomial.totalDegree_monomial _ hvf, l42cMon_sum]
    by_contra h
    exact hvf (hv f (fun ha => h ha.1))
  · intro β
    rw [MvPolynomial.coeff_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun f _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hvD f
    · simp
  · intro g hgl hgd
    have hgG : g ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl, hgd⟩
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem g hgG (fun f hf hfg => if_neg
      (fun h => hfg (hδinj f hf g hgG h))), if_pos rfl]

/-- L4-2c helper B (Cramer degree reduction). A universal relation `Ψ` of `(δ,λ,T)`-degree `≤ B`
(any `Λ`-degrees) yields another one whose leading coefficient `cl'` has `Λ`-degree at most
`(max 1 Δ * (B+1) * (m+1))^c`, `c` depending only on `S`. Proof: the monomials `δ^α λ^β T^k`
(`k < d`, plus `δ^α T^d`), `|α|+|β|+k ≤ B`, map to `𝔽[Λ] ⊗ 𝔽[x]_{≤B}/I(V)_{≤B}` (a free module of
rank `r = HF_V(B) ≤ 2^m (max 1 Δ)^m (B+1)^{h+1+ν}`, `Var.HF_le`), with matrix entries of
`Λ`-degree `≤ B`; the coefficient vector of `Ψ` is a kernel vector with nonzero `cl` entry `j`;
choose a maximal nonzero minor avoiding column `j` (`exists_nonzero_maximal_minor` over
`Frac 𝔽[Λ]`) and apply `exists_cramer_kernel` (Hermann.lean): degrees `≤ rank * B ≤ r * B`. -/
private theorem l42c_cramer (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))) (B : ℕ)
      (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
      (cl : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
      l42cRel S V ν l Ψ cl → Ψ.totalDegree ≤ B →
      ∃ (Ψ' : MvPolynomial (Fin (S.h + 1 + ν + 1)) (L42Lam S ν))
        (cl' : MvPolynomial (Fin (S.h + 1)) (L42Lam S ν)),
        l42cRel S V ν l Ψ' cl' ∧
        ∀ μ, (cl'.coeff μ).totalDegree ≤ (max 1 Δ * (B + 1) * (S.m + 1)) ^ c := by
  refine ⟨3 * S.m + 1, by omega, ?_⟩
  intro V hV Δ ν hdeg hdim l B Ψ cl hrel hΨB
  obtain ⟨hne, ⟨d, R, hd, hΨ, hR⟩, hvan⟩ := hrel
  obtain ⟨A, hAdeg, hAiff⟩ := l42c_matrix S hV ν B l
  obtain ⟨hshape0, hshape1, hshape2⟩ := l42c_shape_coeff S ν B d Ψ cl R hΨ hR hΨB
  obtain ⟨α0, hα0⟩ : ∃ α, cl.coeff α ≠ 0 := MvPolynomial.ne_zero_iff.mp hne
  obtain ⟨j, hjA, hjL, hjd, hjα⟩ := hshape2 α0 hα0
  classical
  set S0 : Finset (L42Col S ν B) := Finset.univ.filter (fun f => l42cAllowed S ν B d f) with hS0
  have hjS0 : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
  have hvj : (fun f => Ψ.coeff (l42cMon f)) j ≠ 0 := by
    show Ψ.coeff (l42cMon j) ≠ 0
    rw [hshape1 j hjL hjd, hjα]
    exact hα0
  have hv0 : A.mulVec (fun f => Ψ.coeff (l42cMon f)) = 0 := (hAiff Ψ hΨB).mp hvan
  have hsupp : ∀ f, f ∉ S0 → (fun f => Ψ.coeff (l42cMon f)) f = 0 := by
    intro f hf
    apply hshape0 f
    intro hA'
    exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'⟩)
  obtain ⟨v, hAv, hvS0, hvj', hvdeg⟩ := l42c_linalg A hAdeg S0 _ hv0 hsupp j hjS0 hvj
  have hvA : ∀ f, ¬ l42cAllowed S ν B d f → v f = 0 := fun f hf =>
    hvS0 f (fun hmem => hf (Finset.mem_filter.mp hmem).2)
  obtain ⟨Ψ', cl', hcoeff, ⟨R', hΨ', hR'⟩, hdegΨ', hcldeg, hcl'val⟩ :=
    l42c_build S ν B d (Var.HF 𝔽 V B * B) v hvA hvdeg
  have hcl'ne : cl' ≠ 0 := by
    intro h0
    apply hvj'
    rw [← hcl'val j hjL hjd, h0]
    simp
  have hvan' : A.mulVec (fun f => Ψ'.coeff (l42cMon f)) = 0 := by
    have hfun : (fun f => Ψ'.coeff (l42cMon f)) = v := funext hcoeff
    rw [hfun]
    exact hAv
  refine ⟨Ψ', cl', ⟨hcl'ne, ⟨d, R', hd, hΨ', hR'⟩, (hAiff Ψ' hdegΨ').mpr hvan'⟩, ?_⟩
  intro μ
  refine (hcldeg μ).trans ?_
  have hHF := l42c_HF_bound S hV Δ ν hdeg hdim B
  have hnu := l42c_nu_le (M := M) S hdim
  exact (Nat.mul_le_mul_right B hHF).trans (l42c_arith S Δ ν B hnu)

/-- L4-2c helper (universal Noether relation with degree bound; restated 2026-12-23, replaces
`l42c_generic_finite`). Hard core, to be proved from `GenericNoether`
(`exists_universal_relation_of_generic_finite`, generic finiteness over `𝔽(δ)`) together with a
Cramer-rule degree count (an `N × N` linear system over the `s`-monomials of degree `≤ Δ`).
For each non-marking coordinate `l` there is a universal relation `Ψ` over `𝔽[Λ][δ, λ, T]`, monic
up to `cl(δ)` in `T`, with `cl ≠ 0`, `Λ`-degree of every coefficient of `cl` at most
`(max 1 Δ * (m+1))^c`, vanishing on `V` after evaluation at every matrix `Λ` over `M`. -/
theorem l42c_universal (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (l : Fin (S.m - (S.h + 1))),
      ∃ (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽))
        (cl : MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽)),
        cl ≠ 0 ∧ (∀ μ, (cl.coeff μ).totalDegree ≤ l42cBound S Δ c) ∧
        (∃ (d : ℕ) (R : MvPolynomial (Fin (S.h + 1 + ν + 1))
            (MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽)), 0 < d ∧
          Ψ = MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i))
            cl * MvPolynomial.X (Fin.last (S.h + 1 + ν)) ^ d + R ∧
          (∀ μ ∈ R.support, μ (Fin.last (S.h + 1 + ν)) < d)) ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, ∀ x ∈ V,
          eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l))
            (MvPolynomial.map (l42cEv Λ) Ψ) = 0 := by
  
  obtain ⟨c1, hc1, hA⟩ := l42c_relation_bounded (M := M) S
  obtain ⟨c2, hc2, hB⟩ := l42c_cramer (M := M) S
  refine ⟨(c1 + 2) * c2, Nat.mul_pos (by omega) (by omega), ?_⟩
  intro V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ, cl, hrel, hΨdeg⟩ := hA V hV hdom Δ ν hdeg hdim l
  obtain ⟨Ψ', cl', hrel', hcl'⟩ := hB V hV Δ ν hdeg hdim l (l42cBound S Δ c1) Ψ cl hrel hΨdeg
  obtain ⟨hne, hshape, hvan⟩ := hrel'
  refine ⟨Ψ', cl', hne, ?_, hshape, hvan⟩
  intro μ
  refine (hcl' μ).trans ?_
  set a : ℕ := max 1 Δ * (S.m + 1) with ha
  have h2 : 2 ≤ a := by
    have h1 : 1 ≤ max 1 Δ := le_max_left _ _
    have := S.hm
    nlinarith
  have hbase : max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1) ≤ a ^ (c1 + 2) := by
    have hpos : 1 ≤ a ^ c1 := Nat.one_le_pow _ _ (by omega)
    have : max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1) = a * (a ^ c1 + 1) := by
      unfold l42cBound; rw [← ha]; ring
    rw [this, pow_add]
    have h3 : a * (a ^ c1 + 1) ≤ a ^ c1 * (a * a) := by
      nlinarith [Nat.mul_le_mul hpos h2, Nat.mul_le_mul_left a hpos]
    simpa [sq] using h3
  have hfin : (max 1 Δ * (l42cBound S Δ c1 + 1) * (S.m + 1)) ^ c2 ≤ a ^ ((c1 + 2) * c2) := by
    exact (Nat.pow_le_pow_left hbase c2).trans (by rw [pow_mul])
  unfold l42cBound at hfin ⊢
  rw [← ha] at hfin ⊢
  exact hfin

private lemma l42c_clEval_ne {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (hcl : cl ≠ 0) (δ₀ : σ → M)
    (hδ₀ : ∀ P : MvPolynomial σ 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl ≠ 0 := by
  classical
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hcl
  obtain ⟨ν, hν⟩ := MvPolynomial.ne_zero_iff.mp hμ
  set Q : MvPolynomial σ 𝔽 := ∑ m ∈ cl.support, monomial m ((cl.coeff m).coeff ν) with hQ
  have hQμ : Q.coeff μ ≠ 0 := by
    rw [hQ, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single μ]
    · simpa using hν
    · intro b _ hb; rw [MvPolynomial.coeff_monomial]; simp [hb]
    · intro h; exact absurd (MvPolynomial.mem_support_iff.mpr hμ) h
  have hQ0 : Q ≠ 0 := fun h => hQμ (by simp [h])
  have hA := hδ₀ Q hQ0
  intro hzero
  apply hA
  have hc : (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl).coeff ν = 0 := by
    rw [hzero]; simp
  rw [MvPolynomial.eval₂_eq, MvPolynomial.coeff_sum] at hc
  rw [hQ, map_sum]
  rw [← hc]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial]
  have : (∏ i ∈ m.support, (MvPolynomial.C (δ₀ i) : MvPolynomial τ M) ^ m i)
      = MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i) := by
    simp [map_prod, map_pow]
  rw [this]
  have h2 : (MvPolynomial.map (algebraMap 𝔽 M) (cl.coeff m) * MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i)).coeff ν
      = algebraMap 𝔽 M ((cl.coeff m).coeff ν) * ∏ i ∈ m.support, δ₀ i ^ m i := by
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
  rw [h2]
  rfl

private lemma l42c_clEval_deg {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (δ₀ : σ → M) (B : ℕ)
    (hB : ∀ μ, (cl.coeff μ).totalDegree ≤ B) :
    (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl).totalDegree ≤ B := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ => ?_
  have : (∏ i ∈ m.support, (MvPolynomial.C (δ₀ i) : MvPolynomial τ M) ^ m i)
      = MvPolynomial.C (∏ i ∈ m.support, δ₀ i ^ m i) := by
    simp [map_prod, map_pow]
  rw [this]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine le_trans ?_ (hB m)
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

private lemma l42c_clEval_eval {σ τ : Type*}
    (cl : MvPolynomial σ (MvPolynomial τ 𝔽)) (δ₀ : σ → M) (a : τ → M) :
    MvPolynomial.eval a (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl) =
    MvPolynomial.eval δ₀ (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap 𝔽 M) a) cl) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (MvPolynomial.eval a)
    (MvPolynomial.map (algebraMap 𝔽 M) : MvPolynomial τ 𝔽 →+* MvPolynomial τ M)
    (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial τ M)) cl
  rw [this]
  congr 1
  · apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · funext i; simp

/-- L4-2c helper (bounded generic finiteness; formal bridge from `l42c_universal`). The polynomial
`P` can be chosen with total degree bounded by `(max 1 Δ * (m + 1)) ^ c`, with `1 ≤ c` and `c`
depending only on `S`. -/
private theorem l42c_bounded (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        P ≠ 0 ∧ P.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) P ≠ 0 → l42c_NP S V ν δ₀ Λ := by
  obtain ⟨c', hc'1, hc'⟩ := l42c_universal (M := M) S
  refine ⟨c' + 1, by omega, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  choose Ψ cl hcl hcdeg hdec hvan using fun l => hc' V hV hdom Δ ν hdeg hdim l
  let Pl : Fin (S.m - (S.h + 1)) → MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M := fun l =>
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M) :
      MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽 →+*
        MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M)
      (fun i => (MvPolynomial.C (δ₀ i) : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M)) (cl l)
  refine ⟨∏ l, Pl l, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun l _ => l42c_clEval_ne (cl l) (hcl l) δ₀ hδ₀
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (S.m - (S.h + 1)))),
        (Pl l).totalDegree ≤ l42cBound S Δ c' := fun l _ =>
      l42c_clEval_deg (cl l) δ₀ _ (hcdeg l)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold l42cBound
    rw [pow_succ, mul_comm ((max 1 Δ * (S.m + 1)) ^ c')]
    refine Nat.mul_le_mul_right _ ?_
    have : 1 ≤ max 1 Δ := le_max_left _ _
    calc S.m - (S.h + 1) ≤ S.m + 1 := by omega
      _ ≤ max 1 Δ * (S.m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  · intro Λ hΛ l
    have hP : ∏ l', MvPolynomial.eval (fun il => Λ il.1 il.2) (Pl l') ≠ 0 := by
      rw [← map_prod (MvPolynomial.eval (fun il => Λ il.1 il.2)) Pl Finset.univ]; exact hΛ
    have hprod := Finset.prod_ne_zero_iff.mp hP l (Finset.mem_univ l)
    have hev : MvPolynomial.eval (fun il => Λ il.1 il.2) (Pl l) =
        MvPolynomial.eval δ₀ (MvPolynomial.map (l42cEv Λ) (cl l)) :=
      l42c_clEval_eval (cl l) δ₀ (fun il => Λ il.1 il.2)
    rw [hev] at hprod
    obtain ⟨d, R, hd, hΨ, hR⟩ := hdec l
    refine ⟨MvPolynomial.map (l42cEv Λ) (Ψ l), MvPolynomial.map (l42cEv Λ) (cl l),
      ?_, hprod, ?_, hvan l Λ, d, MvPolynomial.map (l42cEv Λ) R, hd, ?_, ?_⟩
    · intro h0; apply hprod; rw [h0]; simp
    · intro μ
      refine ⟨(cl l).coeff μ, ?_⟩
      rw [MvPolynomial.coeff_map, MvPolynomial.eval_map]
      rfl
    · rw [hΨ, map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_rename]
    · intro μ hμ
      exact hR μ (MvPolynomial.support_map_subset _ _ hμ)

/-- L4-2c helper: for a domain `A` over a field `M` with `A` finitely generated over `M`
(here used only through `Algebra.IsAlgebraic`), `trdeg M A = trdeg M (Frac A)`. -/
private lemma l42c_trdeg_frac {A : Type*} [CommRing A] [IsDomain A] [Algebra M A] :
    Algebra.trdeg M A = Algebra.trdeg M (FractionRing A) := by
  have hiso : Algebra.IsAlgebraic A (FractionRing A) :=
    (IsFractionRing.isAlgebraic_iff' A A (FractionRing A)).mp inferInstance
  haveI : FaithfulSMul M A :=
    (faithfulSMul_iff_algebraMap_injective M A).mpr (algebraMap M A).injective
  haveI : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing A)).mpr (IsFractionRing.injective A _)
  have hadd := trdeg_add_eq (R := M) (S := A) (A := FractionRing A)
  rw [trdeg_eq_zero (R := A) (A := FractionRing A), add_zero] at hadd
  exact hadd

set_option maxHeartbeats 400000 in
/-- L4-2c helper (surjectivity on the fibre, placed after `l45d_lying_over`/`l45d_int_of_rel`/
`l45a2_purity`/`l45a2_comp_dominant` to reuse them directly without touching `l42c_noether_chow`). -/
private theorem l42c_surj_core (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ}
    (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam := by
  classical
  have hVc : Var.IsClosedOver M M V := l45a_closed_M hV.1
  have hVne : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := hdom 1 (by simp [h])
    exact one_ne_zero h1
  obtain ⟨x₀, hx₀⟩ := hVne
  have hcov : V = ⋃₀ Var.components V := (Var.components_finite hVc).2
  have hx₀' : x₀ ∈ ⋃₀ Var.components V := by rwa [← hcov]
  obtain ⟨C, hCcomp, hx₀C⟩ := hx₀'
  have hCsub : C ⊆ V := hCcomp.1
  have hCc : Var.IsClosedOver M M C := hCcomp.2.1.1
  have hCprime : (vanishingIdeal M C).IsPrime := hCcomp.2.1.2.2
  choose Ψ cl hcl_ne hcl_δ₀ hcl_coeff hΨ_van d R hd_pos hΨ_eq hR_deg using hNP
  let mk_y_poly : Fin (S.h + 1 + ν) → MvPolynomial (Fin S.m) M :=
    Fin.append (fun i => MvPolynomial.X (S.mark i))
      (fun j => ∑ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.C (Λ j l) *
          MvPolynomial.X (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l)))
  let G : MvPolynomial (Fin (S.h + 1 + ν)) M :=
    ∏ l : Fin (S.m - (S.h + 1)),
      MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)
  have hint_of : ∀ (U : Set (Fin S.m → M)), U ⊆ V →
      let B := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M U
      let z : Fin S.m → B := fun i => Ideal.Quotient.mk (vanishingIdeal M U) (MvPolynomial.X i)
      let y : Fin (S.h + 1 + ν) → B := fun i =>
        Ideal.Quotient.mk (vanishingIdeal M U) (mk_y_poly i)
      ∀ j : Fin S.m, ∃ k : ℕ, IsIntegral ↥(MvPolynomial.aeval (R := M) y).range
        ((MvPolynomial.aeval (R := M) y G) ^ k * z j) := by
    intro U hUV B z y j
    let R' : Subalgebra M B := (MvPolynomial.aeval (R := M) y).range
    by_cases hj : (j : ℕ) < S.h + 1
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      have hmem : z j ∈ R' := by
        refine ⟨MvPolynomial.X (Fin.castAdd ν ⟨j, hj⟩), ?_⟩
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        change Ideal.Quotient.mk (vanishingIdeal M U) (mk_y_poly (Fin.castAdd ν ⟨j, hj⟩)) = z j
        simp only [mk_y_poly, Fin.append_left]
        rfl
      exact isIntegral_algebraMap (x := (⟨z j, hmem⟩ : R'))
    · let l : Fin (S.m - (S.h + 1)) := ⟨(j : ℕ) - (S.h + 1), by have := j.isLt; omega⟩
      have hjl : Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l) = j := by
        apply Fin.ext; simp [l]; omega
      have hcl_mem : MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) ∈ R' :=
        AlgHom.mem_range_self _ _
      have hG_div : ∃ Ql : MvPolynomial (Fin (S.h + 1 + ν)) M,
          G = Ql * MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) := by
        refine ⟨∏ l' ∈ Finset.univ.erase l,
            MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l'), ?_⟩
        exact (Finset.prod_erase_mul Finset.univ
          (fun l' => MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l'))
          (Finset.mem_univ l)).symm
      have hrel_eval : MvPolynomial.aeval (R := M)
          (Fin.append y (fun _ : Fin 1 => z j)) (Ψ l) = 0 := by
        have hcomp_eval : ∀ x ∈ U,
            MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) (Ψ l) = 0 :=
          fun x hx => hΨ_van l x (hUV hx)
        let P_emb : MvPolynomial (Fin S.m) M :=
          MvPolynomial.aeval (R := M)
            (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j)) (Ψ l)
        have hP_mem : P_emb ∈ vanishingIdeal M U := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro x hx
          have h := hcomp_eval x hx
          have hfeq : MvPolynomial.aeval (R := M) x P_emb =
              MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
                (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) (Ψ l) := by
            let ev : MvPolynomial (Fin (S.h + 1 + ν + 1)) M →+* M :=
              (MvPolynomial.aeval (R := M) x).toRingHom.comp
                (MvPolynomial.aeval (R := M)
                  (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j))).toRingHom
            have hev : ev = MvPolynomial.eval
                (Fin.append (Fin.append (fun i => x (S.mark i))
                  (fun j' => ∑ l', Λ j' l' * S.nonMark x l')) (fun _ => S.nonMark x l)) := by
              apply MvPolynomial.ringHom_ext
              · intro r; simp [ev]
              · intro i
                refine Fin.addCases (fun a => ?_) (fun b => ?_) i
                · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
                  · simp [ev, mk_y_poly, FrobSystem.mark]
                  · simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                      MvPolynomial.aeval_X, Fin.append_left, Fin.append_right,
                      mk_y_poly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_X]
                    rfl
                · have hb : b = 0 := Subsingleton.elim b 0
                  subst hb
                  simp only [ev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                    MvPolynomial.aeval_X, Fin.append_right, MvPolynomial.eval_X,
                    FrobSystem.nonMark]
                  rw [← hjl]; rfl
            exact DFunLike.congr_fun hev (Ψ l)
          rw [hfeq, h]
        have hmk0 : Ideal.Quotient.mk (vanishingIdeal M U) P_emb = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hP_mem
        have hcomp_mk :
            (Ideal.Quotient.mk (vanishingIdeal M U)).comp
              (MvPolynomial.aeval (R := M)
                (Fin.append mk_y_poly (fun _ : Fin 1 => MvPolynomial.X j))).toRingHom =
            (MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_C]
            rfl
          · intro i
            refine Fin.addCases (fun a => ?_) (fun b => ?_) i
            · refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
              · simp [y, z, mk_y_poly]
              · simp [y, z, mk_y_poly, map_sum, map_mul]
            · have hb : b = 0 := Subsingleton.elim b 0
              subst hb; simp [z]
        exact (DFunLike.congr_fun hcomp_mk (Ψ l)).symm.trans hmk0
      have hspan_mem : MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) *
          z j ^ d l ∈ Submodule.span R' (Set.range fun k' : Fin (d l) => z j ^ (k' : ℕ)) := by
        rw [hΨ_eq l, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
          show (Fin.last (S.h + 1 + ν)) = Fin.natAdd (S.h + 1 + ν) 0 from rfl,
          Fin.append_right, MvPolynomial.aeval_rename] at hrel_eval
        have hcl_eq : MvPolynomial.aeval (R := M)
            (Fin.append y (fun _ : Fin 1 => z j) ∘
              fun i : Fin (S.h + 1) => Fin.castAdd 1 (Fin.castAdd ν i)) (cl l) =
            MvPolynomial.aeval (R := M) y
              (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) := by
          rw [MvPolynomial.aeval_rename]
          congr 2; funext i; simp [Fin.append_left]
        rw [hcl_eq] at hrel_eval
        have hlead_eq : MvPolynomial.aeval (R := M) y
            (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) * z j ^ d l =
            -(MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j)) (R l)) :=
          eq_neg_of_add_eq_zero_left hrel_eval
        rw [hlead_eq]
        refine Submodule.neg_mem _ ?_
        rw [MvPolynomial.as_sum (R l), map_sum]
        refine Submodule.sum_mem _ fun μ hμ => ?_
        have hμlt : μ (Fin.last (S.h + 1 + ν)) < d l := hR_deg l μ hμ
        have hmono : MvPolynomial.aeval (R := M) (Fin.append y (fun _ : Fin 1 => z j))
            (MvPolynomial.monomial μ ((R l).coeff μ)) =
            (MvPolynomial.aeval (R := M) y
              (MvPolynomial.monomial
                (Finsupp.equivFunOnFinite.symm fun a : Fin (S.h + 1 + ν) => μ (Fin.castAdd 1 a))
                ((R l).coeff μ))) * z j ^ (μ (Fin.last (S.h + 1 + ν))) := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, mul_assoc]
          congr 1
          rw [Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_castSucc,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          congr 1
          · refine Finset.prod_congr rfl fun a _ => ?_
            have ha : (Fin.append y (fun _ : Fin 1 => z j)) a.castSucc = y a := by
              change (Fin.append y (fun _ : Fin 1 => z j)) (Fin.castAdd 1 a) = y a
              exact Fin.append_left y (fun _ : Fin 1 => z j) a
            rw [ha]
            rfl
          · have hl : (Fin.append y (fun _ : Fin 1 => z j)) (Fin.last (S.h + 1 + ν)) = z j := by
              change (Fin.append y (fun _ : Fin 1 => z j)) (Fin.natAdd (S.h + 1 + ν) 0) = z j
              exact Fin.append_right y (fun _ : Fin 1 => z j) 0
            rw [hl]
        rw [hmono]
        exact Submodule.smul_mem _
          (⟨MvPolynomial.aeval (R := M) y _, AlgHom.mem_range_self _ _⟩ : R')
          (Submodule.subset_span ⟨⟨μ (Fin.last (S.h + 1 + ν)), hμlt⟩, rfl⟩)
      have hint_cl : IsIntegral R' (MvPolynomial.aeval (R := M) y
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) * z j) :=
        l45d_int_of_rel R' (z j) _ hcl_mem (d l) (hd_pos l) hspan_mem
      obtain ⟨Ql, hQl⟩ := hG_div
      refine ⟨1, ?_⟩
      rw [pow_one, hQl, map_mul, mul_assoc]
      exact (isIntegral_algebraMap (x := (⟨MvPolynomial.aeval (R := M) y Ql,
        AlgHom.mem_range_self _ _⟩ : R'))).mul hint_cl
  let BC := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M C
  haveI : IsDomain BC := Ideal.Quotient.isDomain _
  let zC : Fin S.m → BC := fun i => Ideal.Quotient.mk (vanishingIdeal M C) (MvPolynomial.X i)
  let yC : Fin (S.h + 1 + ν) → BC := fun i =>
    Ideal.Quotient.mk (vanishingIdeal M C) (mk_y_poly i)
  let RC : Subalgebra M BC := (MvPolynomial.aeval (R := M) yC).range
  haveI : IsDomain RC := inferInstance
  have hGC_ne : MvPolynomial.aeval (R := M) yC G ≠ 0 := by
    have hprod_ne : ∀ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.aeval (R := M) yC
          (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l)) ≠ 0 := by
      intro l h0
      apply hcl_ne l
      apply l45a2_comp_dominant S hV hdom hCcomp (cl l)
      intro x hxC
      have hvan : MvPolynomial.rename S.mark (cl l) ∈ vanishingIdeal M C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcomp_mk :
            (Ideal.Quotient.mk (vanishingIdeal M C)).comp
              (MvPolynomial.rename S.mark).toRingHom =
            (MvPolynomial.aeval (R := M) yC).toRingHom.comp
              (MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.rename_C, MvPolynomial.aeval_C]
            rfl
          · intro i; simp [yC, zC, mk_y_poly]
        exact (DFunLike.congr_fun hcomp_mk (cl l)).trans h0
      have h := MvPolynomial.mem_vanishingIdeal_iff.mp hvan x hxC
      rwa [MvPolynomial.aeval_rename] at h
    rw [show G = ∏ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) from rfl,
      map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hprod_ne l
  have hkerC : ∀ R' : MvPolynomial (Fin (S.h + 1 + ν)) M,
      MvPolynomial.aeval (R := M) yC R' = 0 → R' = 0 := by
    have htr_eq : Algebra.trdeg M (FractionRing RC) = Algebra.trdeg M (FractionRing BC) := by
      let inc : FractionRing RC →ₐ[M] FractionRing BC :=
        { toRingHom := IsFractionRing.lift (A := RC) (K := FractionRing RC) (L := FractionRing BC)
            (g := (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom)
            (fun a b hab => by
              have hval : (a : BC) = (b : BC) :=
                (IsFractionRing.injective BC (FractionRing BC)) hab
              exact Subtype.ext hval)
          commutes' := fun r => by
            let g : RC →+* FractionRing BC :=
              (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom
            have hg : Function.Injective g := fun a b hab =>
              Subtype.ext ((IsFractionRing.injective BC (FractionRing BC)) hab)
            change IsFractionRing.lift hg (algebraMap RC (FractionRing RC) (algebraMap M RC r)) = _
            rw [IsFractionRing.lift_algebraMap]
            rfl }
      letI : Algebra (FractionRing RC) (FractionRing BC) := inc.toAlgebra
      have hinc_alg : ∀ a : RC,
          algebraMap (FractionRing RC) (FractionRing BC) (algebraMap RC (FractionRing RC) a) =
            algebraMap BC (FractionRing BC) a.1 := by
        intro a
        let g : RC →+* FractionRing BC :=
          (algebraMap BC (FractionRing BC)).comp RC.val.toRingHom
        have hg : Function.Injective g := fun x y hxy =>
          Subtype.ext ((IsFractionRing.injective BC (FractionRing BC)) hxy)
        exact IsFractionRing.lift_algebraMap hg a
      have halg : ∀ b : BC, IsAlgebraic (FractionRing RC) (algebraMap BC (FractionRing BC) b) := by
        have hgen : ∀ j : Fin S.m,
            IsAlgebraic (FractionRing RC) (algebraMap BC (FractionRing BC) (zC j)) := by
          intro j
          obtain ⟨k, hk⟩ := hint_of C hCsub j
          have hg_ne' : algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k) ≠ 0 := by
            rw [map_pow]
            exact pow_ne_zero k (by
              intro h
              exact hGC_ne ((IsFractionRing.injective BC (FractionRing BC)) (by simpa using h)))
          have hg_in_K : IsAlgebraic (FractionRing RC)
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k)) := by
            let a : RC := ⟨MvPolynomial.aeval (R := M) yC G ^ k,
              RC.pow_mem (AlgHom.mem_range_self _ G) k⟩
            rw [show algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k) =
              algebraMap (FractionRing RC) (FractionRing BC) (algebraMap RC (FractionRing RC) a)
              from (hinc_alg a).symm]
            exact isAlgebraic_algebraMap _
          have hprod_alg : IsAlgebraic (FractionRing RC)
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k * zC j)) := by
            obtain ⟨q, hq_monic, hq_eval⟩ := hk
            refine ⟨q.map (algebraMap RC (FractionRing RC)), (hq_monic.map _).ne_zero, ?_⟩
            rw [Polynomial.aeval_def]
            have hcomp_alg : (algebraMap (FractionRing RC) (FractionRing BC)).comp
                (algebraMap RC (FractionRing RC)) =
                (algebraMap BC (FractionRing BC)).comp (algebraMap RC BC) := by
              ext a; exact hinc_alg a
            rw [Polynomial.eval₂_map]
            change Polynomial.eval₂ ((algebraMap (FractionRing RC) (FractionRing BC)).comp
                (algebraMap RC (FractionRing RC))) _ q = 0
            rw [hcomp_alg, ← Polynomial.hom_eval₂, hq_eval, map_zero]
          have heq_div : algebraMap BC (FractionRing BC) (zC j) =
              algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k * zC j) *
              (algebraMap BC (FractionRing BC) (MvPolynomial.aeval (R := M) yC G ^ k))⁻¹ := by
            rw [map_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hg_ne', one_mul]
          rw [heq_div]
          exact hprod_alg.mul hg_in_K.inv
        intro b
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
        induction q using MvPolynomial.induction_on with
        | C r =>
            have hcr : algebraMap BC (FractionRing BC) (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
                algebraMap (FractionRing RC) (FractionRing BC) (algebraMap M (FractionRing RC) r) :=
              (inc.commutes r).symm
            rw [hcr]
            exact isAlgebraic_algebraMap _
        | add p q hp hq =>
            rw [(Ideal.Quotient.mk (vanishingIdeal M C)).map_add,
              (algebraMap BC (FractionRing BC)).map_add]
            exact hp.add hq
        | mul_X p i hp =>
            rw [(Ideal.Quotient.mk (vanishingIdeal M C)).map_mul,
              (algebraMap BC (FractionRing BC)).map_mul]
            exact hp.mul (hgen i)
      haveI : Algebra.IsAlgebraic (FractionRing RC) (FractionRing BC) := ⟨fun x => by
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := BC) x
        rw [div_eq_mul_inv]
        exact (halg a).mul (IsAlgebraic.inv_iff.mpr (halg b))⟩
      letI : SMul (FractionRing RC) (FractionRing BC) := ⟨fun x y => inc x * y⟩
      haveI : IsScalarTower M (FractionRing RC) (FractionRing BC) :=
        { smul_assoc := fun r x y => by
            change inc (r • x) * y = r • (inc x * y)
            rw [Algebra.smul_def, Algebra.smul_def,
              show inc (algebraMap M (FractionRing RC) r * x) =
                inc (algebraMap M (FractionRing RC) r) * inc x from inc.toRingHom.map_mul _ _,
              inc.commutes]
            ring }
      haveI : FaithfulSMul M (FractionRing RC) :=
        (faithfulSMul_iff_algebraMap_injective M (FractionRing RC)).mpr
          (algebraMap M (FractionRing RC)).injective
      haveI : FaithfulSMul (FractionRing RC) (FractionRing BC) :=
        (faithfulSMul_iff_algebraMap_injective (FractionRing RC) (FractionRing BC)).mpr
          (algebraMap (FractionRing RC) (FractionRing BC)).injective
      have hadd := trdeg_add_eq (R := M) (S := FractionRing RC) (A := FractionRing BC)
      rw [trdeg_eq_zero (R := FractionRing RC) (A := FractionRing BC), add_zero] at hadd
      exact hadd
    have hdimC : Var.dim C = (S.h + 1 + ν : ℕ) := by
      have hp := l45a2_purity hV C hCcomp
      rw [hdim] at hp
      exact hp
    have htrC : Algebra.trdeg M (FractionRing BC) = (S.h + 1 + ν : ℕ) := by
      have hk : ringKrullDim BC = ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := by
        have hp := l45a2_purity hV C hCcomp
        rw [hdim] at hp
        simpa [Var.dim, BC] using hp
      have htrB : Algebra.trdeg M BC = (S.h + 1 + ν : ℕ) :=
        (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := BC) (S.h + 1 + ν)).mp hk
      have hfrac : Algebra.trdeg M (FractionRing BC) = Algebra.trdeg M BC :=
        (l42c_trdeg_frac (M := M) (A := BC)).symm
      rw [hfrac, htrB]
    intro R' hR'
    by_contra hR'ne
    let P_ker : Ideal (MvPolynomial (Fin (S.h + 1 + ν)) M) :=
      RingHom.ker (MvPolynomial.aeval (R := M) yC).toRingHom
    have hPprime : P_ker.IsPrime := RingHom.ker_isPrime _
    have hPne : P_ker ≠ ⊥ := by
      intro hbot
      have : R' ∈ (⊥ : Ideal (MvPolynomial (Fin (S.h + 1 + ν)) M)) := hbot ▸ hR'
      exact hR'ne this
    have hRC_dim : ringKrullDim RC = (S.h + 1 + ν : ℕ) := by
      haveI : Algebra.FiniteType M RC := Algebra.FiniteType.of_surjective
        (MvPolynomial.aeval (R := M) yC).rangeRestrict
        (fun z => by
          obtain ⟨p, hp⟩ := z.2
          exact ⟨p, Subtype.ext hp⟩)
      have htrR : Algebra.trdeg M RC = (S.h + 1 + ν : ℕ) := by
        have hfrac : Algebra.trdeg M (FractionRing RC) = Algebra.trdeg M RC :=
          (l42c_trdeg_frac (M := M) (A := RC)).symm
        rw [← hfrac, htr_eq, htrC]
      exact (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := RC) (S.h + 1 + ν)).mpr htrR
    have heq_RC : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) =
        ringKrullDim RC :=
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange
        (MvPolynomial.aeval (R := M) yC).toRingHom)
    have hdim_quot : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) =
        ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := heq_RC.trans hRC_dim
    -- Strict drop: if `P_ker ≠ ⊥`, prepending `⊥` to any prime chain in `M[δ,λ]/P_ker`
    -- yields a chain in `M[δ,λ]` of length `+ 1`, contradicting `dim M[δ,λ] = h + 1 + ν`.
    have hlt : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) + 1 ≤
        ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M) := by
      unfold ringKrullDim
      have hdim_eq : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) =
          ⨆ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
            (p.length : ℕ∞) := Order.krullDim_eq_iSup_length
      have h_le : ∀ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
          ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤
            Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) := by
        intro p
        let q_emb : PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) ↪o
            PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M) :=
          { toFun := fun q => ⟨q.asIdeal.comap (Ideal.Quotient.mk P_ker), q.isPrime.comap _⟩
            inj' := fun q₁ q₂ h => by
              apply PrimeSpectrum.ext
              have := congrArg PrimeSpectrum.asIdeal h
              exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective this
            map_rel_iff' := by
              intro q₁ q₂
              change q₁.asIdeal.comap (Ideal.Quotient.mk P_ker) ≤
                q₂.asIdeal.comap (Ideal.Quotient.mk P_ker) ↔ q₁.asIdeal ≤ q₂.asIdeal
              exact Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _ }
        let p0 : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) :=
          { length := p.length + 1
            toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (fun i => q_emb (p i))
            step := fun i => by
              refine Fin.cases ?_ (fun j => ?_) i
              · change (⊥ : Ideal _) < (p 0).asIdeal.comap (Ideal.Quotient.mk P_ker)
                refine lt_of_le_of_ne bot_le fun h => hPne ?_
                have hle : P_ker ≤ (p 0).asIdeal.comap (Ideal.Quotient.mk P_ker) := by
                  intro a ha
                  change Ideal.Quotient.mk P_ker a ∈ (p 0).asIdeal
                  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha]
                  exact (p 0).asIdeal.zero_mem
                exact le_bot_iff.mp (h ▸ hle)
              · exact q_emb.strictMono (p.step j) }
        rw [Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun q : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) =>
            (q.length : ℕ∞)) p0)
      obtain ⟨p_max, hp_max⟩ := exists_lt_of_lt_ciSup
        (f := fun p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) => (p.length : ℕ∞))
        (by
          have : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) =
              ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := hdim_quot
          rw [hdim_eq] at this
          have hfin : (⨆ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)),
              (p.length : ℕ∞)) = ((S.h + 1 + ν : ℕ) : ℕ∞) := WithBot.coe_injective this
          rw [hfin]
          by_cases h0 : S.h + 1 + ν = 0
          · have hPsub : P_ker = ⊥ := by
              have hF : IsField (MvPolynomial (Fin (S.h + 1 + ν)) M) := by
                let e : MvPolynomial (Fin (S.h + 1 + ν)) M ≃+* M :=
                  (MvPolynomial.renameEquiv M (finCongr h0)).toRingEquiv.trans
                    (MvPolynomial.isEmptyRingEquiv M (Fin 0))
                exact e.toMulEquiv.isField (Field.toIsField M)
              exact ((Ring.isField_iff_maximal_bot.mp hF).eq_of_le hPprime.ne_top bot_le).symm
            exact absurd hPsub hPne
          · show ((S.h + 1 + ν - 1 : ℕ) : ℕ∞) < ((S.h + 1 + ν : ℕ) : ℕ∞)
            exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
      have hp_eq : S.h + 1 + ν ≤ p_max.length := by
        have hlt_nat : S.h + 1 + ν - 1 < p_max.length := by exact_mod_cast hp_max
        omega
      have hle_max := h_le p_max
      have : ((S.h + 1 + ν + 1 : ℕ) : WithBot ℕ∞) ≤ ((p_max.length + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hp_eq 1
      calc Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker)) + 1
          = ((S.h + 1 + ν + 1 : ℕ) : WithBot ℕ∞) := by
              change ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M ⧸ P_ker) + 1 = _
              rw [hdim_quot]; norm_cast
        _ ≤ ((p_max.length + 1 : ℕ) : WithBot ℕ∞) := this
        _ ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (S.h + 1 + ν)) M)) := hle_max
    have hpoly_dim : ringKrullDim (MvPolynomial (Fin (S.h + 1 + ν)) M) =
        ((S.h + 1 + ν : ℕ) : WithBot ℕ∞) := by
      have htrP : Algebra.trdeg M (MvPolynomial (Fin (S.h + 1 + ν)) M) = (S.h + 1 + ν : ℕ) := by
        simpa using (MvPolynomial.algebraicIndependent_X (Fin (S.h + 1 + ν)) M).trdeg_eq
      exact (Var.ringKrullDim_eq_trdeg_of_fg (F := M)
        (A := MvPolynomial (Fin (S.h + 1 + ν)) M) (S.h + 1 + ν)).mpr htrP
    rw [hdim_quot, hpoly_dim] at hlt
    have hcontra : S.h + 1 + ν + 1 ≤ S.h + 1 + ν := by exact_mod_cast hlt
    omega
  intro lam
  let B := MvPolynomial (Fin S.m) M ⧸ vanishingIdeal M V
  let z : Fin S.m → B := fun i => Ideal.Quotient.mk (vanishingIdeal M V) (MvPolynomial.X i)
  let y : Fin (S.h + 1 + ν) → B := fun i =>
    Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly i)
  have hz : Algebra.adjoin M (Set.range z) = ⊤ := by
    rw [eq_top_iff]
    intro b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    clear hb
    induction q using MvPolynomial.induction_on with
    | C r => exact (Algebra.adjoin M (Set.range z)).algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact (Algebra.adjoin M (Set.range z)).add_mem hp hq
    | mul_X p i hp =>
        rw [map_mul]
        exact (Algebra.adjoin M (Set.range z)).mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hker : ∀ R' : MvPolynomial (Fin (S.h + 1 + ν)) M,
      MvPolynomial.aeval (R := M) y R' = 0 → MvPolynomial.eval (Fin.append δ₀ lam) R' = 0 := by
    intro R' hR'
    have hR'C : MvPolynomial.aeval (R := M) yC R' = 0 := by
      let qmap : B →ₐ[M] BC := Ideal.Quotient.factorₐ M (MvPolynomial.vanishingIdeal_anti_mono hCsub)
      have hcomp : qmap.comp (MvPolynomial.aeval (R := M) y) = MvPolynomial.aeval (R := M) yC := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        rfl
      rw [← hcomp]
      change qmap (MvPolynomial.aeval (R := M) y R') = 0
      rw [hR', map_zero]
    rw [hkerC R' hR'C, map_zero]
  have hG_ne : MvPolynomial.eval (Fin.append δ₀ lam) G ≠ 0 := by
    rw [show G = ∏ l : Fin (S.m - (S.h + 1)),
        MvPolynomial.rename (fun i : Fin (S.h + 1) => Fin.castAdd ν i) (cl l) from rfl,
      map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
    rw [MvPolynomial.eval_rename]
    have hcomp_eq : (Fin.append δ₀ lam ∘ fun i : Fin (S.h + 1) => Fin.castAdd ν i) = δ₀ := by
      funext i; exact Fin.append_left δ₀ lam i
    rw [hcomp_eq]
    exact hcl_δ₀ l
  obtain ⟨χ, hχ⟩ := l45d_lying_over y z hz (Fin.append δ₀ lam) hker G hG_ne
    (hint_of V Set.Subset.rfl)
  let x : Fin S.m → M := fun i => χ (z i)
  have hχ_mk : ∀ p : MvPolynomial (Fin S.m) M,
      χ (Ideal.Quotient.mk (vanishingIdeal M V) p) = MvPolynomial.eval x p := by
    have hcomp : χ.comp (Ideal.Quotient.mkₐ M (vanishingIdeal M V)) = MvPolynomial.aeval (R := M) x := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
    intro p
    exact DFunLike.congr_fun hcomp p
  have hxV : x ∈ V := by
    obtain ⟨I, hI⟩ := hVc
    rw [hI, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hfV : f ∈ vanishingIdeal M V := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      rw [hI, MvPolynomial.mem_zeroLocus_iff] at hw
      exact hw f hf
    have h0 := hχ_mk f
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hfV, map_zero] at h0
    exact h0.symm
  refine ⟨x, ⟨hxV, fun i => ?_⟩, funext fun j => ?_⟩
  · have hi := hχ (Fin.castAdd ν i)
    have hmk_i : y (Fin.castAdd ν i) =
        Ideal.Quotient.mk (vanishingIdeal M V) (MvPolynomial.X (S.mark i)) := by
      change Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly (Fin.castAdd ν i)) = _
      congr 1
      exact Fin.append_left _ _ i
    rw [hmk_i, hχ_mk, MvPolynomial.eval_X] at hi
    rwa [Fin.append_left] at hi
  · have hj := hχ (Fin.natAdd (S.h + 1) j)
    have hmk_j : y (Fin.natAdd (S.h + 1) j) =
        Ideal.Quotient.mk (vanishingIdeal M V)
          (∑ l : Fin (S.m - (S.h + 1)),
            MvPolynomial.C (Λ j l) *
              MvPolynomial.X (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) l))) := by
      change Ideal.Quotient.mk (vanishingIdeal M V) (mk_y_poly (Fin.natAdd (S.h + 1) j)) = _
      congr 1
      exact Fin.append_right _ _ j
    rw [hmk_j, hχ_mk, map_sum, Fin.append_right] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl


/-- L4-2c helper (surjectivity on the fibre from the Noether-position relations; split of
`l42c_noether_chow`). If every non-marking coordinate satisfies a relation with `δ`-only leading
coefficient, then `λ = Λ s` maps the fibre `V_{δ₀}` onto `M^ν` (finite projection of equal
dimension). -/
private theorem l42c_surj (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) {Δ ν : ℕ}
    (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
    (δ₀ : Fin (S.h + 1) → M)
    (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam :=
  l42c_surj_core S hV hdom hdeg hdim δ₀ hδ₀ Λ hNP

/-- L4-2c integrality step (split of `l42c_noether`, proved): repackage `l42c_NP` as
`l45StrongLead` relations. -/
private lemma l42c_noether_int (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M)
    (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (hNP : l42c_NP S V ν δ₀ Λ) :
    ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ μ : Fin (S.h + 1) →₀ ℕ,
        ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
          cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ∧
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := by
  intro l
  obtain ⟨Ψl, cl, hcl0, heval, hcoef, hvan, d, R, hd, hΨ, hR⟩ := hNP l
  exact ⟨Ψl, cl, hcoef, hvan, d, R, hd, hΨ, hR, heval⟩

/-- L4-2c helper (Noether position over `𝔽(δ)`, chow side; restated with the owner-approved
relaxed degree bound). There is `c ≥ 1` depending only on `S` and a nonzero polynomial `B` in
the entries of a `ν × (m - h - 1)` matrix, of total degree at most
`(max 1 Δ * (m + 1)) ^ c`, such that every `Λ` with `B(Λ) ≠ 0` gives a surjective projection on
the fibre `V_{δ₀}` and the Noether-position predicate `l42c_NP`. -/
theorem l42c_noether_chow (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          l42c_NP S V ν δ₀ Λ := by
  obtain ⟨c, hc1, hc⟩ := l42c_bounded (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, fun Λ hBΛ => ?_⟩
  have hNP := hgood Λ hBΛ
  exact ⟨l42c_surj S hV hdom hdeg hdim δ₀ hδ₀ Λ hNP, hNP⟩

/-- L4-2c helper (Noether position over `𝔽(δ)`). As `l42c_noether_chow`, with `l42c_NP` upgraded
to `l45StrongLead` relations using `hδ₀`. -/
theorem l42c_noether (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M, ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
            (cl : MvPolynomial (Fin (S.h + 1)) M),
            (∀ μ : Fin (S.h + 1) →₀ ℕ,
              ∃ P : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) 𝔽,
                cl.coeff μ = MvPolynomial.eval (fun il => Λ il.1 il.2)
                  (P.map (algebraMap 𝔽 M))) ∧
            (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
              (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
            l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42c_noether_chow (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, fun Λ hBΛ => ?_⟩
  obtain ⟨hsurj, hNP⟩ := hgood Λ hBΛ
  exact ⟨hsurj, l42c_noether_int S δ₀ Λ hNP⟩

/-- An `𝔽`-polynomial evaluated at `Λ` with entries in `𝔽_{Q^k}` has value in `𝔽_{Q^k}`. -/
private lemma l42c_inFin_eval {ν s : ℕ} (k : ℕ)
    (Λ : Fin ν → Fin s → M) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (P : MvPolynomial (Fin ν × Fin s) 𝔽) :
    InFin (𝔽 := 𝔽) k
      (MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) := by
  classical
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  have hq2 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
  let Q : ℕ := Fintype.card 𝔽 ^ k
  have hQpos : 0 < Q := pow_pos (Fintype.card_pos) k
  have hpow : ∀ x y : M, (x + y) ^ Q = x ^ Q + y ^ Q := by
    intro x y
    -- Frobenius iterates in characteristic p
    have hqcard' : Fintype.card 𝔽 = p ^ npos := by simpa using hqcard
    have hQp : Q = p ^ (npos * k) := by
      dsimp [Q]
      rw [hqcard', ← pow_mul]
    rw [hQp]
    exact add_pow_char_pow_of_commute (p := p) (n := npos * k) (Commute.all x y)
  have hfixC : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ Q = algebraMap 𝔽 M c := by
    intro c
    rw [← map_pow]
    congr 1
    change c ^ (Fintype.card 𝔽 ^ k) = c
    exact FiniteField.pow_card_pow k c
  have hfixΛ : ∀ il : Fin ν × Fin s, (Λ il.1 il.2) ^ Q = Λ il.1 il.2 :=
    fun il => hΛ il.1 il.2
  unfold InFin
  change (MvPolynomial.eval (fun il => Λ il.1 il.2) (P.map (algebraMap 𝔽 M))) ^ Q = _
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
      exact hfixC a
  | add P1 P2 h1 h2 =>
      simp only [map_add]
      rw [hpow, h1, h2]
  | mul_X P j hP =>
      simp only [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X]
      rw [mul_pow, hP, hfixΛ j]

/-- Closedness of an intersection of two closed sets (as in `v2_isClosedOver_inter_closed`). -/
private lemma l42c_inter_closed {Z W : Set (Fin n → M)} (hZ : Var.IsClosedOver M M Z)
    (hW : Var.IsClosedOver M M W) : Var.IsClosedOver M M (Z ∩ W) := by
  obtain ⟨I, rfl⟩ := hZ
  obtain ⟨J, rfl⟩ := hW
  refine ⟨I ⊔ J, ?_⟩
  ext x
  rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩

/-- Evaluation at `T₀` of the `T`-polynomial obtained by specializing `δ` and `λ` (copy of
`l45c_eval_T`, placed here so that it is available to the L4-2c helpers). -/
private lemma l42c_eval_T (S : FrobSystem 𝔽) (δ₀ : Fin (S.h + 1) → M) (ν : ℕ)
    (lam : Fin ν → M) (T₀ : M) (P : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) :
    Polynomial.eval T₀ (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) P) =
      MvPolynomial.eval (Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀)) P := by
  have key := MvPolynomial.map_eval₂Hom (Polynomial.C : M →+* Polynomial M)
    (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Polynomial.evalRingHom T₀) P
  have hf : (Polynomial.evalRingHom T₀).comp (Polynomial.C : M →+* Polynomial M) = RingHom.id M := by
    ext a
    simp
  have hg : (fun i => (Polynomial.evalRingHom T₀)
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) i)) =
      Fin.append (Fin.append δ₀ lam) (fun _ : Fin 1 => T₀) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp
      · simp
    · simp
  erw [← Polynomial.coe_evalRingHom, key, hf, hg]
  rfl

/-- L4-2c helper (finite fibres). If the integral relations of `l42c_noether` hold with
`l45StrongLead`, then for every `lam` the set `{x ∈ V_{δ₀} | Λ s x = lam}` is finite: each `s_l(x)`
is a root of a polynomial in `T` of positive degree (`l45StrongLead.pointwise`), and `x` is
determined by `s(x)` on the fibre, since the marking coordinates equal `δ₀`. -/
private lemma l42c_finite (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {ν : ℕ}
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
        (cl : MvPolynomial (Fin (S.h + 1)) M),
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
        l45StrongLead δ₀ Ψl cl)
    (lam : Fin ν → M) :
    ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite := by
  classical
  choose Ψ cl hrel hlead using hint
  have hPne : ∀ l, MvPolynomial.eval₂ Polynomial.C
      (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l) ≠ 0 := by
    intro l h0
    have hd : 0 < (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).natDegree :=
      (l45StrongLead.pointwise (hlead l) lam).1
    rw [h0, Polynomial.natDegree_zero] at hd
    exact absurd hd (lt_irrefl 0)
  have hroot : ∀ x ∈ {x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam},
      ∀ l, (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).IsRoot (S.nonMark x l) := by
    intro x hx l
    obtain ⟨⟨hxV, hxm⟩, hxl⟩ := hx
    have h := hrel l x hxV
    rw [show (fun i => x (S.mark i)) = δ₀ from funext hxm, hxl] at h
    rw [Polynomial.IsRoot.def, l42c_eval_T]
    exact h
  have hmk : ∀ x y : Fin S.m → M, (∀ j : Fin (S.h + 1), x (S.mark j) = y (S.mark j)) →
      (∀ k : Fin (S.m - (S.h + 1)), x (S.nonMarkIdx k) = y (S.nonMarkIdx k)) → x = y := by
    intro x y hm hn
    funext i
    have hi' := i.isLt
    by_cases hi : (i : ℕ) < S.h + 1
    · have e : i = S.mark ⟨i, hi⟩ := Fin.ext rfl
      rw [e]
      exact hm _
    · have e : i = S.nonMarkIdx ⟨i - (S.h + 1), by omega⟩ := by
        apply Fin.ext
        simp only [FrobSystem.nonMarkIdx, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [e]
      exact hn _
  refine Set.Finite.of_finite_image (f := fun x : Fin S.m → M => fun l => S.nonMark x l) ?_ ?_
  · refine (Set.Finite.pi (t := fun l => {t : M | (MvPolynomial.eval₂ Polynomial.C
        (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
          (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) (Ψ l)).IsRoot t})
        (fun l => Polynomial.finite_setOfPred_isRoot (hPne l))).subset ?_
    rintro _ ⟨x, hx, rfl⟩ l _
    exact hroot x hx l
  · rintro x hx y hy hxy
    obtain ⟨⟨_, hxm⟩, _⟩ := hx
    obtain ⟨⟨_, hym⟩, _⟩ := hy
    apply hmk x y
    · intro j
      rw [hxm j, hym j]
    · intro k
      exact congrFun hxy k

/-- L4-2c helper (degree bound on fibres). The marked fibre over `lam` is `V ∩ E` for the affine
subspace `E = {δ = δ₀, Λ s = lam}`. A finite such set has at most `deg V ≤ Δ` points
(`deg_inter_affineSubspace_le`, `ncard_le_deg_of_finite`). -/
private lemma l42c_bound (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) {Δ ν : ℕ} (hdeg : Var.deg V ≤ Δ)
    (δ₀ : Fin (S.h + 1) → M) (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (lam : Fin ν → M)
    (hfin : ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite) :
    ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ := by
  classical
  have hVc : Var.IsClosedOver M M V := l42_closedOver_baseChange hV.1
  let G : Set (MvPolynomial (Fin S.m) M) :=
    Set.range (fun i : Fin (S.h + 1) => MvPolynomial.X (S.mark i) - MvPolynomial.C (δ₀ i)) ∪
    Set.range (fun j : Fin ν => (∑ l, MvPolynomial.C (Λ j l) * MvPolynomial.X (S.nonMarkIdx l)) -
      MvPolynomial.C (lam j))
  let E : Set (Fin S.m → M) :=
    {x | (∀ i, x (S.mark i) = δ₀ i) ∧ (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}
  have hgen : ∀ x : Fin S.m → M, (∀ g ∈ G, MvPolynomial.aeval x g = 0) ↔ x ∈ E := by
    intro x
    constructor
    · intro h
      refine ⟨fun i => ?_, funext fun j => ?_⟩
      · have := h (MvPolynomial.X (S.mark i) - MvPolynomial.C (δ₀ i)) (Or.inl ⟨i, rfl⟩)
        simpa [sub_eq_zero] using this
      · have := h _ (Or.inr ⟨j, rfl⟩)
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
        simpa [FrobSystem.nonMark] using this
    · rintro ⟨hm, hl⟩ g (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · simp [hm i]
      · have := congrFun hl j
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
        simpa [FrobSystem.nonMark] using this
  have hEcl : Var.IsClosedOver M M E := by
    refine ⟨Ideal.span G, ?_⟩
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff, ← hgen x]
    constructor
    · intro h p hp
      exact (Ideal.span_le.2 (fun g hg => h g hg) : Ideal.span G ≤
        RingHom.ker (MvPolynomial.aeval x).toRingHom) hp
    · intro h g hg
      exact h g (Ideal.subset_span hg)
  have hsmul : ∀ (c : M) (p1 p2 p3 : Fin S.m → M), p1 ∈ E → p2 ∈ E → p3 ∈ E →
      c • (p1 -ᵥ p2) +ᵥ p3 ∈ E := by
    intro c p1 p2 p3 h1 h2 h3
    obtain ⟨h1m, h1l⟩ := h1
    obtain ⟨h2m, h2l⟩ := h2
    obtain ⟨h3m, h3l⟩ := h3
    refine ⟨fun i => ?_, funext fun j => ?_⟩
    · simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, h1m i, h2m i, h3m i]
      ring
    · have e1 := congrFun h1l j
      have e2 := congrFun h2l j
      have e3 := congrFun h3l j
      simp only [FrobSystem.nonMark] at e1 e2 e3
      simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, FrobSystem.nonMark]
      have hsplit : ∀ l, Λ j l * (c * (p1 (S.nonMarkIdx l) - p2 (S.nonMarkIdx l)) +
          p3 (S.nonMarkIdx l)) = c * (Λ j l * p1 (S.nonMarkIdx l)) -
          c * (Λ j l * p2 (S.nonMarkIdx l)) + Λ j l * p3 (S.nonMarkIdx l) := fun l => by ring
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [e1, e2, e3]
      ring
  let A : AffineSubspace M (Fin S.m → M) :=
    { carrier := E
      smul_vsub_vadd_mem' := by
        intro c p1 p2 p3 h1 h2 h3
        exact hsmul c p1 p2 p3 h1 h2 h3 }
  have hAcl : Var.IsClosedOver M M (A : Set (Fin S.m → M)) := hEcl
  have hset : {x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam} =
      V ∩ (A : Set (Fin S.m → M)) := by
    ext x
    constructor
    · rintro ⟨⟨hxV, hxm⟩, hxl⟩
      exact ⟨hxV, hxm, hxl⟩
    · rintro ⟨hxV, hxm, hxl⟩
      exact ⟨⟨hxV, hxm⟩, hxl⟩
  rw [hset] at hfin ⊢
  have h1 := Var.ncard_le_deg_of_finite (l42c_inter_closed hVc hAcl) hfin
  have h2 := Var.deg_inter_affineSubspace_le hVc A
  have h3 : ((V ∩ (A : Set (Fin S.m → M))).ncard : ℕ∞) ≤ (Δ : ℕ∞) :=
    h1.trans (h2.trans hdeg)
  exact_mod_cast h3

/-- L4-2c (bad locus; owner restatement 2026-12-23, message 2066, relaxed degree bound). There is
`c ≥ 1` depending only on `S` and a nonzero polynomial `B` in the entries of a
`ν × (m - h - 1)` matrix, of total degree at most `(max 1 Δ * (m + 1)) ^ c`, such that every `Λ`
over `𝔽_{Q^k}` with `B(Λ) ≠ 0` gives a finite surjective projection of the marked fibre with at
most `Δ` points per fibre, and integral coordinates over `𝔽'[δ, λ]` with leading coefficients
depending on `δ` only. -/
theorem l42_bad_locus (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ),
      ∃ B : MvPolynomial (Fin ν × Fin (S.m - (S.h + 1))) M,
        B ≠ 0 ∧ B.totalDegree ≤ l42cBound S Δ c ∧
        ∀ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M,
          (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) →
          MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 →
          (∀ lam : Fin ν → M,
            (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
          (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42c_noether (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k => ?_⟩
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀
  refine ⟨B, hB0, hBdeg, ?_⟩
  intro Λ _hΛ hBΛ
  obtain ⟨hsurj, hint0⟩ := hgood Λ hBΛ
  have hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := fun l => by
    obtain ⟨Ψl, cl, _, hrel, hlead⟩ := hint0 l
    exact ⟨Ψl, cl, hrel, hlead⟩
  refine ⟨fun lam => ⟨hsurj lam, l42c_finite S δ₀ Λ hint lam,
    l42c_bound S hV hdeg δ₀ Λ lam (l42c_finite S δ₀ Λ hint lam)⟩, ?_⟩
  intro l
  obtain ⟨Ψl, cl, hcoef, hrel, hlead⟩ := hint0 l
  refine ⟨Ψl, cl, fun μ => ?_, hrel, hlead⟩
  obtain ⟨P, hP⟩ := hcoef μ
  rw [hP]
  exact l42c_inFin_eval k Λ _hΛ P

/-- Finite-field avoidance for a product-indexed coefficient polynomial, by reindexing the
variables with `finProdFinEquiv` and applying Schwartz–Zippel. -/
theorem exists_eval_ne_zero_of_totalDegree_lt_prod {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {m n : ℕ} (p : MvPolynomial (Fin m × Fin n) K) (hp : p ≠ 0)
    (A : Finset K) (hdeg : p.totalDegree < A.card) :
    ∃ f ∈ Fintype.piFinset (fun _ : Fin m × Fin n => A), MvPolynomial.eval f p ≠ 0 := by
  classical
  let e := finProdFinEquiv (m := m) (n := n)
  let p' : MvPolynomial (Fin (m * n)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.rename_injective e e.injective) (by simpa [p'] using h)
  have hdeg' : p'.totalDegree < A.card := by
    rw [show p'.totalDegree = p.totalDegree by simpa [p'] using MvPolynomial.totalDegree_renameEquiv e p]
    exact hdeg
  obtain ⟨g, hg, hgn⟩ := exists_eval_ne_zero_of_totalDegree_lt p' hp' A hdeg'
  refine ⟨fun ij => g (e ij), ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr (fun ij => (Fintype.mem_piFinset.mp hg) (e ij))
  · change MvPolynomial.eval (g ∘ e) p ≠ 0
    simpa [p', MvPolynomial.eval_rename] using hgn

/- The L4-2 proof is split between finite-fibre projection selection and coordinate integrality.
The owner registered these as separate task rows. -/
theorem l42_finite_fibres (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ)
      (hdeg : Var.deg V ≤ Δ) (hdim : Var.dim V = (S.h + 1 + ν : ℕ))
      (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ) (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k),
      ∃ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧
        (∀ lam : Fin ν → M,
            (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
            ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
        (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) := by
  obtain ⟨c, hc1, hc⟩ := l42_bad_locus (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk => ?_⟩
  classical
  obtain ⟨B, hB0, hBdeg, hgood⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k
  have hk0 : k ≠ 0 := by
    intro hkz
    subst k
    have hlt : l42cBound S Δ c < 1 := by simpa using hk
    have hge1 : 1 ≤ l42cBound S Δ c := by
      unfold l42cBound
      have hbase : 1 ≤ max 1 Δ * (S.m + 1) := by
        have h1 : 1 ≤ max 1 Δ := le_max_left _ _
        have h2 : 1 ≤ S.m + 1 := Nat.succ_pos S.m
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      calc (1 : ℕ) = (max 1 Δ * (S.m + 1)) ^ 0 := (pow_zero _).symm
        _ ≤ (max 1 Δ * (S.m + 1)) ^ c := Nat.pow_le_pow_right hbase (Nat.zero_le c)
    omega
  let q : ℕ := Fintype.card 𝔽
  let Q : ℕ := q ^ k
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : q = p ^ s := by simpa [q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  have hq2 : 1 < q := by simpa [q] using Fintype.one_lt_card (α := 𝔽)
  have hQ2 : 1 < Q := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change 1 < q ^ (k' + 1)
    rw [pow_succ']
    have hpos : 0 < q ^ k' := pow_pos (by omega) k'
    exact lt_of_lt_of_le hq2 (Nat.le_mul_of_pos_right q hpos)
  have hqM : (q : M) = 0 := by
    have h1 : ((q : ℕ) : 𝔽) = 0 := by
      change (Fintype.card 𝔽 : 𝔽) = 0
      exact Nat.cast_card_eq_zero 𝔽
    have h3 : algebraMap 𝔽 M ((q : ℕ) : 𝔽) = ((q : ℕ) : M) :=
      map_natCast (algebraMap 𝔽 M) q
    rw [← h3, h1, map_zero]
  have hQM : (Q : M) = 0 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change ((q ^ (k' + 1) : ℕ) : M) = 0
    rw [pow_succ, Nat.cast_mul, hqM]
    simp
  let pM : Polynomial M := Polynomial.X ^ Q - Polynomial.X
  have hpMne : pM ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hQ2
  have hrootcard : Fintype.card (pM.rootSet M) = Q := by
    dsimp [pM]
    exact card_rootSet_X_pow_sub_X Q hQ2 hQM
  let A : Finset M := (Finset.univ : Finset (pM.rootSet M)).image Subtype.val
  have hAcard : A.card = Q := by
    calc
      A.card = Fintype.card (pM.rootSet M) := by
        dsimp [A]
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ = Q := hrootcard
  have hBlt : B.totalDegree < A.card := by
    rw [hAcard]
    exact lt_of_le_of_lt hBdeg hk
  obtain ⟨a, haA, haB⟩ := exists_eval_ne_zero_of_totalDegree_lt_prod B hB0 A hBlt
  let Λ : Fin ν → Fin (S.m - (S.h + 1)) → M := fun j l => a (j, l)
  have hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l) := by
    intro j l
    have haRoot : a (j, l) ∈ pM.rootSet M := by
      obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp ((Fintype.mem_piFinset.mp haA) (j, l))
      have heq : a (j, l) = z.val := hza.symm
      simpa [heq] using z.property
    have heval := (Polynomial.mem_rootSet_of_ne hpMne).mp haRoot
    have heq : a (j, l) ^ Q - a (j, l) = 0 := by simpa [pM] using heval
    change a (j, l) ^ Q = a (j, l)
    exact sub_eq_zero.mp heq
  have hBval : MvPolynomial.eval (fun il => Λ il.1 il.2) B ≠ 0 := by
    simpa [Λ] using haB
  exact ⟨Λ, hΛ, hgood Λ hΛ hBval⟩

/-- L4-2. Finite linear projection on the fibre. Let `V` be `𝔽`-irreducible with dominant marking,
`deg V ≤ Δ`, `dim V = h + 1 + ν`, and `δ₀` with algebraically independent coordinates over `𝔽`
(every nonzero `P ∈ 𝔽[δ]` has `P(δ₀) ≠ 0`). If `Q^k > Δ`, there are linear forms
`Λ_1..Λ_ν` with coefficients in `𝔽_{Q^k}` such that `Λ ∘ s` maps `V_{δ₀}` onto `M^ν` with
finite fibres of at most `Δ` points. (Hyperplane at infinity, V2b, V5d, V1c.) Review 2026-12-22:
`hk` strengthened to `max 1 ν * Δ < Q^k` (the bad locus has degree `ν Δ`). -/
theorem exists_finite_projection (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
      (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0)
      (k : ℕ) (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k),
      ∃ Λ : Fin ν → Fin (S.m - (S.h + 1)) → M, (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧
        (∀ lam : Fin ν → M,
          (∃ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) = lam) ∧
          ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).Finite ∧
          ({x ∈ S.fibre V δ₀ | (fun j => ∑ l, Λ j l * S.nonMark x l) = lam}).ncard ≤ Δ) ∧
        -- finiteness of the projection: each coordinate is integral over `𝔽'[δ, λ]` up to a
        -- leading coefficient depending on `δ` only
        (∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
          (cl : MvPolynomial (Fin (S.h + 1)) M), (∀ μ, InFin (𝔽 := 𝔽) k (cl.coeff μ)) ∧
          (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
          l45StrongLead δ₀ Ψl cl) :=
  l42_finite_fibres S


/-- L4-6 glue (pure). The norm of a nonzero element of `𝔽` is one in `M`. -/
theorem l4a_norm_algebraMap (c : 𝔽) (hc : c ≠ 0) : ‖algebraMap 𝔽 M c‖ = 1 := by
  have h1 : c ^ (Fintype.card 𝔽 - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
  have h2 : ‖algebraMap 𝔽 M c‖ ^ (Fintype.card 𝔽 - 1) = 1 := by
    rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
  have hq : Fintype.card 𝔽 - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := 𝔽)
    omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).mp h2

/-- L4-4 on a finite set (glue). Vectors of `F` are separated by one linear form with
coefficients in `𝔽_{Q^k}`; zero vectors are trivially fine. -/
theorem l4a_sep_finset {N : ℕ} (F : Finset (Fin N → M)) (k : ℕ)
    (hk : F.card < Fintype.card 𝔽 ^ k) :
    ∃ Λ : Fin N → M, (∀ l, InFin (𝔽 := 𝔽) k (Λ l)) ∧
      ∀ w ∈ F, ‖∑ l, Λ l * w l‖ = ⨆ l, ‖w l‖ := by
  classical
  set F' : Finset (Fin N → M) := F.filter (fun w => w ≠ 0) with hF'
  have hcard : F'.card < Fintype.card 𝔽 ^ k :=
    lt_of_le_of_lt (Finset.card_filter_le _ _) hk
  obtain ⟨Λ, hΛ, hsep⟩ := exists_separating_form (𝔽 := 𝔽) (M := M)
    (fun i : Fin F'.card => (F'.equivFin.symm i : Fin N → M))
    (fun i => (Finset.mem_filter.mp (F'.equivFin.symm i).2).2) k hcard
    (fun c hc => l4a_norm_algebraMap c hc)
  refine ⟨Λ, hΛ, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hwF' : w ∈ F' := Finset.mem_filter.mpr ⟨hw, hw0⟩
    have := hsep (F'.equivFin ⟨w, hwF'⟩)
    simpa using this



/-- Pure glue: `dim` of an irreducible dominant set is at least `h + 1`. -/
theorem l4a_dim_ge (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) :
    ((S.h + 1 : ℕ) : WithBot ℕ∞) ≤ Var.dim V := by
  classical
  -- the marking projection `δ(V)`, stable under `Aut(M/𝔽)` since `V` is `𝔽`-closed
  let Z : Set (Fin (S.h + 1) → M) := (fun x : Fin S.m → M => fun i => x (S.mark i)) '' V
  have hZaut : ∀ τ : M ≃ₐ[𝔽] M, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z := by
    rintro τ z ⟨x, hx, rfl⟩
    refine ⟨l45pPt τ x, ?_, rfl⟩
    have hmem : l45pPt τ x ∈ l45pSet τ V := ⟨x, hx, rfl⟩
    rwa [l45p_set_F τ hV.1] at hmem
  have hF : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, (∀ z ∈ Z, aeval z P = 0) → P = 0 := by
    intro P hP
    apply hdom P
    intro x hx
    exact hP _ ⟨x, hx, rfl⟩
  have hM := l45a2_mdense hZaut hF
  have hmain : ∀ p : MvPolynomial (Fin (S.h + 1)) M,
      MvPolynomial.rename S.mark p ∈ vanishingIdeal M V → p = 0 := by
    intro p hp
    apply hM p
    rintro z ⟨x, hx, rfl⟩
    have hpx := MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx
    rwa [MvPolynomial.aeval_rename] at hpx
  exact Var.v5cw_card_le_dim (Z := V) S.mark hmain

/-- Pure glue: `A ℓ^C < q^ℓ` eventually. -/
theorem l4a_exp_eventually (A C : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∀ᶠ ℓ in (Filter.atTop : Filter ℕ), A * ℓ ^ C < q ^ ℓ := by
  have hr : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h := tendsto_pow_const_div_const_pow_of_one_lt C hr
  filter_upwards [(tendsto_order.1 h).2 (1 / ((A : ℝ) + 1)) (by positivity)] with n hn
  have hq0 : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  rw [div_lt_iff₀ hq0] at hn
  have h3 : ((A : ℝ) + 1) * (n : ℝ) ^ C < (q : ℝ) ^ n := by
    have := mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < (A : ℝ) + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h4 : (A : ℝ) * (n : ℝ) ^ C < (q : ℝ) ^ n := by
    nlinarith [pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) C]
  exact_mod_cast h4

/-- Pure glue: every coordinate of `Fin m` is a marking or a non-marking index. -/
theorem l4a_coord_split (S : FrobSystem 𝔽) (j : Fin S.m) :
    (∃ i, S.mark i = j) ∨ ∃ k, S.nonMarkIdx k = j := by
  by_cases hj : (j : ℕ) < S.h + 1
  · exact Or.inl ⟨⟨j, hj⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨j - (S.h + 1), ?_⟩, ?_⟩
    · have := j.isLt
      have := S.hm
      omega
    · apply Fin.ext
      simp only [FrobSystem.nonMarkIdx, Fin.val_cast, Fin.coe_natAdd]
      have := j.isLt
      omega

/-- Pure glue: root closeness for a polynomial over `M` (alg. closed). -/
theorem l4a_root_bound (p : Polynomial M) (hp : 0 < p.natDegree) (T0 : M) :
    ∃ τ : M, p.eval τ = 0 ∧ ‖T0 - τ‖ ^ p.natDegree * ‖p.leadingCoeff‖ ≤ ‖p.eval T0‖ := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hs : p.roots ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  have hne : p.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.2 hs
  obtain ⟨τ, hτF, hmin⟩ := Finset.exists_min_image p.roots.toFinset (fun a => ‖T0 - a‖) hne
  have hτ : τ ∈ p.roots := Multiset.mem_toFinset.1 hτF
  refine ⟨τ, (Polynomial.mem_roots'.1 hτ).2, ?_⟩
  have hfac : ∀ a ∈ p.roots, ‖T0 - τ‖ ≤ ‖T0 - a‖ := fun a ha =>
    hmin a (Multiset.mem_toFinset.2 ha)
  have key : ∀ s : Multiset M, (∀ a ∈ s, ‖T0 - τ‖ ≤ ‖T0 - a‖) →
      ‖T0 - τ‖ ^ Multiset.card s ≤ (s.map fun a => ‖T0 - a‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons b s ih =>
      intro h
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
      rw [pow_succ']
      exact mul_le_mul (h b (Multiset.mem_cons_self _ _))
        (ih fun a ha => h a (Multiset.mem_cons_of_mem ha)) (by positivity) (norm_nonneg _)
  have hnorm : ∀ s : Multiset M,
      ‖(s.map fun a => T0 - a).prod‖ = (s.map fun a => ‖T0 - a‖).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih => simp [norm_mul, ih]
  have hev : p.eval T0 = p.leadingCoeff * (p.roots.map fun a => T0 - a).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  have hk := key p.roots hfac
  rw [hcard] at hk
  rw [hev, norm_mul, hnorm, mul_comm]
  exact mul_le_mul_of_nonneg_left hk (norm_nonneg p.leadingCoeff)

/-- Pure glue: `t^d ≤ b^{-ℓ^(C+E)}` with `d ≤ ℓ^C` forces `t ≤ b^{-ℓ^E}`. -/
theorem l4a_pow_bound {b : ℝ} (hb : 1 < b) (t : ℝ) (ht : 0 ≤ t) (ℓ d C E : ℕ) (hd : 1 ≤ d)
    (hdℓ : d ≤ ℓ ^ C) (h : t ^ d ≤ b ^ (-((ℓ : ℝ) ^ (C + E)))) :
    t ≤ b ^ (-((ℓ : ℝ) ^ E)) := by
  by_contra hcon
  push_neg at hcon
  have hb0 : 0 < b := by linarith
  have hs0 : 0 ≤ b ^ (-((ℓ : ℝ) ^ E)) := Real.rpow_nonneg hb0.le _
  have h1 : (b ^ (-((ℓ : ℝ) ^ E))) ^ d < t ^ d := pow_lt_pow_left₀ hcon hs0 (by omega)
  have hsd : (b ^ (-((ℓ : ℝ) ^ E))) ^ d = b ^ ((-((ℓ : ℝ) ^ E)) * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have hdℓ' : (d : ℝ) ≤ (ℓ : ℝ) ^ C := by exact_mod_cast hdℓ
  have hexp : -((ℓ : ℝ) ^ (C + E)) ≤ (-((ℓ : ℝ) ^ E)) * (d : ℝ) := by
    rw [pow_add]
    have := mul_le_mul_of_nonneg_left hdℓ' (pow_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) E)
    nlinarith
  have h2 : b ^ (-((ℓ : ℝ) ^ (C + E))) ≤ b ^ ((-((ℓ : ℝ) ^ E)) * (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb.le hexp
  linarith

/-- Pure glue: a diagonal extraction from `∀ E, ∀ᶠ ℓ, ∃ x ∈ T ℓ` to a negligible sequence. -/
theorem l4a_diag {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.cofinite) {b : ℝ} (hb : 1 < b) {m : ℕ} {T : ℕ → Set (Fin m → M)}
    (y : Fin m → M)
    (hT : ∀ E : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ x ∈ T ℓ, ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E))) :
    ∃ (xhat : ℕ → Fin m → M) (ε : ℕ → ℝ), Negligible 𝒰 b ε ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), xhat ℓ ∈ T ℓ ∧ ∀ j, ‖xhat ℓ j - y j‖ ≤ ε ℓ := by
  classical
  -- `Pr ℓ E`: some point of `T ℓ` lies within `b^{-ℓ^E}` of `y`
  let Pr : ℕ → ℕ → Prop := fun ℓ E => ∃ x ∈ T ℓ, ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E))
  -- `E ℓ`: the largest `E ≤ ℓ` with `Pr ℓ E` (`0` if there is none)
  let E : ℕ → ℕ := fun ℓ => Nat.findGreatest (Pr ℓ) ℓ
  have hspec : ∀ ℓ, Pr ℓ 0 → Pr ℓ (E ℓ) := fun ℓ h0 =>
    Nat.findGreatest_spec (Nat.zero_le ℓ) h0
  have hge : ∀ ℓ C, C ≤ ℓ → Pr ℓ C → C ≤ E ℓ := by
    intro ℓ C hCℓ hC
    by_contra hlt
    push_neg at hlt
    exact Nat.findGreatest_is_greatest hlt hCℓ hC
  -- `𝒰`-most `ℓ` satisfy `C ≤ ℓ` and `1 ≤ ℓ` (a free ultrafilter contains the cofinite sets)
  have hcof : ∀ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), C ≤ ℓ ∧ 1 ≤ ℓ := fun C =>
    h𝒰 (by
      rw [Nat.cofinite_eq_atTop]
      exact (Filter.eventually_ge_atTop (C + 1)).mono fun ℓ hℓ => ⟨by omega, by omega⟩)
  have hex : ∀ ℓ, ∃ x : Fin m → M, Pr ℓ (E ℓ) →
      (x ∈ T ℓ ∧ ∀ j, ‖x j - y j‖ ≤ b ^ (-((ℓ : ℝ) ^ E ℓ))) := by
    intro ℓ
    by_cases h : Pr ℓ (E ℓ)
    · obtain ⟨x, hxT, hxb⟩ := h
      exact ⟨x, fun _ => ⟨hxT, hxb⟩⟩
    · exact ⟨y, fun h' => absurd h' h⟩
  choose xhat hxhat using hex
  refine ⟨xhat, fun ℓ => b ^ (-((ℓ : ℝ) ^ E ℓ)), ?_, ?_⟩
  · intro C
    filter_upwards [hcof C, hT C] with ℓ hℓ hCℓ
    have hEC : C ≤ E ℓ := hge ℓ C hℓ.1 hCℓ
    have hpow : ℓ ^ C ≤ ℓ ^ E ℓ := Nat.pow_le_pow_right hℓ.2 hEC
    have hpowR : (ℓ : ℝ) ^ C ≤ (ℓ : ℝ) ^ E ℓ := by exact_mod_cast hpow
    exact Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg hpowR)
  · filter_upwards [hT 0] with ℓ hℓ
    exact hxhat ℓ (hspec ℓ hℓ)

/-- Pure glue: evaluating `eval₂ C g Ψ` at `T` is evaluation of `Ψ` at the values `(g i).eval T`. -/
theorem l4a_eval_eval₂ {σ : Type*} (Ψ : MvPolynomial σ M) (g : σ → Polynomial M) (T : M) :
    (MvPolynomial.eval₂ Polynomial.C g Ψ).eval T = MvPolynomial.eval (fun i => (g i).eval T) Ψ := by
  induction Ψ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Pure glue: degree of the specialised polynomial `p(T) = Ψ(δ, λ, T)`. -/
theorem l4a_p_natDeg (S : FrobSystem 𝔽) {ν : ℕ}
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
    (δ : Fin (S.h + 1) → M) (lam : Fin ν → M) :
    (MvPolynomial.eval₂ Polynomial.C
      (Fin.append (Fin.append (fun i => Polynomial.C (δ i)) (fun j => Polynomial.C (lam j)))
        (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ).natDegree ≤ Ψ.totalDegree := by
  set g : Fin (S.h + 1 + ν + 1) → Polynomial M :=
    Fin.append (Fin.append (fun i => Polynomial.C (δ i)) (fun j => Polynomial.C (lam j)))
      (fun _ : Fin 1 => (Polynomial.X : Polynomial M)) with hgdef
  have hg : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun i' => Fin.addCases (fun a => ?_) (fun b => ?_) i') (fun k => ?_) i <;>
      simp [hgdef, Polynomial.natDegree_X_le]
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans
    (Nat.mul_le_mul_left _ (hg i))).trans ?_
  have h1 := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  simpa using h1

/-- Pure glue: a product `∏ g i ^ e i` of polynomials of total degree `≤ 1` has total degree at
most `∑ e i`. -/
private lemma l4a_prod_totalDegree {σ τ : Type*} [DecidableEq σ] (g : σ → MvPolynomial τ M)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (e : σ →₀ ℕ) :
    (∏ i ∈ e.support, g i ^ e i).totalDegree ≤ e.sum (fun _ k => k) := by
  have key : ∀ s : Finset σ, (∏ i ∈ s, g i ^ e i).totalDegree ≤ ∑ i ∈ s, e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ih)
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (by simpa using mul_le_mul_of_nonneg_left (hg a) (Nat.zero_le (e a)))
  exact key e.support

/-- Pure glue: the polynomial in `x` obtained by substituting `(x_mark, Λ x, Λs x)` into `Ψ`. -/
theorem l4a_subst (S : FrobSystem 𝔽) {ν : ℕ} (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M)
    (Λs : Fin (S.m - (S.h + 1)) → M) (k : ℕ) (hΛ : ∀ j l, InFin (𝔽 := 𝔽) k (Λ j l))
    (hΛs : ∀ l, InFin (𝔽 := 𝔽) k (Λs l))
    (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (hΨ : ∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) :
    ∃ P : MvPolynomial (Fin S.m) M, (∀ μ, InFin (𝔽 := 𝔽) k (P.coeff μ)) ∧
      P.totalDegree ≤ Ψ.totalDegree ∧ ∀ x : Fin S.m → M,
        MvPolynomial.eval x P = MvPolynomial.eval (Fin.append (Fin.append (fun i => x (S.mark i))
          (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ := by
  classical
  -- the substitution: marks, `Λ x`, `Λs x` as linear forms in the variables of `Ψ`
  set g : Fin (S.h + 1 + ν + 1) → MvPolynomial (Fin S.m) M :=
    Fin.append (Fin.append (fun i => MvPolynomial.X (S.mark i))
      (fun j => ∑ l, MvPolynomial.C (Λ j l) * MvPolynomial.X (S.nonMarkIdx l)))
      (fun _ : Fin 1 => ∑ l, MvPolynomial.C (Λs l) * MvPolynomial.X (S.nonMarkIdx l)) with hg
  have hgx : ∀ x : Fin S.m → M, (fun j => MvPolynomial.eval x (g j)) =
      Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l) := by
    intro x
    funext j
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp [hg, Fin.append_left, Fin.append_right, FrobSystem.nonMark]
    · simp [hg, Fin.append_right, FrobSystem.nonMark]
  -- a Frobenius power `φ` fixing exactly the elements of `𝔽_{Q^k}`
  obtain ⟨p, hpchar, n, hpp, hcard⟩ := FiniteField.card' 𝔽
  haveI : CharP 𝔽 p := hpchar
  haveI : Fact p.Prime := ⟨hpp⟩
  haveI : ExpChar 𝔽 p := ExpChar.prime hpp
  haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap 𝔽 M).injective p
  let φ : M →+* M := iterateFrobenius M p ((n : ℕ) * k)
  have hpow : p ^ ((n : ℕ) * k) = Fintype.card 𝔽 ^ k := by rw [hcard, pow_mul]
  have hφ : ∀ c : M, φ c = c ^ (Fintype.card 𝔽 ^ k) := fun c => by
    show iterateFrobenius M p ((n : ℕ) * k) c = _
    rw [iterateFrobenius_def, hpow]
  have hfixc : ∀ c : M, InFin (𝔽 := 𝔽) k c ↔ φ c = c := fun c => by
    rw [hφ]
    exact Iff.rfl
  have hmapaeval : ∀ F : MvPolynomial (Fin (S.h + 1 + ν + 1)) M,
      MvPolynomial.map φ (MvPolynomial.aeval g F) =
        MvPolynomial.aeval (fun i => MvPolynomial.map φ (g i)) (MvPolynomial.map φ F) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hP]
  have hΨfix : MvPolynomial.map φ Ψ = Ψ := by
    ext μ
    rw [MvPolynomial.coeff_map]
    exact (hfixc _).1 (hΨ μ)
  have hgfix : ∀ j, MvPolynomial.map φ (g j) = g j := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp only [hg, Fin.append_left, Fin.append_right, map_sum, map_mul, MvPolynomial.map_C,
          MvPolynomial.map_X]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [(hfixc _).1 (hΛ jj l)]
    · simp only [hg, Fin.append_right, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hfixc _).1 (hΛs l)]
  have hgfun : (fun i => MvPolynomial.map φ (g i)) = g := funext hgfix
  -- each substituted variable has total degree at most one
  have hlinsum : ∀ c : Fin (S.m - (S.h + 1)) → M,
      (∑ l, MvPolynomial.C (c l) * MvPolynomial.X (S.nonMarkIdx l)).totalDegree ≤ 1 := by
    intro c
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have hg1 : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun jj => ?_) a
      · simp [hg, Fin.append_left]
      · simp only [hg, Fin.append_left, Fin.append_right]
        exact hlinsum _
    · simp only [hg, Fin.append_right]
      exact hlinsum _
  refine ⟨MvPolynomial.aeval g Ψ, ?_, ?_, ?_⟩
  · intro μ
    have hfixP : MvPolynomial.map φ (MvPolynomial.aeval g Ψ) = MvPolynomial.aeval g Ψ := by
      rw [hmapaeval, hΨfix, hgfun]
    have hc : (MvPolynomial.map φ (MvPolynomial.aeval g Ψ)).coeff μ =
        (MvPolynomial.aeval g Ψ).coeff μ := by rw [hfixP]
    rw [MvPolynomial.coeff_map] at hc
    exact (hfixc _).2 hc
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    exact (l4a_prod_totalDegree g hg1 d).trans (MvPolynomial.le_totalDegree hd)
  · intro x
    rw [l45a2e_eval_aeval, hgx x]

/-- L4-core (glue of L4-2, L4-4, L4-5 for one `ℓ`). For a point `y` with marking `δ₀`, the
linear projection `Λ`, a separating form `Λs` on the fibre over `Λ(y)`, and the hypersurface
`Ψ` with the root property, plus the separation property at `y`. -/
theorem l4a_core (S : FrobSystem 𝔽) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (V : Set (Fin S.m → M))
      (hV : Var.IsIrredOver 𝔽 M V) (hdom : S.MarkDominant V) (Δ ν : ℕ) (hdeg : Var.deg V ≤ Δ)
      (hdim : Var.dim V = (S.h + 1 + ν : ℕ)) (δ₀ : Fin (S.h + 1) → M)
      (hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 → aeval δ₀ P ≠ 0) (k : ℕ)
      (hk : l42cBound S Δ c < Fintype.card 𝔽 ^ k) (y : Fin S.m → M)
      (hy : ∀ i, y (S.mark i) = δ₀ i),
      ∃ (Λ : Fin ν → Fin (S.m - (S.h + 1)) → M) (Λs : Fin (S.m - (S.h + 1)) → M)
        (Ψ : MvPolynomial (Fin (S.h + 1 + ν + 1)) M) (c' : MvPolynomial (Fin (S.h + 1)) M),
        (∀ j l, InFin (𝔽 := 𝔽) k (Λ j l)) ∧ (∀ l, InFin (𝔽 := 𝔽) k (Λs l)) ∧
        (∀ μ, InFin (𝔽 := 𝔽) k (Ψ.coeff μ)) ∧ Ψ.totalDegree ≤ Δ ∧
        c' ≠ 0 ∧ (∀ μ, InFin (𝔽 := 𝔽) k (c'.coeff μ)) ∧
        (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
            (fun j => ∑ l, Λ j l * S.nonMark x l)) (fun _ => ∑ l, Λs l * S.nonMark x l)) Ψ = 0) ∧
        (∀ lam : Fin ν → M, ∃ p : Polynomial M,
          p = MvPolynomial.eval₂ Polynomial.C
            (Fin.append (Fin.append (fun i => Polynomial.C (δ₀ i)) (fun j => Polynomial.C (lam j)))
              (fun _ : Fin 1 => (Polynomial.X : Polynomial M))) Ψ ∧
          0 < p.natDegree ∧ p.leadingCoeff = eval δ₀ c' ∧
          ∀ T : M, p.eval T = 0 → ∃ x ∈ S.fibre V δ₀,
            (fun j => ∑ l, Λ j l * S.nonMark x l) = lam ∧ ∑ l, Λs l * S.nonMark x l = T) ∧
        (∀ x ∈ S.fibre V δ₀, (fun j => ∑ l, Λ j l * S.nonMark x l) =
            (fun j => ∑ l, Λ j l * S.nonMark y l) →
          ‖(∑ l, Λs l * S.nonMark x l) - ∑ l, Λs l * S.nonMark y l‖ =
            ⨆ l, ‖S.nonMark x l - S.nonMark y l‖) := by
  obtain ⟨c, hc1, hc⟩ := exists_finite_projection (M := M) S
  refine ⟨c, hc1, fun V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk y hy => ?_⟩
  classical
  obtain ⟨Λ, hΛ, hfib, hint0⟩ := hc V hV hdom Δ ν hdeg hdim δ₀ hδ₀ k hk
  have hint : ∀ l : Fin (S.m - (S.h + 1)), ∃ (Ψl : MvPolynomial (Fin (S.h + 1 + ν + 1)) M)
      (cl : MvPolynomial (Fin (S.h + 1)) M),
      (∀ x ∈ V, eval (Fin.append (Fin.append (fun i => x (S.mark i))
        (fun j => ∑ l', Λ j l' * S.nonMark x l')) (fun _ => S.nonMark x l)) Ψl = 0) ∧
      l45StrongLead δ₀ Ψl cl := fun l => by
    obtain ⟨Ψl, cl, _, h1, h2⟩ := hint0 l
    exact ⟨Ψl, cl, h1, h2⟩
  have hfinY := (hfib (fun j => ∑ l, Λ j l * S.nonMark y l)).2.1
  have hncY := (hfib (fun j => ∑ l, Λ j l * S.nonMark y l)).2.2
  let F : Finset (Fin (S.m - (S.h + 1)) → M) :=
    hfinY.toFinset.image (fun x => fun l => S.nonMark x l - S.nonMark y l)
  have hFc : F.card ≤ Δ := by
    refine Finset.card_image_le.trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfinY] at hncY
    exact hncY
  have hΔk : Δ < Fintype.card 𝔽 ^ k :=
    lt_of_le_of_lt (le_l42cBound S hc1) hk
  obtain ⟨Λs, hΛs, hsepΛs⟩ := l4a_sep_finset F k (lt_of_le_of_lt hFc hΔk)
  obtain ⟨Ψ, cP, hΨ, hΨdeg, hcne, hcfin, hΨvan, hroot⟩ :=
    exists_hypersurface_eq S hV hdom hdeg hdim δ₀ hδ₀ k Λ hΛ (fun lam => (hfib lam).2.1) hint
      Λs hΛs
  refine ⟨Λ, Λs, Ψ, cP, hΛ, hΛs, hΨ, hΨdeg, hcne, hcfin, hΨvan, ?_, ?_⟩
  · intro lam
    exact ⟨_, rfl, (hroot lam).1, (hroot lam).2.1, (hroot lam).2.2⟩
  · intro x hx hxeq
    have hxF : (fun l => S.nonMark x l - S.nonMark y l) ∈ F :=
      Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset hfinY).mpr ⟨hx, hxeq⟩, rfl⟩
    have h1 := hsepΛs _ hxF
    have hrw : ∑ l, Λs l * (S.nonMark x l - S.nonMark y l) =
        (∑ l, Λs l * S.nonMark x l) - ∑ l, Λs l * S.nonMark y l := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      funext l
      ring
    rw [← hrw]
    exact h1

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-! Moved from `Lifting/Chain.lean` (assembly of L4-2, L4-4, L4-5). Statement unchanged. -/

/-- Glue (approximation, `lem:approx`(a) for polynomials with coefficients in `𝔽_{Q^ℓ}`). -/
theorem l4a_approx (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (D : ℕ) :
    ∃ ε : ℕ → ℝ, Negligible 𝒰 ‖Gf.θ‖ ε ∧ ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ P : MvPolynomial (Fin S.m) M, (∀ μ, InFin (𝔽 := 𝔽) ℓ (P.coeff μ)) →
        P.totalDegree ≤ ℓ ^ D → (∀ x ∈ V ℓ, MvPolynomial.eval x P = 0) →
        ‖MvPolynomial.eval (fun j => amb.ι (η j)) P‖ ≤ ε ℓ := by
  obtain ⟨ε, hεneg, hε⟩ := IsApproxLoci.small_finiteField (𝔽 := 𝔽) H.free
    Gf.one_lt_norm_theta H.V_loci (D + 1)
  refine ⟨ε, hεneg, ?_⟩
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
    apply H.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 1
  filter_upwards [hε, hge] with ℓ hℓ hℓ1
  intro P hP hdeg hvan
  refine hℓ P ⟨ℓ, hℓ1, Nat.le_self_pow (Nat.succ_ne_zero D) ℓ, fun μ => hP μ⟩ ?_ hvan
  exact hdeg.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ D))

/-- Positive-level form of `l4a_norm_ge_one` (proved). Needs `1 ≤ ℓ`, see the note on
`l4a_norm_ge_one`. Gauss norm of a nonzero `𝔽_{Q^ℓ}`-polynomial at the marking is `≥ 1`:
the coefficients are collected in the finite subfield `Kf = {x : x^{Q^ℓ} = x} ⊆ M` and
`GaussField.one_le_norm_aeval_marking` applies. -/
theorem l4a_norm_ge_one_of_pos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (c : MvPolynomial (Fin (S.h + 1)) M)
    (hc : c ≠ 0) (hcc : ∀ μ, InFin (𝔽 := 𝔽) ℓ (c.coeff μ)) :
    1 ≤ ‖MvPolynomial.eval (fun i => amb.ι (Gf.marking i)) c‖ := by
  classical
  obtain ⟨p, hpchar, ⟨n, hp, hqcard⟩⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP M p := charP_of_injective_algebraMap (RingHom.injective (algebraMap 𝔽 M)) p
  haveI : ExpChar M p := inferInstance
  have hQ : Fintype.card 𝔽 ^ ℓ = p ^ ((n : ℕ) * ℓ) := by rw [hqcard, ← pow_mul]
  have hQ2 : 1 < Fintype.card 𝔽 ^ ℓ := by
    have h2 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
    exact Nat.one_lt_pow (by omega) h2
  let Kf : Subfield M := (iterateFrobenius M p ((n : ℕ) * ℓ)).eqLocusField (RingHom.id M)
  have hmemK : ∀ x : M, x ∈ Kf ↔ x ^ (Fintype.card 𝔽 ^ ℓ) = x := by
    intro x
    change iterateFrobenius M p ((n : ℕ) * ℓ) x = (RingHom.id M) x ↔ _
    rw [iterateFrobenius_def, RingHom.id_apply, hQ]
  have hfin : (Kf : Set M).Finite := by
    refine (Polynomial.rootSet_finite
      (Polynomial.X ^ (Fintype.card 𝔽 ^ ℓ) - Polynomial.X : Polynomial M) M).subset ?_
    intro x hx
    have hx' := (hmemK x).mp hx
    rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero hQ2)]
    simp [hx']
  haveI : Finite Kf := hfin.to_subtype
  letI : Algebra Kf M := Kf.subtype.toAlgebra
  have hcK : ∀ μ, c.coeff μ ∈ Kf := fun μ => (hmemK _).mpr (hcc μ)
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin (S.h + 1)) Kf,
      MvPolynomial.map Kf.subtype P = c := by
    refine ⟨∑ μ ∈ c.support, MvPolynomial.monomial μ (⟨c.coeff μ, hcK μ⟩ : Kf), ?_⟩
    conv_rhs => rw [MvPolynomial.as_sum c]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [MvPolynomial.map_monomial]
    rfl
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hc
    rw [← hP, map_zero]
  have hev : MvPolynomial.eval (fun i => amb.ι (Gf.marking i)) c =
      MvPolynomial.aeval (fun i => amb.ι (Gf.marking i)) P := by
    rw [← hP, MvPolynomial.eval_map, MvPolynomial.aeval_def]
    rfl
  rw [hev]
  exact GaussField.one_le_norm_aeval_marking Gf amb.ι.toRingHom amb.isometry P hP0

/-- Glue (`lem:near`, marking dominance of the approximate loci). -/
theorem l4a_marking_dominant (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), S.MarkDominant (V ℓ) :=
  dimension_a_mark H

/-- L4 (`lem:near`). Eventually there is `x̂_ℓ ∈ V ℓ` with `δ(x̂_ℓ) = δ₀` and `‖x̂_ℓ - η‖`
negligible. Split L4-1..L4-6 in README. -/
theorem exists_near (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∃ (xhat : ℕ → Fin S.m → M) (ε : ℕ → ℝ), Negligible 𝒰 ‖Gf.θ‖ ε ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), xhat ℓ ∈ V ℓ ∧
        (∀ i, xhat ℓ (S.mark i) = amb.ι (Gf.marking i)) ∧
        ∀ j, ‖xhat ℓ j - amb.ι (η j)‖ ≤ ε ℓ := by
  classical
  obtain ⟨C, hCdeg⟩ := H.V_loci.deg
  obtain ⟨v, hvdim⟩ := H.V_loci.dim
  have hirr := H.V_loci.irred
  have hdom := l4a_marking_dominant H
  have hfree : ∀ P : ℕ → Prop, (∀ᶠ ℓ in (Filter.atTop : Filter ℕ), P ℓ) →
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), P ℓ := fun P hP =>
    H.free (by rw [Nat.cofinite_eq_atTop]; exact hP)
  have hq : 2 ≤ Fintype.card 𝔽 := by
    have := Fintype.one_lt_card (α := 𝔽)
    omega
  obtain ⟨cexp, hcexp1, hcore⟩ := l4a_core (M := M) S
  have hbig := hfree _ (l4a_exp_eventually ((S.m + 1) ^ cexp) (C * cexp) hq)
  obtain ⟨εA, hεAneg, hεA⟩ := l4a_approx H C
  have hδ₀ : ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, P ≠ 0 →
      aeval (fun i => amb.ι (Gf.marking i)) P ≠ 0 := by
    intro P hP h0
    have key : 1 ≤ ‖aeval (fun i => amb.ι (Gf.marking i)) P‖ :=
      Gf.one_le_norm_aeval_marking amb.ι.toRingHom amb.isometry P hP
    rw [h0, norm_zero] at key
    linarith
  have hy : ∀ i, amb.ι (η (S.mark i)) = amb.ι (Gf.marking i) := fun i => by
    rw [H.pt.marking i]
  have hgood : ∀ E : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∃ x ∈
      {x : Fin S.m → M | x ∈ V ℓ ∧ ∀ i, x (S.mark i) = amb.ι (Gf.marking i)},
      ∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) := by
    intro E
    have hnegE := hεAneg (C + E)
    have hpos1 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 1 ≤ ℓ := by
      apply H.free
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop 1
    filter_upwards [hdom, hirr, hbig, hCdeg, hvdim, hεA, hnegE, hpos1] with ℓ hdomℓ hirrℓ hbigℓ
      hdegℓ hdimℓ hAℓ hnegℓ hposℓ
    have hge := l4a_dim_ge S (V ℓ) hirrℓ hdomℓ
    rw [hdimℓ] at hge
    have hv : S.h + 1 ≤ v := by exact_mod_cast hge
    have hdimν : Var.dim (V ℓ) = ((S.h + 1 + (v - (S.h + 1)) : ℕ) : WithBot ℕ∞) := by
      rw [hdimℓ]
      congr 1
      omega
    have hpow1 : 1 ≤ ℓ ^ C := Nat.one_le_pow C ℓ (by omega)
    have hboundle : l42cBound S (ℓ ^ C) cexp ≤ (S.m + 1) ^ cexp * ℓ ^ (C * cexp) := by
      unfold l42cBound
      rw [max_eq_right hpow1, mul_pow, pow_mul, mul_comm]
    have hkℓ : l42cBound S (ℓ ^ C) cexp < Fintype.card 𝔽 ^ ℓ :=
      lt_of_le_of_lt hboundle hbigℓ
    obtain ⟨Λ, Λs, Ψ, c, hΛ, hΛs, hΨc, hΨdeg, hcne, hcc, hvan, hroot, hsep⟩ :=
      hcore (V ℓ) hirrℓ hdomℓ (ℓ ^ C) (v - (S.h + 1)) hdegℓ hdimν
        (fun i => amb.ι (Gf.marking i)) hδ₀ ℓ hkℓ (fun j => amb.ι (η j)) hy
    obtain ⟨P, hPc, hPdeg, hPev⟩ := l4a_subst S Λ Λs ℓ hΛ hΛs Ψ hΨc
    have hPvan : ∀ x ∈ V ℓ, MvPolynomial.eval x P = 0 := fun x hx => by
      rw [hPev x]
      exact hvan x hx
    have hPapp := hAℓ P hPc (hPdeg.trans hΨdeg) hPvan
    obtain ⟨T0, hT0⟩ : ∃ T0 : M, T0 = ∑ l, Λs l * S.nonMark (fun j' => amb.ι (η j')) l :=
      ⟨_, rfl⟩
    obtain ⟨p, hpdef, hdp, hlead, hrootT⟩ :=
      hroot (fun j => ∑ l, Λ j l * S.nonMark (fun j' => amb.ι (η j')) l)
    have hpT : p.eval T0 = MvPolynomial.eval (fun j => amb.ι (η j)) P := by
      rw [hPev, hpdef, l4a_eval_eval₂, hT0]
      congr 2
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun a' => ?_) (fun b' => ?_) a
        · simp [Fin.append_left, H.pt.marking]
        · simp [Fin.append_left, Fin.append_right, Polynomial.eval_finsetSum]
      · simp [Fin.append_right]
    have hdT : p.natDegree ≤ ℓ ^ C := by
      rw [hpdef]
      exact (l4a_p_natDeg S Ψ _ _).trans hΨdeg
    have hlead1 : 1 ≤ ‖p.leadingCoeff‖ := by
      rw [hlead]
      exact l4a_norm_ge_one_of_pos ℓ hposℓ c hcne hcc
    obtain ⟨τ, hτ, hτb⟩ := l4a_root_bound p hdp T0
    have hbound1 : ‖T0 - τ‖ ^ p.natDegree ≤ εA ℓ := by
      have hnn : 0 ≤ ‖T0 - τ‖ ^ p.natDegree := by positivity
      have h1 : ‖T0 - τ‖ ^ p.natDegree ≤ ‖T0 - τ‖ ^ p.natDegree * ‖p.leadingCoeff‖ :=
        le_mul_of_one_le_right hnn hlead1
      rw [hpT] at hτb
      linarith
    have hbound2 : ‖T0 - τ‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) :=
      l4a_pow_bound Gf.one_lt_norm_theta _ (norm_nonneg _) ℓ p.natDegree C E hdp hdT
        (le_trans hbound1 hnegℓ)
    obtain ⟨x, hxfib, hxproj, hxτ⟩ := hrootT τ hτ
    refine ⟨x, ⟨hxfib.1, hxfib.2⟩, fun j => ?_⟩
    rcases l4a_coord_split S j with ⟨i, rfl⟩ | ⟨kk, rfl⟩
    · have h0 : x (S.mark i) - amb.ι (η (S.mark i)) = 0 := by
        rw [hy i]
        exact sub_eq_zero.mpr (hxfib.2 i)
      rw [h0, norm_zero]
      positivity
    · have hsepx := hsep x hxfib hxproj
      rw [hxτ, ← hT0] at hsepx
      have hle : ‖S.nonMark x kk - S.nonMark (fun j' => amb.ι (η j')) kk‖ ≤ ‖τ - T0‖ := by
        rw [hsepx]
        exact le_ciSup (f := fun l => ‖S.nonMark x l - S.nonMark (fun j' => amb.ι (η j')) l‖)
          (Set.finite_range _).bddAbove kk
      calc ‖x (S.nonMarkIdx kk) - amb.ι (η (S.nonMarkIdx kk))‖
          = ‖S.nonMark x kk - S.nonMark (fun j' => amb.ι (η j')) kk‖ := rfl
        _ ≤ ‖τ - T0‖ := hle
        _ = ‖T0 - τ‖ := norm_sub_rev _ _
        _ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ E)) := hbound2
  obtain ⟨xhat, ε, hε, hx⟩ :=
    l4a_diag (𝒰 := 𝒰) H.free Gf.one_lt_norm_theta
      (T := fun ℓ => {x : Fin S.m → M | x ∈ V ℓ ∧ ∀ i, x (S.mark i) = amb.ι (Gf.marking i)})
      (fun j => amb.ι (η j)) hgood
  exact ⟨xhat, ε, hε, hx.mono fun ℓ hℓ => ⟨hℓ.1.1, hℓ.1.2, hℓ.2⟩⟩

end DenisAxSchanuel
