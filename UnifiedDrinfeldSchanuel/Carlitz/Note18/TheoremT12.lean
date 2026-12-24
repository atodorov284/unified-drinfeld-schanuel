module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodEngine
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Theorem 1.2 for `α = 1` (R10, [P, §5])

The outer argument: if the values `x_i = S_1(R_i)` are algebraically independent over `A` and
`H` is transcendental, a relation `P(x, H) = 0` is chosen with minimal `X`-degree `D` and then
minimal `Y`-degree `B` ([P, §5.2]); Lemma 5.2 gives the two independence statements; the
parameters `L`, `ν`, `g`, `T` are chosen as in [P, (5.10)]; and `false_of_engine` gives the
contradiction.

The inputs not yet formalized are named propositions (checklist tasks): `ColMulLimit` (E2),
`ApproxBounded` (E8), `ErrorBounds` (E4′), `PeriodMonoIndep` (E6), `KIndepOfAIndep` (E15),
`ParamGrowth12` (E12), `PeriodIndexBound` (E13).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem natDegree_periodCoeff_zero_left (l : ℕ) [Fintype F] :
    (periodCoeff F 0 l).natDegree = 0 := by
  simp only [periodCoeff, periodTrunc, pow_zero, Polynomial.coeff_one]
  split_ifs <;> simp

variable (F)

/-- E2 (limit form): the column multipliers converge to `β^{q^r}` with `β ≠ 0`. -/
def ColMulLimit : Prop :=
  ∀ (R : KernelRel F) (D g : ℕ), ∃ β : KInf F, β ≠ 0 ∧
    ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r)))

/-- E6: independence of the `x^a H^b` over `A` gives independence of the `x^a H^b θ^μ`
over `F`. -/
def PeriodMonoIndep : Prop :=
  ∀ (R : KernelRel F) (D B T : ℕ),
    (∀ e : R.LowMono D × Fin (B + 1) → A F,
      ∑ y, polynomialMap (e y) * (R.mono y.1 R.x * H ^ (y.2 : ℕ)) = 0 → ∀ y, e y = 0) →
    LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono y.1 R.x * H ^ (y.2.1 : ℕ) * polynomialMap (X ^ (y.2.2 : ℕ)))

/-- E15: independence over `A` gives independence over `k` (clear denominators). -/
def KIndepOfAIndep : Prop :=
  ∀ {ι : Type} [Fintype ι] (v : ι → KInf F),
    (∀ e : ι → A F, ∑ i, polynomialMap (e i) * v i = 0 → ∀ i, e i = 0) →
    letI : Algebra (k F) (KInf F) := fractionAlgebra
    LinearIndependent (k F) v

/-- E11 + E12: the parameter `L` can be chosen so that `ν ≥ q^{⌊L/B⌋}` beats the matrix size. -/
def ParamGrowth12 : Prop :=
  ∀ (s t D B G c₀ c₁ : ℕ), 1 ≤ B → ∃ L₀, ∀ L ≥ L₀,
    (1 + s * L + D * (L + G + 1) ^ D * D ^ t * (B + 1) * (c₁ * (L + G) + c₀ + L + 1)) *
      (D + B) < q F ^ (L / B)

/-- E13: the cutoff `g = L + log_q B + 3` satisfies `ν + 1 ≤ q^g` ([P, (5.10)]). -/
def PeriodIndexBound : Prop :=
  ∀ B L ν : ℕ, 1 ≤ B → ν ≤ B * ∑ i ∈ Finset.range (L + 1), q F ^ i →
    ν + 1 ≤ q F ^ (L + Nat.log (q F) B + 3)

variable {F}

/-- The `X`-degree of a relation. -/
def xDeg {t : ℕ} (P : Polynomial (MvPolynomial (Fin t) (A F))) : ℕ :=
  P.support.sup fun b => (P.coeff b).totalDegree

omit [Fintype F] in
theorem totalDegree_coeff_le_xDeg {t : ℕ} (P : Polynomial (MvPolynomial (Fin t) (A F))) (b : ℕ) :
    (P.coeff b).totalDegree ≤ xDeg P := by
  classical
  by_cases hb : b ∈ P.support
  · exact Finset.le_sup (f := fun b => (P.coeff b).totalDegree) hb
  · rw [Polynomial.notMem_support_iff.mp hb]; simp

/-- The number of rows of the matrix of [P, §5.2] (E11). -/
theorem KernelRel.card_row_le (R : KernelRel F) (L D B T : ℕ) (Γ : Finset ℕ) :
    Fintype.card (R.Row L Γ D B T) ≤
      1 + R.Iplus.card * L + Γ.card * D ^ R.t * (B + 1) * (T + 1) := by
  simp only [KernelRel.Row, KernelRel.PRow, KernelRel.ERow, Fintype.card_sum, Fintype.card_option,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  have h := KernelRel.card_lowMono_le (R := R) D
  have : Γ.card * (Fintype.card (R.LowMono D) * ((B + 1) * (T + 1))) ≤
      Γ.card * D ^ R.t * (B + 1) * (T + 1) := by
    calc Γ.card * (Fintype.card (R.LowMono D) * ((B + 1) * (T + 1)))
        ≤ Γ.card * (D ^ R.t * ((B + 1) * (T + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = _ := by ring
  omega

/-- **[P, Theorem 1.2], `α = 1`.** If the values `x_i = S_1(R_i)` are algebraically
independent over `A` (`hx`, Theorem 1.1) and `H` is transcendental (`hH`), then
`P(x, H) = 0` forces `P = 0`. The remaining inputs are the named propositions above. -/
theorem eq_zero_of_relation_T12 (hCL : ColMulLimit F) (hAB : ApproxBounded F)
    (hEB : ErrorBounds F) (hPMI : PeriodMonoIndep F) (hKA : KIndepOfAIndep F)
    (hPG : ParamGrowth12 F) (hPIB : PeriodIndexBound F)
    {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0)
    (hx : ∀ P₀ : MvPolynomial (Fin t) (A F), MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀) P₀ = 0 → P₀ = 0)
    (hH : ∀ p : Polynomial (A F), p ≠ 0 → p.eval₂ (polynomialMap (F := F)).toRingHom H ≠ 0)
    (P : Polynomial (MvPolynomial (Fin t) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀)) H = 0) : P = 0 := by
  classical
  by_contra hP0
  set x : Fin t → KInf F := fun i => kernelValue (N i) Q h₀
  set φ : A F →+* KInf F := (polynomialMap (F := F)).toRingHom
  set ev := MvPolynomial.eval₂Hom φ x
  have hφinj : Function.Injective φ := polynomialMap_injective
  let Rel : Polynomial (MvPolynomial (Fin t) (A F)) → Prop := fun P' => P' ≠ 0 ∧ P'.eval₂ ev H = 0
  -- lexicographically minimal relation
  have hexD : ∃ D, ∃ P', Rel P' ∧ xDeg P' = D := ⟨_, P, ⟨hP0, hP⟩, rfl⟩
  set D := Nat.find hexD
  have minD : ∀ P', Rel P' → D ≤ xDeg P' := fun P' h => Nat.find_min' hexD ⟨P', h, rfl⟩
  have hexB : ∃ B, ∃ P', Rel P' ∧ xDeg P' = D ∧ P'.natDegree = B := by
    obtain ⟨P', h1, h2⟩ := Nat.find_spec hexD
    exact ⟨_, P', h1, h2, rfl⟩
  set B := Nat.find hexB
  have minB : ∀ P', Rel P' → xDeg P' = D → B ≤ P'.natDegree :=
    fun P' h1 h2 => Nat.find_min' hexB ⟨P', h1, h2, rfl⟩
  obtain ⟨P₁, ⟨hP₁, hrel₁⟩, hD₁, hB₁⟩ := Nat.find_spec hexB
  have hH0 : (H : KInf F) ≠ 0 := by
    have := hH X X_ne_zero
    rwa [eval₂_X] at this
  have hlc : P₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₁
  -- `D ≥ 1`: otherwise `H` would be algebraic
  have hD1 : 1 ≤ D := by
    by_contra h0
    have hcoef : ∀ b, P₁.coeff b = MvPolynomial.C ((P₁.coeff b).coeff 0) := fun b =>
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
        have := totalDegree_coeff_le_xDeg P₁ b; omega)
    set p₀ : Polynomial (A F) := P₁.map MvPolynomial.constantCoeff
    have hp₀ : p₀ ≠ 0 := by
      intro h
      apply hlc
      have : p₀.coeff P₁.natDegree = 0 := by rw [h, coeff_zero]
      rw [coeff_map, MvPolynomial.constantCoeff_eq] at this
      rw [leadingCoeff, hcoef P₁.natDegree, this, map_zero]
    apply hH p₀ hp₀
    rw [← hrel₁, eval₂_eq_sum_range' (n := P₁.natDegree + 1) _ (Nat.lt_succ_self _),
      eval₂_eq_sum_range' (n := P₁.natDegree + 1) _
        (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
    apply Finset.sum_congr rfl
    intro b _
    rw [coeff_map, hcoef b, MvPolynomial.constantCoeff_C, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
  -- `B ≥ 1`: otherwise the `x_i` would be dependent
  have hB1 : 1 ≤ B := by
    by_contra h0
    have hnd : P₁.natDegree = 0 := by omega
    have h0' : MvPolynomial.eval₂ φ x (P₁.coeff 0) = 0 := by
      rw [← hrel₁, eval₂_eq_sum_range' (n := 1) _ (by omega)]
      simp [MvPolynomial.coe_eval₂Hom, ev]
    apply hlc
    rw [leadingCoeff, hnd]
    exact hx _ h0'
  -- the relation as a `KernelRel`
  let R : KernelRel F := ⟨t, N, Q, h₀, hQ, P₁⟩
  have hrel : R.relValue R.x H = 0 := by
    rw [← hrel₁, eval₂_eq_sum, Polynomial.sum_def]
    rfl
  have hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D := fun b => hD₁ ▸ totalDegree_coeff_le_xDeg P₁ b
  have hB : R.P.natDegree ≤ B := hB₁.le
  set cdeg := P₁.support.sup fun b => (P₁.coeff b).support.sup fun m => ((P₁.coeff b).coeff m).natDegree
  have hcdeg : ∀ b m, ((R.P.coeff b).coeff m).natDegree ≤ cdeg := by
    intro b m
    by_cases hb : b ∈ P₁.support
    · refine le_trans ?_ (Finset.le_sup (f := fun b => (P₁.coeff b).support.sup
        fun m => ((P₁.coeff b).coeff m).natDegree) hb)
      by_cases hm : m ∈ (P₁.coeff b).support
      · exact Finset.le_sup (f := fun m => ((P₁.coeff b).coeff m).natDegree) hm
      · show ((P₁.coeff b).coeff m).natDegree ≤ _
        rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    · show ((P₁.coeff b).coeff m).natDegree ≤ _
      rw [Polynomial.notMem_support_iff.mp hb]; simp
  set cbN := ∑ i, coeffBound (N i)
  have hcbN : ∀ i, coeffBound (R.N i) ≤ cbN := fun i =>
    Finset.single_le_sum (f := fun i => coeffBound (N i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hevc : ∀ c : MvPolynomial (Fin t) (A F), ev c = R.evalTw 0 R.x c := fun c => rfl
  -- Lemma 5.2 (1): the `x^a H^b`, `|a| < D`, `b ≤ B`, are independent over `A`
  let toF : R.LowMono D → (Fin t →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm (fun i => (a.1 i : ℕ))
  have hinj : Function.Injective toF := by
    intro a a' h
    apply Subtype.ext
    funext i
    have := congrArg (fun m : Fin t →₀ ℕ => m i) h
    simp only [toF, Finsupp.coe_equivFunOnFinite_symm] at this
    exact Fin.ext this
  have hmonoEv : ∀ (a : R.LowMono D) (c : A F),
      ev (MvPolynomial.monomial (toF a) c) = φ c * R.mono a R.x := by
    intro a c
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hexpA : ∀ e : R.LowMono D × Fin (B + 1) → A F,
      ∑ y, polynomialMap (e y) * (R.mono y.1 R.x * H ^ (y.2 : ℕ)) = 0 → ∀ y, e y = 0 := by
    intro e he
    let Pe : Polynomial (MvPolynomial (Fin t) (A F)) :=
      ∑ y, Polynomial.monomial (y.2 : ℕ) (MvPolynomial.monomial (toF y.1) (e y))
    have hev : Pe.eval₂ ev H = 0 := by
      rw [← he]
      simp only [Pe, eval₂_finsetSum, eval₂_monomial, hmonoEv]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_assoc]
      rfl
    have hcoe : ∀ b, Pe.coeff b = ∑ y, if (y.2 : ℕ) = b then
        MvPolynomial.monomial (toF y.1) (e y) else 0 := by
      intro b
      simp only [Pe]
      rw [finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro y _
      exact Polynomial.coeff_monomial_apply
    have hdeg : xDeg Pe < D := by
      unfold xDeg
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro b _
      rw [hcoe b]
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
      intro y _
      split_ifs
      · refine lt_of_le_of_lt (MvPolynomial.totalDegree_monomial_le _ _) ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact y.1.2
      · simp; omega
    have hPe : Pe = 0 := by
      by_contra h
      exact absurd (minD Pe ⟨h, hev⟩) (not_le.mpr hdeg)
    intro y
    have hco := congrArg (fun P' : Polynomial (MvPolynomial (Fin t) (A F)) =>
      (P'.coeff (y.2 : ℕ)).coeff (toF y.1)) hPe
    simp only [hcoe, MvPolynomial.coeff_sum, coeff_zero] at hco
    rw [Finset.sum_eq_single y] at hco
    · simpa [MvPolynomial.coeff_monomial] using hco
    · intro y' _ hy'
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h2 => absurd (Prod.ext (hinj h2) (Fin.ext h1)) hy'
      · simp
    · intro h; exact absurd (Finset.mem_univ y) h
  -- Lemma 5.2 (2): the `u_b = P_b(x) H^b`, `b ∈ I₊`, are independent over `A`
  have hIpos : ∀ b ∈ R.Iplus, 1 ≤ b := fun b hb => (Finset.mem_filter.mp hb).2
  have hIsupp : ∀ b ∈ R.Iplus, P₁.coeff b ≠ 0 := fun b hb =>
    Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hb).1
  have hIle : ∀ b ∈ R.Iplus, b ≤ B := fun b hb => by
    have := le_natDegree_of_ne_zero (hIsupp b hb)
    rw [hB₁] at this
    exact this
  have huA : ∀ e : {b // b ∈ R.Iplus} → A F,
      ∑ b, polynomialMap (e b) * R.relTerm b = 0 → ∀ b, e b = 0 := by
    intro e he
    let Pe : Polynomial (MvPolynomial (Fin t) (A F)) :=
      ∑ b : {b // b ∈ R.Iplus}, Polynomial.monomial (b.1 - 1) (MvPolynomial.C (e b) * P₁.coeff b)
    have hev : Pe.eval₂ ev H = 0 := by
      have hmul : Pe.eval₂ ev H * H = 0 := by
        rw [← he]
        simp only [Pe, eval₂_finsetSum, eval₂_monomial, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        rw [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, KernelRel.relTerm, ← hevc]
        have : (H : KInf F) ^ b.1 = H ^ (b.1 - 1) * H := by
          rw [← pow_succ, Nat.sub_add_cancel (hIpos b b.2)]
        rw [this]
        show φ (e b) * ev (P₁.coeff b) * H ^ (b.1 - 1) * H = φ (e b) * (ev (P₁.coeff b) * (H ^ (b.1 - 1) * H))
        ring
      exact (mul_eq_zero.mp hmul).resolve_right hH0
    have hcoe : ∀ j, Pe.coeff j = ∑ b : {b // b ∈ R.Iplus}, if b.1 - 1 = j then
        MvPolynomial.C (e b) * P₁.coeff b else 0 := by
      intro j
      simp only [Pe]
      rw [finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro b _
      exact Polynomial.coeff_monomial_apply
    have hxdeg : xDeg Pe ≤ D := by
      unfold xDeg
      apply Finset.sup_le
      intro j _
      rw [hcoe j]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
      split_ifs
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, ← hD₁]
        exact totalDegree_coeff_le_xDeg P₁ b
      · simp
    have hndeg : Pe.natDegree ≤ B - 1 := by
      refine (natDegree_sum_le_of_forall_le _ _ fun b _ => ?_)
      refine (natDegree_monomial_le _).trans ?_
      have := hIle b.1 b.2
      omega
    have hPe : Pe = 0 := by
      by_contra h
      have h1 := minD Pe ⟨h, hev⟩
      have h2 := minB Pe ⟨h, hev⟩ (le_antisymm hxdeg h1)
      omega
    intro b
    have hco := congrArg (fun P' : Polynomial (MvPolynomial (Fin t) (A F)) => P'.coeff (b.1 - 1)) hPe
    simp only [hcoe, coeff_zero] at hco
    rw [Finset.sum_eq_single b] at hco
    · simp only [↓reduceIte] at hco
      have hC : MvPolynomial.C (e b) = (0 : MvPolynomial (Fin t) (A F)) :=
        (mul_eq_zero.mp hco).resolve_right (hIsupp b.1 b.2)
      exact MvPolynomial.C_injective _ _ (hC.trans MvPolynomial.C_0.symm)
    · intro b' _ hb'
      have : ¬ (b'.1 - 1 = b.1 - 1) := by
        intro h
        apply hb'
        apply Subtype.ext
        have := hIpos b'.1 b'.2
        have := hIpos b.1 b.2
        omega
      simp only [this, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hu := hKA (fun b : {b // b ∈ R.Iplus} => R.relTerm b) huA
  have hBI : B ∈ R.Iplus := by
    refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ?_, by omega⟩
    show P₁.coeff B ≠ 0
    have hB' : P₁.natDegree = B := hB₁
    rw [← hB']; exact hlc
  -- the parameters ([P, (5.10)])
  set s := R.Iplus.card
  set G := Nat.log (q F) B + 3
  set c₁ := 2 * D * coeffBound Q + 2 * (2 * D + 1) * (q F - 1)
  set c₀ := cdeg + D * cbN + 2 * (2 * D + 1) * (q F - 1) * (D + 1)
  obtain ⟨L₀, hL₀⟩ := hPG s t D B G c₀ c₁ hB1
  set L := max L₀ 1
  obtain ⟨ν, hνlo, hνhi, hlowI, hsurv⟩ :=
    exists_first_period_survivor (F := F) R.Iplus B L hBI (by omega) hIle
  set g := L + G
  have hg : ν + 1 ≤ q F ^ g := hPIB B L ν hB1 hνhi
  set T := expDeg F D g cdeg cbN (coeffBound R.Q) + L
  have hν : ν ≠ 0 := by
    have := Nat.one_le_pow (L / B) (q F) Fintype.card_pos
    omega
  have hlow : ∀ l < ν, ∀ b ∈ R.P.support, (periodCoeff F b l).natDegree ≤ L := by
    intro l hl b hb
    by_cases hb0 : b = 0
    · subst hb0; rw [natDegree_periodCoeff_zero_left]; omega
    · exact hlowI l hl b (Finset.mem_filter.mpr ⟨hb, by omega⟩)
  have hbig : (R.dim L D (wts F D g) B T + 1) * (D + B) < ν := by
    have hcard : Fintype.card (R.Row L (wts F D g) D B T) ≤
        1 + s * L + (wts F D g).card * D ^ t * (B + 1) * (T + 1) :=
      R.card_row_le L D B T (wts F D g)
    have hdim := R.card_row L D (wts F D g) B T
    have hw := card_wts_le (F := F) D g
    have hTl : T + 1 ≤ c₁ * g + c₀ + L + 1 := by
      have h := expDeg_le_linear (F := F) D g cdeg cbN (coeffBound Q) hD1
      change expDeg F D g cdeg cbN (coeffBound R.Q) ≤ c₁ * g + c₀ at h
      show expDeg F D g cdeg cbN (coeffBound R.Q) + L + 1 ≤ c₁ * g + c₀ + L + 1
      omega
    have hrows : (wts F D g).card * D ^ t * (B + 1) * (T + 1) ≤
        D * (g + 1) ^ D * D ^ t * (B + 1) * (c₁ * g + c₀ + L + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw le_rfl) le_rfl) hTl
    have h2 := hL₀ L (le_max_left _ _)
    calc (R.dim L D (wts F D g) B T + 1) * (D + B)
        ≤ (1 + s * L + D * (g + 1) ^ D * D ^ t * (B + 1) * (c₁ * g + c₀ + L + 1)) * (D + B) :=
          Nat.mul_le_mul_right _ (by omega)
      _ < q F ^ (L / B) := h2
      _ ≤ ν := hνlo
  have hexp := hPMI R D B T hexpA
  obtain ⟨β, hβ, hC⟩ := hCL R D g
  obtain ⟨Y, hY, hXb⟩ := hAB R (R.dim L D (wts F D g) B T)
  obtain ⟨c₀', hE, hL⟩ := hEB R (R.dim L D (wts F D g) B T) g
  exact KernelRel.false_of_engine (R := R) hrel hPdeg hB hcdeg hcbN le_rfl hν hlow hsurv hg hbig
    hu hexp hβ hC hY hXb hE hL

end

end Carlitz
