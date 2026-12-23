module

public import Mathlib
public import UnifiedDrinfeldSchanuel.Foundations.Setup

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Completed algebraic closures (task F2) and the `CinfField` API (task F1)

Manuscript line 326: for a Gauss field `L`, `M` is the completion of an algebraic closure of `L`.
Model: `Mathlib/NumberTheory/Padics/Complex.lean`. Mathlib's `IsAlgClosed.of_denseRange` assumes
`CharZero`, so the characteristic-free version is task F2a.

Definitions are frozen (owner). Lemmas: F1 (API), F2a (density), F2b (norm and ultrametric),
F2c (CinfField transfer).
-/

namespace DenisAxSchanuel

universe u

section CinfAPI

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- F1-1. Instances carried by a `CinfField`. -/
theorem CinfField.isUltrametricDist (Fq : Type*) [Field Fq] [Fintype Fq] {K : Type*}
    [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : IsUltrametricDist K :=
  CinfField.ultrametric (Fq := Fq)

theorem CinfField.completeSpace (Fq : Type*) [Field Fq] [Fintype Fq] {K : Type*}
    [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : CompleteSpace K :=
  CinfField.complete (Fq := Fq)

theorem CinfField.isAlgClosed (Fq : Type*) [Field Fq] [Fintype Fq] {K : Type*}
    [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : IsAlgClosed K :=
  CinfField.algClosed (Fq := Fq)

/-! ### Helper lemmas for F1 -/

/-- In an ultrametric normed group, a finite sum of terms of norm `< r` with `0 < r` has
norm `< r`. -/
private lemma norm_sum_lt_of_lt {ι K : Type*} [NormedField K] [IsUltrametricDist K]
    {s : Finset ι} {f : ι → K} {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ < r := h a (Finset.mem_insert_self a t)
    have h2 : ‖∑ i ∈ t, f i‖ < r := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc ‖f a + ∑ i ∈ t, f i‖ ≤ max ‖f a‖ ‖∑ i ∈ t, f i‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < r := max_lt h1 h2

/-- In an ultrametric normed group, if `‖b‖ < ‖a‖` then `‖a + b‖ = ‖a‖`. -/
private lemma norm_add_eq_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  have hle : ‖a + b‖ ≤ ‖a‖ := by
    calc ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖a‖ := max_eq_left (le_of_lt h)
  have hrev : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    have : a = (a + b) + (-b) := by ring
    conv_lhs => rw [this]
    simpa using IsUltrametricDist.norm_add_le_max (a + b) (-b)
  by_cases h1 : ‖a‖ ≤ ‖a + b‖
  · exact le_antisymm hle h1
  · exfalso
    have h2 : ‖a‖ ≤ ‖b‖ := by
      rcases le_max_iff.mp hrev with h3 | h3
      · exact absurd h3 h1
      · exact h3
    exact absurd h2 (not_le.mpr h)

/-- In an ultrametric normed group, a finite sum whose terms all have norm strictly smaller
than the norm of a distinguished term whose norm is positive has the norm of that term. -/
private lemma norm_sum_eq_of_unique_max {ι K : Type*} [NormedField K] [IsUltrametricDist K]
    {s : Finset ι} {f : ι → K} {i0 : ι} (hi0 : i0 ∈ s)
    (h : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) (hpos : 0 < ‖f i0‖) :
    ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  classical
  have hsum : ∑ i ∈ s, f i = f i0 + ∑ i ∈ s.erase i0, f i := by
    rw [← Finset.add_sum_erase _ _ hi0]
  rw [hsum]
  apply norm_add_eq_of_lt
  exact norm_sum_lt_of_lt hpos
    (fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))

/-- Norm of powers of `θ`. -/
private lemma norm_theta_pow (k : ℕ) :
    ‖theta Fq K ^ k‖ = (Fintype.card Fq : ℝ) ^ k := by
  rw [norm_pow, CinfField.norm_theta]

/-- The image in `K` of a polynomial is the sum of its terms `c_i θ^i`. -/
private lemma algebraMap_polynomial_eq_sum (P : Polynomial Fq) :
    algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) P)
      = ∑ i ∈ P.support,
          algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (P.coeff i)) *
            theta Fq K ^ i := by
  conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq P]
  rw [Polynomial.sum]
  simp only [map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C (P.coeff i))
      = algebraMap Fq (RatFunc Fq) (P.coeff i) := by
    simp
  rw [hC, RatFunc.algebraMap_X]
  rfl

/-- Norm of a single term `c θ^i` with `c ∈ 𝔽_q^×`. -/
private lemma norm_term (i : ℕ) (c : Fq) (hc : c ≠ 0) :
    ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * theta Fq K ^ i‖
      = (Fintype.card Fq : ℝ) ^ i := by
  rw [norm_mul, CinfField.norm_const c hc, one_mul, norm_theta_pow]

variable (Fq) in
/-- F1-2. A `CinfField` is nontrivially normed (`‖θ‖ = q > 1`). -/
theorem CinfField.one_lt_norm_theta : 1 < ‖theta Fq K‖ := by
  rw [CinfField.norm_theta]
  exact_mod_cast Fintype.one_lt_card

/-- F1-3. `‖P(θ)‖ = q^{deg P}` for nonzero `P ∈ 𝔽_q[θ]`. -/
theorem CinfField.norm_algebraMap_polynomial (P : Polynomial Fq) (hP : P ≠ 0) :
    ‖algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) P)‖ =
      (Fintype.card Fq : ℝ) ^ P.natDegree := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  rw [algebraMap_polynomial_eq_sum]
  have hmem0 : P.natDegree ∈ P.support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.mem_support_iff.mp hmem0
  have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have h0 : ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (P.coeff P.natDegree)) *
      theta Fq K ^ P.natDegree‖ = (Fintype.card Fq : ℝ) ^ P.natDegree :=
    norm_term P.natDegree (P.coeff P.natDegree) hlead
  rw [← h0]
  refine norm_sum_eq_of_unique_max hmem0 ?_ ?_
  · intro i hi hne
    rw [norm_term i (P.coeff i) (Polynomial.mem_support_iff.mp hi), h0]
    have hlt : i < P.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) hne
    exact pow_lt_pow_right₀ hq hlt
  · rw [h0]
    exact pow_pos (by linarith) _

/-- F1-4. `‖f‖ = q^{intDegree f}` for nonzero `f ∈ k`. -/
theorem CinfField.norm_algebraMap_ratFunc (f : RatFunc Fq) (hf : f ≠ 0) :
    ‖algebraMap (RatFunc Fq) K f‖ = (Fintype.card Fq : ℝ) ^ f.intDegree := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, norm_div, CinfField.norm_algebraMap_polynomial f.num hnum,
      CinfField.norm_algebraMap_polynomial f.denom hden]
  rw [RatFunc.intDegree]
  have hq0 : (Fintype.card Fq : ℝ) ≠ 0 := by
    have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [zpow_sub₀ hq0]
  norm_cast

/-- F1-5. Elements of a finite field (embedded through `k`) have norm one, and roots of unity
in `K` have norm one. -/
theorem CinfField.norm_eq_one_of_pow_eq_one {x : K} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    ‖x‖ = 1 := by
  have h : ‖x‖ ^ n = 1 := by rw [← norm_pow, hx, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) (Nat.pos_iff_ne_zero.mp hn)).mp h

end CinfAPI

section Closure

variable (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]

/-- The algebraic closure of `L`, normed by the spectral norm. -/
def AlgClosureN : Type u := AlgebraicClosure L

noncomputable instance : Field (AlgClosureN L) := inferInstanceAs (Field (AlgebraicClosure L))
noncomputable instance : Algebra L (AlgClosureN L) :=
  inferInstanceAs (Algebra L (AlgebraicClosure L))
instance : Algebra.IsAlgebraic L (AlgClosureN L) :=
  inferInstanceAs (Algebra.IsAlgebraic L (AlgebraicClosure L))
instance : IsAlgClosed (AlgClosureN L) := inferInstanceAs (IsAlgClosed (AlgebraicClosure L))
noncomputable instance : NormedField (AlgClosureN L) :=
  spectralNorm.normedField L (AlgClosureN L)

/-- `M = \widehat{\bar L}`: the completion of the algebraic closure. -/
def CompletedAlgCl : Type u := UniformSpace.Completion (AlgClosureN L)

noncomputable instance : NormedField (CompletedAlgCl L) :=
  inferInstanceAs (NormedField (UniformSpace.Completion (AlgClosureN L)))
instance : CompleteSpace (CompletedAlgCl L) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (AlgClosureN L)))

/-- `L → M`. -/
noncomputable def toCompletedAlgCl : L →+* CompletedAlgCl L :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap L (AlgClosureN L))

noncomputable instance : Algebra L (CompletedAlgCl L) := (toCompletedAlgCl L).toAlgebra

variable {L}

/-- Helper for F2a (positive characteristic). A complete ultrametric field carrying a dense
algebraically closed subfield is perfect: Frobenius is surjective. The argument approximates a
`p`-th root in the dense subfield and uses `(x - y)^p = x^p - y^p` plus completeness. -/
private lemma perfectField_of_denseRange_charP {K E : Type*} [Field K]
    [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E] [Algebra K E]
    (hd : DenseRange (algebraMap K E)) [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP E p] :
    PerfectField E := by
  have hsurj : Function.Surjective (frobenius E p) := by
    intro y
    -- approximations of `y` by elements of the image of `K`
    have hex : ∀ n : ℕ, ∃ k : K, ‖algebraMap K E k - y‖ < (1 : ℝ) / (n + 1) := by
      intro n
      obtain ⟨k, hk⟩ :=
        Metric.denseRange_iff.mp hd y (1 / (n + 1 : ℝ)) (by positivity)
      have hk' : dist (algebraMap K E k) y < 1 / (n + 1 : ℝ) := by
        rw [dist_comm]
        exact hk
      exact ⟨k, by rwa [dist_eq_norm] at hk'⟩
    choose k hk using hex
    -- `p`-th roots in the algebraically closed field `K`
    have hroot : ∀ n : ℕ, ∃ a : K, a ^ p = k n := by
      intro n
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hdeg : (Polynomial.X ^ p - Polynomial.C (k n) : Polynomial K).degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C hp0]
        intro h
        have h0 : p = 0 := WithBot.coe_eq_coe.mp (h.trans (WithBot.coe_zero).symm)
        exact (Fact.out : p.Prime).ne_zero h0
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C (k n)) hdeg
      refine ⟨a, ?_⟩
      have h1 : a ^ p - k n = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow] using ha
      exact sub_eq_zero.mp h1
    choose a ha using hroot
    have hxp : ∀ n : ℕ, (algebraMap K E (a n)) ^ p = algebraMap K E (k n) := by
      intro n
      rw [← map_pow, ha n]
    -- the approximants converge to `y`
    have hz : Filter.Tendsto (fun n => algebraMap K E (k n)) Filter.atTop (nhds y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hb : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hb
      rw [dist_eq_norm]
      exact (hk n).le
    -- the `p`-th roots form a Cauchy sequence
    have hcauchy : CauchySeq (fun n => algebraMap K E (a n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hεp : 0 < ε ^ p := pow_pos hε p
      obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / ε ^ p)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hbound : ∀ r : ℕ, N ≤ r → (1 : ℝ) / (r + 1) < ε ^ p := by
        intro r hr
        have hNlt : (1 : ℝ) / ε ^ p < (N : ℝ) + 1 := by
          have := hN
          push_cast
          linarith
        have hle : (N : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hr
        have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hinv : (1 : ℝ) / ε ^ p < (r : ℝ) + 1 := lt_of_lt_of_le hNlt hle
        rw [div_lt_iff₀ hεp] at hinv
        rw [div_lt_iff₀ hr_pos]
        nlinarith [hinv]
      have hNm : (1 : ℝ) / (m + 1) < ε ^ p := hbound m hm
      have hNn : (1 : ℝ) / (n + 1) < ε ^ p := hbound n hn
      have hzm : ‖algebraMap K E (k m) - y‖ < 1 / (m + 1) := hk m
      have hzn : ‖algebraMap K E (k n) - y‖ < 1 / (n + 1) := hk n
      have hsub : ‖algebraMap K E (k m) - algebraMap K E (k n)‖ < ε ^ p := by
        have htri : algebraMap K E (k m) - algebraMap K E (k n) =
            (algebraMap K E (k m) - y) + (y - algebraMap K E (k n)) := by ring
        rw [htri]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · exact lt_trans hzm hNm
        · rw [norm_sub_rev]
          exact lt_trans hzn hNn
      have hpow : ‖algebraMap K E (a m) - algebraMap K E (a n)‖ ^ p < ε ^ p := by
        rw [← norm_pow]
        have h1 : (algebraMap K E (a m) - algebraMap K E (a n)) ^ p =
            algebraMap K E (a m) ^ p - algebraMap K E (a n) ^ p :=
          sub_pow_char (algebraMap K E (a m)) (algebraMap K E (a n))
        rw [h1, hxp m, hxp n]
        exact hsub
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ p hε.le hpow
    -- passing to the limit
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨x, ?_⟩
    have h1 : Filter.Tendsto (fun n => (algebraMap K E (a n)) ^ p) Filter.atTop (nhds (x ^ p)) :=
      hx.pow p
    have h2 : Filter.Tendsto (fun n => (algebraMap K E (a n)) ^ p) Filter.atTop (nhds y) := by
      simp_rw [hxp]
      exact hz
    have hxp_eq : x ^ p = y := tendsto_nhds_unique h1 h2
    change x ^ p = y
    exact hxp_eq
  haveI : IsReduced E := inferInstance
  haveI : PerfectRing E p := PerfectRing.ofSurjective E p hsurj
  exact PerfectRing.toPerfectField E p

/-- Helper for F2a: the `CharZero`-free version of Mathlib's `IsAlgClosed.of_denseRange`, with
`CharZero` replaced by `PerfectField` (so that every irreducible polynomial is separable).
Proof copied from `Mathlib/Analysis/Normed/Field/Dense.lean` (Jiedong Jiang, Apache 2.0) and
adapted: the single use of `Irreducible.separable` is replaced by
`PerfectField.separable_of_irreducible`. -/
private lemma isAlgClosed_of_denseRange_of_perfect {K E : Type*} [Field K]
    [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E] [Algebra K E]
    (hd : DenseRange (algebraMap K E)) [IsAlgClosed K] [PerfectField E] : IsAlgClosed E := by
  -- Fix any monic irreducible polynomial `f` in `E`.
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fnatdeg0 : f.natDegree ≠ 0 := (Irreducible.natDegree_pos firr).ne'
  let F := f.SplittingField
  let : NormedField F := spectralNorm.normedField E F
  let : NormedAlgebra E F := spectralNorm.normedAlgebra E F
  let a := Polynomial.rootOfSplits (Polynomial.SplittingField.splits f)
      (by simpa using Polynomial.degree_ne_of_natDegree_ne fnatdeg0)
  have fa0 : f.aeval a = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact Polynomial.eval_rootOfSplits (Polynomial.SplittingField.splits f)
      (by simpa using Polynomial.degree_ne_of_natDegree_ne fnatdeg0)
  classical
    let S : Finset F := {x ∈ (f.rootSet F).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x => ‖a - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : F, IsConjRoot E a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x => ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [minpoly.eq_of_irreducible_of_monic firr fa0 fmon, Finset.mem_filter,
        Set.mem_toFinset, S]
      rw [← (isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩)]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
      Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩,
          ← minpoly.eq_of_irreducible_of_monic firr fa0 fmon] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd fmon hε
  let ⟨b, hb, hab⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff
      (by simpa [Polynomial.map_map] using (IsAlgClosed.splits g).map ((algebraMap E F).comp _))
  have hab : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [fnatdeg0]
    · positivity
  have bbot : b ∈ (⊥ : IntermediateField E F) := by
    rw [Polynomial.aroots_def, Polynomial.Splits.roots_map ((IsAlgClosed.splits g).map _),
        Multiset.mem_map] at hb
    obtain ⟨bCp, _, hbCp⟩ := hb
    rw [IntermediateField.mem_bot]
    exact ⟨bCp, hbCp⟩
  simp only [Polynomial.mem_roots', ne_eq, Polynomial.map_eq_zero, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap] at hb
  have abot : a ∈ (⊥ : IntermediateField E F) := by
    have masp : ((minpoly E a).map (algebraMap E F)).Splits := by
      simpa [minpoly.eq_of_irreducible_of_monic firr fa0 fmon] using
        (Polynomial.SplittingField.splits f)
    simpa [IntermediateField.adjoin_simple_eq_bot_iff.mpr bbot] using
      IsKrasner.krasner
        (PerfectField.separable_of_irreducible (minpoly.irreducible ⟨f, fmon, fa0⟩))
        masp ⟨(g.map _), gmon.map _, hb.2⟩ fun a' h1 h2 ↦ lt_of_lt_of_le hab (norm_sub_le a' h1 h2)
  obtain ⟨aCp, haCp⟩ := IntermediateField.mem_bot.mp abot
  use aCp
  apply_fun algebraMap E F
  · rwa [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, haCp, map_zero]
  · exact RingHom.injective _

/-- F2a. Characteristic-free density criterion: an algebraically closed dense subfield of a
complete ultrametric nontrivially normed field forces algebraic closedness (BGR 3.4.1/6, or
continuity of roots / Krasner; Mathlib only has the `CharZero` case). -/
theorem isAlgClosed_of_denseRange' {K E : Type*} [Field K] [NontriviallyNormedField E]
    [CompleteSpace E] [IsUltrametricDist E] [Algebra K E] (hd : DenseRange (algebraMap K E))
    [IsAlgClosed K] : IsAlgClosed E := by
  by_cases hchar : CharZero E
  · haveI : PerfectField E := PerfectField.ofCharZero
    exact isAlgClosed_of_denseRange_of_perfect hd
  · obtain ⟨p, hp⟩ := ExpChar.exists E
    cases hp with
    | zero => exact (hchar ‹CharZero E›).elim
    | prime hprime =>
        haveI : Fact p.Prime := ⟨hprime⟩
        haveI : PerfectField E := perfectField_of_denseRange_charP hd p
        exact isAlgClosed_of_denseRange_of_perfect hd

/-- F2b-1. The embedding `L → M` is an isometry. -/
theorem norm_toCompletedAlgCl (x : L) : ‖toCompletedAlgCl L x‖ = ‖x‖ := by
  change ‖(algebraMap L (AlgClosureN L) x : UniformSpace.Completion (AlgClosureN L))‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe]
  exact spectralNorm_extends (K := L) (L := AlgClosureN L) x

/-- F2b-2. `M` is ultrametric. -/
theorem isUltrametricDist_completedAlgCl : IsUltrametricDist (CompletedAlgCl L) := by
  change IsUltrametricDist (UniformSpace.Completion (AlgClosureN L))
  rw [IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]
  intro x y
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro a b
    have hna : IsNonarchimedean (spectralNorm L (AlgClosureN L)) :=
      isNonarchimedean_spectralNorm (K := L) (L := AlgClosureN L)
    have hab := hna a b
    rw [← UniformSpace.Completion.coe_add]
    simp only [UniformSpace.Completion.norm_coe]
    exact hab

/-- F2b-3. `M` is algebraically closed (from F2a). -/
theorem isAlgClosed_completedAlgCl : IsAlgClosed (CompletedAlgCl L) := by
  haveI hUltra : IsUltrametricDist (CompletedAlgCl L) := isUltrametricDist_completedAlgCl
  obtain ⟨x, hx⟩ := (inferInstance : NontriviallyNormedField L).non_trivial
  have hnt : ∃ z : CompletedAlgCl L, 1 < ‖z‖ := by
    refine ⟨toCompletedAlgCl L x, ?_⟩
    rwa [norm_toCompletedAlgCl]
  letI : NontriviallyNormedField (CompletedAlgCl L) :=
    { (inferInstance : NormedField (CompletedAlgCl L)) with non_trivial := hnt }
  letI : Algebra (AlgClosureN L) (CompletedAlgCl L) :=
    (UniformSpace.Completion.coeRingHom (α := AlgClosureN L)).toAlgebra
  have hd : DenseRange (algebraMap (AlgClosureN L) (CompletedAlgCl L)) := by
    change DenseRange ((↑) : AlgClosureN L → UniformSpace.Completion (AlgClosureN L))
    exact UniformSpace.Completion.denseRange_coe
  exact isAlgClosed_of_denseRange' (K := AlgClosureN L) (E := CompletedAlgCl L) hd

/-- F2c. If `L` is a `k`-algebra with `‖θ‖ = q` and `‖c‖ = 1` on `𝔽_q^×`, then `M` with the
induced `k`-algebra structure is a `CinfField`. -/
theorem cinfField_completedAlgCl {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (RatFunc Fq) L]
    (hθ : ‖theta Fq L‖ = (Fintype.card Fq : ℝ))
    (hc : ∀ c : Fq, c ≠ 0 → ‖algebraMap (RatFunc Fq) L (algebraMap Fq (RatFunc Fq) c)‖ = 1) :
    letI : Algebra (RatFunc Fq) (CompletedAlgCl L) :=
      ((toCompletedAlgCl L).comp (algebraMap (RatFunc Fq) L)).toAlgebra
    CinfField Fq (CompletedAlgCl L) := by
  letI : Algebra (RatFunc Fq) (CompletedAlgCl L) :=
    ((toCompletedAlgCl L).comp (algebraMap (RatFunc Fq) L)).toAlgebra
  refine ⟨isUltrametricDist_completedAlgCl, inferInstance,
    isAlgClosed_completedAlgCl, ?_, ?_⟩
  · change ‖algebraMap (RatFunc Fq) (CompletedAlgCl L) RatFunc.X‖ = _
    rw [show algebraMap (RatFunc Fq) (CompletedAlgCl L) RatFunc.X =
      toCompletedAlgCl L (algebraMap (RatFunc Fq) L RatFunc.X) from rfl]
    rw [norm_toCompletedAlgCl]
    exact hθ
  · intro c hc0
    change ‖algebraMap (RatFunc Fq) (CompletedAlgCl L)
      (algebraMap Fq (RatFunc Fq) c)‖ = 1
    rw [show algebraMap (RatFunc Fq) (CompletedAlgCl L)
        (algebraMap Fq (RatFunc Fq) c) =
      toCompletedAlgCl L (algebraMap (RatFunc Fq) L
        (algebraMap Fq (RatFunc Fq) c)) from rfl]
    rw [norm_toCompletedAlgCl]
    exact hc c hc0

end Closure

end DenisAxSchanuel
