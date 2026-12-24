module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Engine
public import UnifiedDrinfeldSchanuel.Carlitz.Polynomial.MinimalPeriodDegree
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTranscendence

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # From a minimal period relation to the engine (Note 15, §3)

A relation `P(e, H) = 0` whose `e`-exponents are `0` or powers of `q` is turned
into `AffineData` by clearing denominators. Taking `P` of least `H`-degree gives
Lemma 1, so the cancellation engine applies. With constant coefficients the
same argument proves that `H` is transcendental (C20).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open scoped nonZeroDivisors

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance linFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

/-- Affine Frobenius exponents. -/
def AffineExponent (F : Type*) [Fintype F] (j : ℕ) : Prop := j = 0 ∨ ∃ i, j = q F ^ i

omit [Fintype F] in
theorem fractionMap_eq_algebraMap (c : k F) : fractionMap c = algebraMap (k F) (KInf F) c := rfl

/-- A polynomial with affine Frobenius support is `c₀ + ∑_{i ≤ D} c_{q^i} X^{q^i}`. -/
theorem eq_affine_expansion (p : Polynomial (k F)) (D : ℕ) (hD : p.natDegree ≤ D)
    (hp : ∀ j, p.coeff j ≠ 0 → AffineExponent F j) :
    p = C (p.coeff 0) + ∑ i ∈ Finset.range (D + 1), C (p.coeff (q F ^ i)) * X ^ (q F ^ i) := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  have hinj : Function.Injective (fun i : ℕ => q F ^ i) := Nat.pow_right_injective hq
  ext n
  simp only [coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hn : n = 0
  · subst hn
    rw [Finset.sum_eq_zero (fun i _ => by simp [(pow_pos (by omega : 0 < q F) i).ne])]
    simp
  · simp only [hn, ↓reduceIte, zero_add]
    by_cases hc : p.coeff n = 0
    · rw [hc, Finset.sum_eq_zero]
      intro i _
      by_cases h : n = q F ^ i
      · subst h; simp [hc]
      · simp [h]
    · obtain (h0 | ⟨i0, rfl⟩) := hp n hc
      · exact absurd h0 hn
      have hi0 : i0 ∈ Finset.range (D + 1) := by
        have h1 : q F ^ i0 ≤ D := (le_natDegree_of_ne_zero hc).trans hD
        have h2 : i0 < q F ^ i0 := Nat.lt_pow_self (by omega)
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single i0]
      · simp
      · intro i _ hi
        simp [show q F ^ i0 ≠ q F ^ i from fun e => hi (hinj e).symm]
      · intro h; exact absurd hi0 h

/-- The aligned evaluation of an affine polynomial. -/
theorem aeval_affine_expansion (p : Polynomial (k F)) (D : ℕ) (hD : p.natDegree ≤ D)
    (hp : ∀ j, p.coeff j ≠ 0 → AffineExponent F j) (x : KInf F) :
    aeval x p = fractionMap (p.coeff 0) +
      ∑ i ∈ Finset.range (D + 1), fractionMap (p.coeff (q F ^ i)) * x ^ (q F ^ i) := by
  conv_lhs => rw [eq_affine_expansion p D hD hp]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, fractionMap_eq_algebraMap]

omit [Fintype F] in
theorem aevalTower_eq_sum (e x : KInf F) (P : Polynomial (Polynomial (k F))) (s : Finset ℕ)
    (hs : P.support ⊆ s) :
    aevalTower (aeval e) x P = ∑ b ∈ s, aeval e (P.coeff b) * x ^ b := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aevalTower_C, aevalTower_X]
  apply Finset.sum_subset hs
  intro b _ hb
  rw [notMem_support_iff.mp hb, map_zero, zero_mul]

/-- Note 15, §§3–10: an affine period relation between `e` and `H` is impossible,
provided `H` is transcendental or the relation has no exponential part. -/
theorem false_of_periodRelation {allowed : ℕ → Prop}
    (hallowed : ∀ j, allowed j → AffineExponent F j)
    (hex : ∃ P : Polynomial (Polynomial (k F)),
      PeriodRelation allowed (expOne (F := F)) (H (F := F)) P)
    (hT : Transcendental (k F) (H (F := F)) ∨ ∀ j, allowed j → j = 0) : False := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  -- A relation of least `H`-degree.
  have hexN : ∃ N, ∃ P : Polynomial (Polynomial (k F)), PeriodRelation allowed (expOne (F := F)) (H (F := F)) P ∧
      P.natDegree = N := by
    obtain ⟨P, hP⟩ := hex
    exact ⟨_, P, hP, rfl⟩
  obtain ⟨P, hP, hPdeg⟩ := Nat.find_spec hexN
  have hmin : ∀ Q : Polynomial (Polynomial (k F)), PeriodRelation allowed (expOne (F := F)) (H (F := F)) Q →
      P.natDegree ≤ Q.natDegree := fun Q hQ => hPdeg ▸ Nat.find_min' hexN ⟨Q, hQ, rfl⟩
  have hlin := linearIndependent_of_leastPeriodRelation H_ne_zero hP hmin
  have hP0 : P ≠ 0 := hP.1
  -- The relation involves `H`, since `e` is transcendental.
  have hpos : 0 < P.natDegree := by
    by_contra h
    have hdeg : P.natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hdeg
    have hc : P.coeff 0 ≠ 0 := by
      intro hz; apply hP0; rw [hC, hz, C_0]
    apply transcendental_expOne (F := F)
    refine ⟨P.coeff 0, hc, ?_⟩
    have h := hP.2.1
    rw [hC, aevalTower_C] at h
    exact h
  -- Clear denominators.
  set D := ∑ b ∈ Finset.range (P.natDegree + 1), (P.coeff b).natDegree
  have hDle (b : ℕ) : (P.coeff b).natDegree ≤ D := by
    by_cases hb : b ≤ P.natDegree
    · exact Finset.single_le_sum (f := fun b => (P.coeff b).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; exact Nat.zero_le _
  obtain ⟨δ, hδ⟩ := IsLocalization.exist_integer_multiples (A F)⁰
    (Finset.range (P.natDegree + 1) ×ˢ Finset.range (D + 1)) (fun bj => (P.coeff bj.1).coeff bj.2)
  have hint (b j : ℕ) : IsLocalization.IsInteger (A F) (δ • (P.coeff b).coeff j) := by
    by_cases hbj : b ≤ P.natDegree ∧ j ≤ D
    · exact hδ (b, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩)
    · have hz : (P.coeff b).coeff j = 0 := by
        rcases not_and_or.mp hbj with hb | hj
        · rw [coeff_eq_zero_of_natDegree_lt (p := P) (n := b) (by omega)]; simp
        · exact coeff_eq_zero_of_natDegree_lt (by have := hDle b; omega)
      rw [hz, smul_zero]
      exact ⟨0, map_zero _⟩
  choose a ha using fun b j => RingHom.mem_rangeS.mp (hint b j)
  set δA : A F := (δ : A F)
  have hδ0 : δA ≠ 0 := nonZeroDivisors.ne_zero δ.property
  have hsmul (c : k F) : δ • c = algebraMap (A F) (k F) δA * c := by
    rw [Submonoid.smul_def, Algebra.smul_def]
  have hpa (b j : ℕ) : polynomialMap (a b j) =
      polynomialMap δA * fractionMap ((P.coeff b).coeff j) := by
    rw [← fractionMap_algebraMap, ha, hsmul, map_mul, fractionMap_algebraMap]
  let R : AffineData F :=
    ⟨P.support.filter (0 < ·), D, fun b => a b 0, fun b i => a b (q F ^ i)⟩
  have hval (b : ℕ) : R.value b = polynomialMap δA * aeval expOne (P.coeff b) := by
    rw [aeval_affine_expansion (P.coeff b) D (hDle b)
      (fun j hj => hallowed j (hP.2.2 b j hj)) expOne]
    simp only [AffineData.value, R, hpa, mul_add, Finset.mul_sum, mul_assoc]
  have hI : P.support ⊆ R.I := by
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hb'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, hb'⟩)
  have hrel : ∑ b ∈ R.I, R.value b * H ^ b = 0 := by
    have h := hP.2.1
    rw [aevalTower_eq_sum _ _ P R.I hI] at h
    simp only [hval, mul_assoc, ← Finset.mul_sum, h, mul_zero]
  have hδmap : polynomialMap δA ≠ 0 := polynomialMap_ne_zero hδ0
  have hind : LinearIndependent (k F)
      (fun b : {b // b ∈ R.Iplus} => R.value b * H ^ (b : ℕ)) := by
    let ψ : {b // b ∈ R.Iplus} ≃ {b // b ∈ P.support ∧ 0 < b} :=
      Equiv.subtypeEquivRight (fun b => Finset.mem_filter)
    have h1 := hlin.comp ψ ψ.injective
    have h2 := h1.map' (LinearMap.mulLeft (k F) (polynomialMap δA))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hδmap))
    convert h2 using 1
    funext b
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, hval, ψ,
      Equiv.subtypeEquivRight_apply_coe]
    ring
  have hT' : Transcendental (k F) (H (F := F)) ∨ ∀ b i, R.s b i = 0 := by
    rcases hT with hT | hT
    · exact Or.inl hT
    · refine Or.inr fun b i => ?_
      have hz : (P.coeff b).coeff (q F ^ i) = 0 := by
        by_contra hne
        have := hT _ (hP.2.2 b _ hne)
        exact (pow_pos (by omega : 0 < q F) i).ne' this
      apply IsFractionRing.injective (A F) (k F)
      change algebraMap (A F) (k F) (a b (q F ^ i)) = _
      rw [ha, hz, smul_zero, map_zero]
  have h0 : 0 ∉ R.Iplus := by simp [R]
  have hne : R.Iplus.Nonempty :=
    ⟨P.natDegree, Finset.mem_filter.mpr ⟨natDegree_mem_support_of_ne_zero hP0, hpos⟩⟩
  exact R.false_of_relation h0 hne hrel hind hT'

/-- **C20.** The normalized reciprocal Carlitz period is transcendental over `k`. -/
theorem transcendental_H : Transcendental (k F) (H (F := F)) := by
  rintro ⟨p, hp0, hp⟩
  apply false_of_periodRelation (F := F) (allowed := fun j => j = 0) (fun j hj => Or.inl hj) _
    (Or.inr fun j hj => hj)
  refine ⟨p.map C, ?_, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff C_injective).mpr hp0
  · rw [aevalTower_eq_sum _ _ _ _ (support_map_subset C p)]
    simp only [coeff_map, aeval_C]
    rw [← hp, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  · intro b j hj
    rw [coeff_map, coeff_C] at hj
    by_contra h
    simp [h] at hj

end

end Carlitz
