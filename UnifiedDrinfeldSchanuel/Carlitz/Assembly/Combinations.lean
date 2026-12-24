module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Matrix
public import UnifiedDrinfeldSchanuel.Carlitz.Cancellation.PeriodRows

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Row combinations and the independence inputs of Lemma 2

Every low period coefficient and every early exponential coefficient of the
auxiliary value is an `F`-linear combination of non-target rows, so its
pairing with the cofactor vector vanishes (Note 15, §8). The two block
families entering Lemma 2 are `F`-linearly independent: the period block by
Lemma 1 and the first surviving coefficient, the exponential blocks because
`H` is transcendental (or because there are no exponential rows).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

local instance assemblyFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

omit [Fintype F] in
theorem fractionMap_algebraMap (P : A F) :
    fractionMap (algebraMap (A F) (k F) P) = polynomialMap P := by
  simpa only [map_one, div_one] using fractionMap_algebraMap_div (F := F) P 1

omit [Fintype F] in
theorem algebraMap_smul_eq (P : A F) (y : KInf F) :
    algebraMap (A F) (k F) P • y = polynomialMap P * y := by
  rw [Algebra.smul_def]
  exact congrArg (· * y) (fractionMap_algebraMap P)

namespace AffineData

variable (R : AffineData F)

/-- A polynomial of degree at most `L` without constant term, twisted. -/
theorem periodCoeffMap_eq_sum (r L : ℕ) (P : A F) (hP : P.natDegree ≤ L) (h0 : P.coeff 0 = 0) :
    periodCoeffMap r P = ∑ p : Fin L,
      algebraMap F (KInf F) (P.coeff (p.val + 1)) * periodCoeffMap r (X ^ (p.val + 1)) := by
  conv_lhs => rw [P.as_sum_range' (L + 1) (by omega), Finset.sum_range_succ', h0,
    monomial_zero_right, add_zero, map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun p => periodCoeffMap r (monomial (p + 1) (P.coeff (p + 1))))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← C_mul_X_pow_eq_monomial, map_mul, periodCoeffMap_C]

/-- Low period coefficients are combinations of the period rows. -/
theorem exists_period_combination (L ν g l : ℕ) (hl : l ≠ 0)
    (hdeg : ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L) :
    ∃ α : R.PRow L → F, ∀ n r : ℕ,
      ∑ b ∈ R.Iplus, R.approx b r n * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b l) =
        ∑ x : R.PRow L, algebraMap F (KInf F) (α x) * R.entry L ν g n (Sum.inl (some x)) r := by
  refine ⟨fun x => (periodCoeff F x.1 l).coeff (x.2.val + 1), fun n r => ?_⟩
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort R.Iplus]
  apply Finset.sum_congr rfl
  intro b _
  rw [periodCoeffMap_eq_sum r L _ (hdeg b b.2) (periodCoeff_const_eq_zero _ _ hl),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [entry]
  ring

/-- Early exponential coefficients are combinations of one exponential block. -/
theorem exists_exp_combination (L ν g l t : ℕ) (j : Fin g) (ht : t ≤ R.J)
    (hdeg : ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L) :
    ∃ β : R.ERow L → F, ∀ n r : ℕ,
      polynomialMap ((K F r).eval (Tpow F (n + j.val + 1))) *
        ∑ b ∈ R.I, prefixPow n r ^ b *
          periodCoeffMap r ((R.kernelPoly b).coeff t * periodCoeff F b l) =
        ∑ y : R.ERow L, algebraMap F (KInf F) (β y) * R.entry L ν g n (Sum.inr (j, y)) r := by
  let v (b : {b // b ∈ R.I}) : R.rowSpace L b :=
    ⟨(R.kernelPoly b).coeff t * periodCoeff F b l, R.mem_rowSpace L b t ht _ (hdeg b b.2)⟩
  refine ⟨fun y => (R.rowBasis L y.1).repr (v y.1) y.2, fun n r => ?_⟩
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort R.I, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hv : ((R.kernelPoly b).coeff t * periodCoeff F b l : A F) =
      ∑ a, (R.rowBasis L b).repr (v b) a • (R.rowBasis L b a : A F) := by
    have h := congrArg Subtype.val ((R.rowBasis L b).sum_repr (v b))
    rw [Submodule.coe_sum] at h
    simpa only [Submodule.coe_smul] using h.symm
  rw [hv, map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [periodCoeffMap_smul]
  simp only [entry]
  ring

/-- Pairing with the cofactor vector kills low period coefficients. -/
theorem sum_coeffVec_period_eq_zero (L ν g l n : ℕ) (hl : l ≠ 0)
    (hdeg : ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L) :
    ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
      ∑ b ∈ R.Iplus, R.approx b r.val n * prefixPow n r.val ^ b *
        periodCoeffMap r.val (periodCoeff F b l) = 0 := by
  obtain ⟨α, hα⟩ := R.exists_period_combination L ν g l hl hdeg
  simp_rw [hα, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  have h := R.sum_entry_mul_coeffVec L ν g n (Sum.inl (some x)) (by simp)
  calc
    _ = algebraMap F (KInf F) (α x) *
        ∑ r : Fin (R.dim L g + 1), R.entry L ν g n (Sum.inl (some x)) r.val *
          R.coeffVec L ν g n r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = 0 := by rw [h, mul_zero]

/-- Pairing with the cofactor vector kills early exponential coefficients. -/
theorem sum_coeffVec_exp_eq_zero (L ν g l t n : ℕ) (j : Fin g) (ht : t ≤ R.J)
    (hdeg : ∀ b ∈ R.I, (periodCoeff F b l).natDegree ≤ L) :
    ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
      (polynomialMap ((K F r.val).eval (Tpow F (n + j.val + 1))) *
        ∑ b ∈ R.I, prefixPow n r.val ^ b *
          periodCoeffMap r.val ((R.kernelPoly b).coeff t * periodCoeff F b l)) = 0 := by
  obtain ⟨β, hβ⟩ := R.exists_exp_combination L ν g l t j ht hdeg
  simp_rw [hβ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have h := R.sum_entry_mul_coeffVec L ν g n (Sum.inr (j, y)) (by simp)
  calc
    _ = algebraMap F (KInf F) (β y) *
        ∑ r : Fin (R.dim L g + 1), R.entry L ν g n (Sum.inr (j, y)) r.val *
          R.coeffVec L ν g n r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = 0 := by rw [h, mul_zero]

/-- The period block of Lemma 2 is `F`-linearly independent. -/
theorem linearIndependent_periodBlock (L ν g : ℕ)
    (hind : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.value b * H ^ (b : ℕ)))
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree) :
    LinearIndependent F (fun o : Option (R.PRow L) => R.limitVec L ν g (Sum.inl o)) := by
  obtain ⟨b, hb, hL⟩ := hsurv
  have h := linearIndependent_periodPolynomialRows (F := F) L
    (fun b : {b // b ∈ R.Iplus} => R.value b * H ^ (b : ℕ)) hind
    (fun b => periodCoeff F b ν) ⟨⟨b, hb⟩, hL⟩
  convert h using 1
  funext o
  rcases o with _ | ⟨b, p⟩
  · simp only [limitVec, Option.casesOn'_none, algebraMap_smul_eq]
    rw [← Finset.sum_coe_sort R.Iplus]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp only [limitVec, Option.casesOn'_some, algebraMap_smul_eq]
    ring

/-- The exponential blocks of Lemma 2 are `F`-linearly independent. -/
theorem linearIndependent_expBlock (L : ℕ)
    (hT : Transcendental (k F) (H (F := F)) ∨ ∀ b j, R.s b j = 0) :
    LinearIndependent F (fun y : R.ERow L =>
      H ^ (y.1 : ℕ) * polynomialMap (R.rowBasis L y.1 y.2 : A F)) := by
  classical
  rcases hT with hT | hs
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hsmul (a : F) (x : KInf F) : a • x = algebraMap F (KInf F) a * x := by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    have hpolyC (a : F) : polynomialMap (C a : A F) = algebraMap F (KInf F) a := aeval_C _ _
    let cb (b : {b // b ∈ R.I}) : A F := ∑ a, c ⟨b, a⟩ • (R.rowBasis L b a : A F)
    have hsum : ∑ b : {b // b ∈ R.I}, polynomialMap (cb b) * H ^ (b : ℕ) = 0 := by
      rw [← hc, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro b _
      simp only [cb, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [hsmul, smul_eq_C_mul, map_mul, hpolyC]
      ring
    let p : Polynomial (k F) :=
      ∑ b : {b // b ∈ R.I}, monomial (b : ℕ) (algebraMap (A F) (k F) (cb b))
    have hp : p = 0 := by
      by_contra hne
      apply hT
      refine ⟨p, hne, ?_⟩
      simp only [p, map_sum, aeval_monomial]
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro b _
      change fractionMap (algebraMap (A F) (k F) (cb b)) * H ^ (b : ℕ) = _
      rw [fractionMap_algebraMap]
    have hcb (b : {b // b ∈ R.I}) : cb b = 0 := by
      have h := congrArg (lcoeff (k F) (b : ℕ)) hp
      simp only [p, map_sum, lcoeff_apply, coeff_monomial, map_zero] at h
      rw [Finset.sum_eq_single b (fun b' _ hb' => by
        simp [show (b' : ℕ) ≠ b from fun h' => hb' (Subtype.ext h')]) (by simp)] at h
      exact IsFractionRing.injective (A F) (k F) (by simpa using h)
    intro ⟨b, a⟩
    have hb := hcb b
    have hzero : ∑ a, c ⟨b, a⟩ • R.rowBasis L b a = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul, Submodule.coe_zero] using hb
    exact Fintype.linearIndependent_iff.mp (R.rowBasis L b).linearIndependent _ hzero a
  · have hzero (b : ℕ) : R.kernelPoly b = 0 := by
      simp [kernelPoly, hs]
    have hrank (b : ℕ) : R.rowRank L b = 0 := by
      have hspan : R.rowSpace L b = ⊥ := by
        rw [rowSpace, Submodule.span_eq_bot]
        intro x hx
        simp only [rowGenerators, hzero, coeff_zero, zero_mul, Finset.coe_image] at hx
        obtain ⟨_, _, rfl⟩ := hx
        rfl
      rw [rowRank, hspan, finrank_bot]
    have : IsEmpty (R.ERow L) := ⟨fun ⟨b, a⟩ => (hrank b ▸ a).elim0⟩
    exact linearIndependent_empty_type

end AffineData

end

end Carlitz
