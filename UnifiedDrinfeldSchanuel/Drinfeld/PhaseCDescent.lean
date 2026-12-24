module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCJoint

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C wave 3: descent through `columns_core` (opus-c4d)

Generic pieces of the descent packages `columns_rel_descent` / `columns_arith_descent_J`
(`Drinfeld/PhaseC.lean`, section `ColumnsProofs`; preprint §`sec:galois`, proof of
Proposition `columns`).

* `algebraicIndependent_laurent_restrict_aux`: restriction of Laurent-series independence along
  a field embedding (converse of `algebraicIndependent_laurent_extend`).
* `columns_descent_generic`: for modules defined over a finitely generated subfield `K₀` of an
  ambient field `L` satisfying the hypotheses of `columns_core`, and division towers in `L`
  above points of `K₀`, the column series of the towers are algebraically independent over
  `M(t)`, `M` the relative algebraic closure of `K₀` in `L`. Route: the towers are algebraic
  over `K₀`, `M` embeds into `AlgebraicClosure K₀` over `K₀` (`IsAlgClosed.lift`), apply
  `columns_core` with Tate bases from `exists_tateBasis` and restrict.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Generic

/-- Restriction of Laurent-series independence along a field embedding `M → Ω`. -/
theorem algebraicIndependent_laurent_restrict_aux {M Ω ι : Type*} [Field M] [Field Ω]
    [Algebra M Ω] (f : ι → PowerSeries M)
    (hf : AlgebraicIndependent (RatFunc Ω)
      (fun i => (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.map (algebraMap M Ω) (f i)) :
        LaurentSeries Ω))) :
    AlgebraicIndependent (RatFunc M)
      (fun i => (HahnSeries.ofPowerSeries ℤ M (f i) : LaurentSeries M)) := by
  have hinjΩ : Function.Injective (algebraMap (Polynomial Ω) (RatFunc Ω)) :=
    IsFractionRing.injective _ _
  have hΩ := hf.restrictScalars hinjΩ
  have hM : AlgebraicIndependent (Polynomial M)
      (fun i => (HahnSeries.ofPowerSeries ℤ M (f i) : LaurentSeries M)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    rw [lext_aeval_poly] at hP
    have hP' : MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom f P = 0 :=
      HahnSeries.ofPowerSeries_injective (by rw [hP, map_zero])
    set φ : Polynomial M →+* Polynomial Ω := Polynomial.mapRingHom (algebraMap M Ω)
    have hφ : Function.Injective φ := Polynomial.map_injective _ (algebraMap M Ω).injective
    have key : MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
        (fun i => PowerSeries.map (algebraMap M Ω) (f i)) (MvPolynomial.map φ P) =
        PowerSeries.map (algebraMap M Ω)
          (MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom f P) := by
      rw [MvPolynomial.eval₂_map, ← RingHom.coe_coe (PowerSeries.map (algebraMap M Ω)) ,
        MvPolynomial.hom_eval₂]
      congr 1
      refine RingHom.ext fun p => ?_
      simp [φ, Polynomial.polynomial_map_coe]
    have h0 : MvPolynomial.map φ P = 0 := by
      refine (algebraicIndependent_iff.1 hΩ) _ ?_
      rw [lext_aeval_poly, key, hP', map_zero, map_zero]
    exact MvPolynomial.map_injective φ hφ (by rw [h0, map_zero])
  have : Algebra.IsAlgebraic (Polynomial M) (RatFunc M) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial M))
  exact hM.extendScalars (RatFunc M)

/-- Ring homomorphisms commute with column series. -/
theorem colSeq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q len r : ℕ)
    (x : ℕ → R) (idx : Fin len × Fin r) :
    PowerSeries.map f (colSeq Q len r x idx) = colSeq Q len r (fun b => f (x b)) idx := by
  obtain ⟨a, j⟩ := idx
  ext b
  simp [colSeq, PowerSeries.coeff_map]

/-- `K₀`-algebra homomorphisms commute with `evalAdd`. -/
theorem evalAdd_algHom {K₀ E₁ E₂ : Type*} [Field K₀] [Field E₁] [Field E₂] [Algebra K₀ E₁]
    [Algebra K₀ E₂] (f : E₁ →ₐ[K₀] E₂) (Q : ℕ) (a : ℕ → K₀) (x : E₁) :
    f (evalAdd Q a x) = evalAdd Q a (f x) := by
  unfold evalAdd
  have hterm : ∀ i, f (algebraMap K₀ E₁ (a i) * x ^ (Q ^ i)) =
      algebraMap K₀ E₂ (a i) * f x ^ (Q ^ i) := by
    intro i; rw [map_mul, map_pow, AlgHom.commutes]
  have hsupp : Function.support (fun i => algebraMap K₀ E₂ (a i) * f x ^ (Q ^ i)) =
      Function.support (fun i => algebraMap K₀ E₁ (a i) * x ^ (Q ^ i)) := by
    ext i
    simp only [Function.mem_support, ne_eq, ← hterm]
    exact not_congr (map_eq_zero_iff f (f : E₁ →+* E₂).injective)
  by_cases h : (Function.support (fun i => algebraMap K₀ E₁ (a i) * x ^ (Q ^ i))).Finite
  · rw [map_finsum f h]
    exact finsum_congr hterm
  · rw [finsum_of_infinite_support h, finsum_of_infinite_support (hsupp ▸ h), map_zero]

/-- `evalAdd` of `ψ_T` as a finite sum. -/
theorem evalAdd_phiCoeffsG_eq_sum {K₀ E : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] [Field E]
    [Algebra K₀ E] (ψ : DrinfeldData Fq K₀) (y : E) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG y = ∑ i ∈ Finset.range (ψ.r + 1),
      algebraMap K₀ E (ψ.phiCoeffsG i) * y ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  apply hi
  have h0 : ψ.phiCoeffsG i = 0 := by
    have hi0 : i ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
    exact ψ.κ_supp i (Or.inr (by omega))
  rw [h0, map_zero, zero_mul]

/-- If `ψ_T(y)` is algebraic over `K₀` then so is `y`. -/
theorem isAlgebraic_of_evalAdd_phiCoeffsG {K₀ E : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    [Field E] [Algebra K₀ E] (ψ : DrinfeldData Fq K₀) {y : E}
    (h : IsAlgebraic K₀ (evalAdd (Fintype.card Fq) ψ.phiCoeffsG y)) : IsAlgebraic K₀ y := by
  set q := Fintype.card Fq
  have hq : 2 ≤ q := by have := Fintype.one_lt_card (α := Fq); omega
  let p : Polynomial K₀ := ∑ j ∈ Finset.range (ψ.r + 1),
    Polynomial.C (ψ.phiCoeffsG j) * Polynomial.X ^ (q ^ j)
  have hpx : Polynomial.aeval y p = evalAdd q ψ.phiCoeffsG y := by
    rw [evalAdd_phiCoeffsG_eq_sum]
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rfl
  have hr0 : ψ.r ≠ 0 := ψ.r_pos.ne'
  have htop : ψ.phiCoeffsG ψ.r ≠ 0 := by
    simp only [DrinfeldData.phiCoeffsG, hr0, ite_false]; exact ψ.κ_top
  have hcoeff : ∀ m, p.coeff m = if ∃ j ∈ Finset.range (ψ.r + 1), m = q ^ j then
      ψ.phiCoeffsG (Nat.log q m) else 0 := by
    intro m
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hm
    · obtain ⟨j, hj, rfl⟩ := hm
      rw [Finset.sum_eq_single j]
      · simp [Nat.log_pow (by omega : 1 < q)]
      · intro i _ hij
        rw [if_neg]
        intro h; exact hij ((Nat.pow_right_injective hq) h.symm)
      · intro h; exact absurd hj h
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]
      intro h; exact hm ⟨j, hj, h⟩
  have hdeg : p.natDegree = q ^ ψ.r := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hcoeff, if_neg]
      rintro ⟨j, hj, rfl⟩
      have : q ^ j ≤ q ^ ψ.r := Nat.pow_le_pow_right (by omega) (by simp at hj; omega)
      exact absurd hm (not_lt.2 this)
    · rw [hcoeff, if_pos ⟨ψ.r, by simp, rfl⟩, Nat.log_pow (by omega : 1 < q)]
      exact htop
  have hlc : p.leadingCoeff = ψ.phiCoeffsG ψ.r := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff, if_pos ⟨ψ.r, by simp, rfl⟩,
      Nat.log_pow (by omega : 1 < q)]
  refine IsAlgebraic.of_aeval p ?_ ?_ (hpx ▸ h)
  · rw [hdeg]; exact (pow_pos (by omega) _).ne'
  · rw [hlc]; exact mem_nonZeroDivisors_of_ne_zero htop

/-- `evalAdd` along a ring homomorphism compatible with the coefficients. -/
theorem evalAdd_ringHom {K₁ K₂ E₁ E₂ : Type*} [Field K₁] [Field K₂] [Field E₁] [Field E₂]
    [Algebra K₁ E₁] [Algebra K₂ E₂] (f : E₁ →+* E₂) (Q : ℕ) (a : ℕ → K₁) (a' : ℕ → K₂)
    (ha : ∀ i, f (algebraMap K₁ E₁ (a i)) = algebraMap K₂ E₂ (a' i)) (x : E₁) :
    f (evalAdd Q a x) = evalAdd Q a' (f x) := by
  unfold evalAdd
  have hterm : ∀ i, f (algebraMap K₁ E₁ (a i) * x ^ (Q ^ i)) =
      algebraMap K₂ E₂ (a' i) * f x ^ (Q ^ i) := by
    intro i; rw [map_mul, map_pow, ha]
  have hsupp : Function.support (fun i => algebraMap K₂ E₂ (a' i) * f x ^ (Q ^ i)) =
      Function.support (fun i => algebraMap K₁ E₁ (a i) * x ^ (Q ^ i)) := by
    ext i
    simp only [Function.mem_support, ne_eq, ← hterm]
    exact not_congr (map_eq_zero_iff f f.injective)
  by_cases h : (Function.support (fun i => algebraMap K₁ E₁ (a i) * x ^ (Q ^ i))).Finite
  · rw [map_finsum f h]
    exact finsum_congr hterm
  · rw [finsum_of_infinite_support h, finsum_of_infinite_support (hsupp ▸ h), map_zero]

/-- Descent of a Drinfeld module over `C` to an intermediate field `K₀ ⊆ L` containing the images
of its coefficients. -/
def DrinfeldData.descendTo {C L : Type*} [Field C] [Field L] [Algebra (RatFunc Fq) C]
    [Algebra (RatFunc Fq) L] [Algebra C L] [IsScalarTower (RatFunc Fq) C L]
    (ψ : DrinfeldData Fq C) (K₀ : IntermediateField (RatFunc Fq) L)
    (hκ : ∀ j, algebraMap C L (ψ.κ j) ∈ K₀) : DrinfeldData Fq K₀ where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => ⟨algebraMap C L (ψ.κ j), hκ j⟩
  κ_alg := fun j => (isAlgebraic_algHom_iff K₀.val K₀.val.toRingHom.injective).1
      ((ψ.κ_alg j).algHom (IsScalarTower.toAlgHom (RatFunc Fq) C L))
  κ_top := fun h => ψ.κ_top ((algebraMap C L).injective (by
      have := congrArg Subtype.val h
      simpa using this))
  κ_supp := fun j hj => Subtype.ext (by simp [ψ.κ_supp j hj])

theorem DrinfeldData.descendTo_phiCoeffsG {C L : Type*} [Field C] [Field L]
    [Algebra (RatFunc Fq) C] [Algebra (RatFunc Fq) L] [Algebra C L] [IsScalarTower (RatFunc Fq) C L]
    (ψ : DrinfeldData Fq C) (K₀ : IntermediateField (RatFunc Fq) L)
    (hκ : ∀ j, algebraMap C L (ψ.κ j) ∈ K₀) (j : ℕ) :
    (((ψ.descendTo K₀ hκ).phiCoeffsG j : K₀) : L) = algebraMap C L (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp only [theta, IntermediateField.algebraMap_apply]
    exact IsScalarTower.algebraMap_apply (RatFunc Fq) C L RatFunc.X
  · rfl

/-- Ring homomorphisms commute with `addCompG`. -/
theorem addCompG_ringHom {R S : Type*} [Field R] [Field S] (f : R →+* S) (Q : ℕ)
    (a b : ℕ → R) (n : ℕ) :
    addCompG Q (fun i => f (a i)) (fun i => f (b i)) n = f (addCompG Q a b n) := by
  simp [addCompG, map_sum, map_mul, map_pow]

end Generic

/- Section `Descent` (`columns_descent_generic`, `columns_descent_generic_tate`) moved to
`Drinfeld/PhaseCMain.lean`, downstream of `columns_core` (opus-wire, 2026-12-24). -/

end

end DenisAxSchanuel
