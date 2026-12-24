module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.TailSplit

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The coefficient-field structure on the Laurent field

`KInf F` carries two `F`-module structures: the coefficientwise one of Hahn
series and the one induced by its `F`-algebra structure. They agree. The
Moore determinant uses the second, the period-row lemmas use the first.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F]

/-- The coefficientwise action of `F` on Laurent series agrees with the
action through its `F`-algebra structure. -/
theorem laurent_smul_eq_algebra_smul' :
    (HahnSeries.instSMul : SMul F (KInf F)) = (HahnSeries.powerSeriesAlgebra ℤ F).toSMul := by
  ext a x : 3
  change a • x = algebraMap F (KInf F) a * x
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

/-- The two `F`-module structures on `KInf F` coincide. -/
theorem laurent_module_eq :
    (HahnSeries.powerSeriesAlgebra ℤ F).toModule = (HahnSeries.instModule : Module F (KInf F)) := by
  apply Module.ext'
  intro a x
  change algebraMap F (KInf F) a * x = a • x
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

/-- Linear independence over `F` does not depend on the chosen module structure. -/
theorem linearIndependent_algebra_iff {ι : Type*} (v : ι → KInf F) :
    @LinearIndependent ι F (KInf F) v _ _ (HahnSeries.powerSeriesAlgebra ℤ F).toModule ↔
      LinearIndependent F v := by
  rw [laurent_module_eq]

variable [Fintype F]

/-- The twisted evaluation fixes the constants of the coefficient field. -/
theorem periodCoeffMap_C (r : ℕ) (c : F) :
    periodCoeffMap r (C c) = algebraMap F (KInf F) c := by
  simp only [periodCoeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    tailFrobenius_apply, polynomialMap, aeval_C]
  rw [← map_pow, q, FiniteField.pow_card_pow]

theorem periodCoeffMap_smul (r : ℕ) (c : F) (P : A F) :
    periodCoeffMap r (c • P) = algebraMap F (KInf F) c * periodCoeffMap r P := by
  rw [smul_eq_C_mul, map_mul, periodCoeffMap_C]

theorem periodCoeffMap_eq_pow (r : ℕ) (P : A F) :
    periodCoeffMap r P = polynomialMap P ^ (q F ^ r) := by
  simp only [periodCoeffMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    tailFrobenius_apply]

end

end Carlitz
