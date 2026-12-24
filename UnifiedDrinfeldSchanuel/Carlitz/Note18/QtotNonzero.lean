module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # `Q_0 ≠ 0` (E18)

`QtotZeroNonzero F`: `Qtw (Qtot Q n g) 0 = ∏_{1 ≤ j ≤ g} Q(T_{n+j})` is nonzero once `n ≥ h₀`.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **E18.** -/
theorem qtotZeroNonzero_holds : QtotZeroNonzero F := by
  intro R g
  filter_upwards [eventually_ge_atTop R.h₀] with n hn
  rw [Qtw_Qtot]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have h := eval_twist (F := F) 0 (n + j) R.Q
  rw [add_zero, pow_zero, pow_one] at h
  rw [h]
  exact (map_ne_zero_iff _ polynomialMap_injective).mpr (R.hQ _ (by omega))

end

end Carlitz
