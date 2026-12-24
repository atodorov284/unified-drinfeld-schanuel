module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.Product

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# The period limit is a unit

Note 15, §2.  `H` is the limit of `Hpartial`, every `Hpartial n` has valuation
`w = 1` (`w_Hpartial`), and the valuation `w` on `KInf F = LaurentSeries F` is
continuous (`Valued.continuous_valuation`).  Hence `w H = 1`, in particular
`H ≠ 0`.
-/

namespace Carlitz

open Filter Topology WithZeroTopology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `w H = 1`: the period limit has valuation `1`. -/
theorem w_H : w (H (F := F)) = 1 := by
  have hw : Tendsto (w ∘ Hpartial (F := F)) atTop (𝓝 (w (H (F := F)))) :=
    (Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective F)).tendsto _ |>.comp tendsto_Hpartial
  have hw' : w ∘ Hpartial (F := F) = fun _ : ℕ => (1 : WithZero (Multiplicative ℤ)) :=
    funext fun n => w_Hpartial n
  rw [hw'] at hw
  exact tendsto_nhds_unique hw tendsto_const_nhds

/-- The period limit `H` is nonzero. -/
theorem H_ne_zero : (H (F := F)) ≠ 0 := by
  intro h
  have h1 := w_H (F := F)
  rw [h, map_zero] at h1
  exact one_ne_zero h1.symm

end

end Carlitz
