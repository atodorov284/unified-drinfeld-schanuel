module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.KernelValue

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # E3 · Approximants converge (`Note18/ApproxLimit.lean`)

`Tendsto (fun n => (∑ h ∈ Ico h₀ (n - r + 1), kernelTerm N Q h) ^ (q F ^ r)) atTop
  (𝓝 (kernelValue N Q h₀ ^ (q F ^ r)))`, from `kernelValue=∑'`, `summable_kernelTerm`,
`HasSum.tendsto_sum_nat`, `Finset.sum_Ico_eq_sum_range`, `tendsto` + `x↦x^{q^r}`. -/

open Filter Topology

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `hasSum` for `kernelTerm N Q (h₀ + ·)` at `kernelValue`. -/
theorem hasSum_kernelTerm (N Q : Polynomial (A F)) (h0 : ℕ) :
    HasSum (fun i => kernelTerm (F := F) N Q (h0 + i)) (kernelValue N Q h0) :=
  (summable_kernelTerm N Q h0).hasSum

/-- **E3.** Approximants converge. -/
theorem e3_approximants_converge (N Q : Polynomial (A F)) (h₀ r : ℕ) :
    Tendsto (fun n => (∑ h ∈ Finset.Ico h₀ (n - r + 1), kernelTerm N Q h) ^ (q F ^ r))
      atTop (𝓝 (kernelValue N Q h₀ ^ (q F ^ r))) := by
  have hbase : Tendsto (fun n => ∑ h ∈ Finset.Ico h₀ (n - r + 1), kernelTerm N Q h)
      atTop (𝓝 (kernelValue N Q h₀)) := by
    have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, kernelTerm N Q (h₀ + i))
        atTop (𝓝 (kernelValue N Q h₀)) := (hasSum_kernelTerm N Q h₀).tendsto_sum_nat
    have hidx : Tendsto (fun n => n - r + 1 - h₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + r + 1 + h₀, fun i hi => by omega⟩
    have hcomp := ht.comp hidx
    simpa only [Finset.sum_Ico_eq_sum_range, Function.comp_def] using hcomp
  exact ((continuous_pow (q F ^ r)).continuousAt.tendsto.comp hbase)

end

end Carlitz
