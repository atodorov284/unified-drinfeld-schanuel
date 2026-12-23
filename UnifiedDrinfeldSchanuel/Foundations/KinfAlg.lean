module

public import UnifiedDrinfeldSchanuel.Foundations.Setup

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# `KinfAlg`: complete ultrametric `k`-algebras with `‖θ‖ = q` (shared)

Every valued field in the proof (Gauss fields `L`, their completed closures `M`, `C_∞`, `K_∞`)
is complete, ultrametric, contains `k` with `‖θ‖ = q` and `‖c‖ = 1` for `c ∈ 𝔽_q^×`. The
exponential layer E is stated over such fields. Frozen (owner).
-/

namespace DenisAxSchanuel

/-- Complete ultrametric normed `k`-algebra with the `∞`-adic normalization. -/
class KinfAlg (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : Prop where
  ultrametric : IsUltrametricDist K
  complete : CompleteSpace K
  norm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ)
  norm_const : ∀ c : Fq, c ≠ 0 →
    ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)‖ = 1

/-- A `CinfField` is a `KinfAlg`. -/
theorem CinfField.toKinfAlg {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [Algebra (RatFunc Fq) K] [h : CinfField Fq K] : KinfAlg Fq K :=
  ⟨h.ultrametric, h.complete, h.norm_theta, h.norm_const⟩

/-- Coefficientwise power `f ↦ ∑ (c_b)^B t^b` (equal to `coeffFrob p n` when `B = p^n`). -/
noncomputable def coeffPow {R : Type*} [CommSemiring R] (B : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun b => PowerSeries.coeff b f ^ B

end DenisAxSchanuel
