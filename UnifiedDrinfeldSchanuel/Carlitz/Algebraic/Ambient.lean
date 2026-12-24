module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # A0 · Ambient field

**Decision (A0).** The algebraic track uses `Ω = AlgebraicClosure (KInf F)` with Mathlib's
spectral norm `spectralNorm.normedField`, which extends the `KInf F`-valuation `Carlitz.w`
uniquely. No completion `ℂ_∞` is needed. `KInf F = LaurentSeries F` carries a rank-one
nonarchimedean `NormedField` structure (`Valued.toNontriviallyNormedField`) compatible with `Carlitz.w`,
`‖θ‖ = exp 1 > 1`, and `KInf F` is `CompleteSpace`. `k̄` (algebraic closure of `k F`) embeds
into `Ω`. [P, §1–2; Goss]. Model: `Mathlib.NumberTheory.Padics.Complex`.
-/

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F]

/-- `Carlitz.w` on `k∞` is a rank-one valuation. -/
noncomputable instance kInfRankOne : (w (F := F)).RankOne := by
  have hnt : (w (F := F)).IsNontrivial := by
    refine ⟨theta (F := F), ?_, ?_⟩
    · rw [w_theta]; simp
    · rw [w_theta]; simp
  haveI : (w (F := F)).IsNontrivial := hnt
  haveI : (w (F := F)).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' (v := w (F := F))
  haveI hh : (w (F := F)).RankOne :=
    (Valuation.IsRankOneDiscrete.rankOne (w (F := F)) (e := 2) (by norm_num))
  exact hh

/-- `k∞ = KInf F` with the rank-one nonarchimedean normed-field structure induced by
`Carlitz.w`, compatible with `Carlitz.w`. -/
scoped instance kInfNormedField : NontriviallyNormedField (KInf F) :=
  Valued.toNontriviallyNormedField (KInf F) (WithZero (Multiplicative ℤ))

/-- The ambient field for the algebraic track. -/
def Ω (F : Type*) [Field F] : Type _ := AlgebraicClosure (KInf F)

instance instFieldΩ : Field (Ω F) := inferInstanceAs (Field (AlgebraicClosure (KInf F)))

instance : Algebra (KInf F) (Ω F) := inferInstanceAs (Algebra (KInf F) (AlgebraicClosure (KInf F)))

/-- `Ω = AlgebraicClosure k∞` with Mathlib's spectral norm. -/
instance : Algebra.IsAlgebraic (KInf F) (Ω F) :=
  inferInstanceAs (Algebra.IsAlgebraic (KInf F) (AlgebraicClosure (KInf F)))

instance : IsAlgClosed (Ω F) := inferInstanceAs (IsAlgClosed (AlgebraicClosure (KInf F)))

scoped instance ΩnormedField : NormedField (Ω F) := spectralNorm.normedField (KInf F) (Ω F)

instance : IsUltrametricDist (Ω F) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm

/-- `k∞` is complete. -/
instance kInfComplete : CompleteSpace (KInf F) := inferInstance

/-- `‖θ‖ > 1`. -/
theorem one_lt_norm_theta : 1 < ‖(theta (F := F) : KInf F)‖ := by
  rw [Valued.toNormedField.one_lt_norm_iff, w_theta]
  simp

/-- The spectral norm on `Ω` extends `Carlitz.w` on `k∞`. -/
theorem spectralNorm_extends_w (x : KInf F) :
    ‖algebraMap (KInf F) (Ω F) x‖ = ‖x‖ := spectralNorm_extends _

/-- Every finite `k∞`-subextension is complete. -/
theorem complete_finite_extension (L : Type*) [NormedField L]
    [NormedSpace (KInf F) L] [FiniteDimensional (KInf F) L] :
    CompleteSpace L :=
  FiniteDimensional.completeSpace (KInf F) L

/-- `k̄`, the algebraic closure of `k`. -/
def kbar (F : Type*) [Field F] : Type _ := AlgebraicClosure (k F)

instance : Field (kbar F) := inferInstanceAs (Field (AlgebraicClosure (k F)))

instance : Algebra (k F) (kbar F) := inferInstanceAs (Algebra (k F) (AlgebraicClosure (k F)))

/-- `k` embeds into `k∞`. -/
noncomputable def kToKInf (F : Type*) [Field F] : k F →ₐ[F] KInf F := @Carlitz.fractionMap F _

/-- The canonical `k`-algebra structure on `K_∞`. -/
noncomputable instance kAlgebraKInf : Algebra (k F) (KInf F) := (kToKInf F).toAlgebra

/-- `k` embeds into `Ω`. -/
noncomputable def kToΩ (F : Type*) [Field F] : k F →+* Ω F :=
  (algebraMap (KInf F) (Ω F)).comp (kToKInf F).toRingHom

/-- `k` embeds into `Ω`. -/
noncomputable instance kAlgebraΩ : Algebra (k F) (Ω F) := RingHom.toAlgebra (kToΩ F)

/-- The canonical `A`-algebra structure on `Ω`, through `k`. -/
noncomputable instance algebraAΩ : Algebra (A F) (Ω F) :=
  ((algebraMap (k F) (Ω F)).comp (algebraMap (A F) (k F))).toAlgebra

/-- The scalar tower `k ⊆ K_∞ ⊆ Ω`. -/
instance towerKInfΩ : IsScalarTower (k F) (KInf F) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The scalar tower `A ⊆ k ⊆ Ω`. -/
instance towerAkΩ : IsScalarTower (A F) (k F) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl


instance : Algebra.IsAlgebraic (k F) (kbar F) :=
  inferInstanceAs (Algebra.IsAlgebraic (k F) (AlgebraicClosure (k F)))

/-- `k̄` embeds into `Ω`. -/
noncomputable def kbarToΩ (F : Type*) [Field F] : kbar F →ₐ[k F] Ω F := IsAlgClosed.lift

end

end Carlitz
