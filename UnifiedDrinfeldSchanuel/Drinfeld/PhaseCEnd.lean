module

public import UnifiedDrinfeldSchanuel.Foundations.DefsC
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C: endomorphism fields are finite over `k`

Moved verbatim from `Drinfeld/PhaseC.lean` (section `EndLattice` and `endField_finiteDimensional`)
so that `Drinfeld/PhaseCPeriod.lean` can use them. Names are unchanged.
-/

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section EndLattice
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- Endomorphism differentials preserve the period lattice. -/
theorem endDiffs_mul_kerExp [KinfAlg Fq K] {φ : DrinfeldData Fq K} {d u : K} (hd : d ∈ endDiffs φ)
    (hu : u ∈ φ.kerExp) : d * u ∈ φ.kerExp := by
  obtain ⟨b, hb, rfl⟩ := hd
  have h := IsMorphism.eval_expVal ((isMorphG_iff φ φ b).1 hb) u
  have hu0 : φ.expVal u = 0 := hu
  have hq : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
  simp only [hu0, zero_pow (pow_ne_zero _ hq), mul_zero, tsum_zero] at h
  exact h.symm

/-- The `k`-span of the period lattice. -/
def kSpanLattice (φ : DrinfeldData Fq K) : Submodule (RatFunc Fq) K :=
  Submodule.span (RatFunc Fq) φ.kerExp

theorem endDiffs_mul_kSpan [KinfAlg Fq K] {φ : DrinfeldData Fq K} {d : K} (hd : d ∈ endDiffs φ) {v : K}
    (hv : v ∈ kSpanLattice φ) : d * v ∈ kSpanLattice φ := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (endDiffs_mul_kerExp hd hx)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- The stabilizer `{x | x V ⊆ V}` of a `k`-subspace `V ⊆ K`, as a subalgebra. -/
def stabAlg (V : Submodule (RatFunc Fq) K) : Subalgebra (RatFunc Fq) K where
  carrier := {x | ∀ v ∈ V, x * v ∈ V}
  mul_mem' := by
    intro x y hx hy v hv
    rw [mul_assoc]; exact hx _ (hy v hv)
  add_mem' := by
    intro x y hx hy v hv
    rw [add_mul]; exact add_mem (hx v hv) (hy v hv)
  algebraMap_mem' := by
    intro c v hv
    rw [← Algebra.smul_def]; exact V.smul_mem c hv

/-- Multiplication map of the stabilizer into `End_k(V)`. -/
def stabAlgMul (V : Submodule (RatFunc Fq) K) : stabAlg V →ₗ[RatFunc Fq] Module.End (RatFunc Fq) V where
  toFun x :=
    { toFun := fun v => ⟨(x : K) * v, x.2 v v.2⟩
      map_add' := fun v w => by ext; simp [mul_add]
      map_smul' := fun c v => by ext; simp [mul_smul_comm] }
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp [smul_mul_assoc]

theorem stabAlgMul_injective {V : Submodule (RatFunc Fq) K} (hV : V ≠ ⊥) :
    Function.Injective (stabAlgMul V) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have := congrArg (fun f => ((f ⟨v, hv⟩ : V) : K)) hx
  simp only [stabAlgMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    ZeroMemClass.coe_zero] at this
  ext
  simpa [hv0] using this

theorem finiteDimensional_of_le_stabAlg (E : IntermediateField (RatFunc Fq) K)
    (V : Submodule (RatFunc Fq) K) [FiniteDimensional (RatFunc Fq) V] (hV : V ≠ ⊥)
    (S : Set K) (hE : E = IntermediateField.adjoin (RatFunc Fq) S)
    (hS : ∀ x ∈ S, ∀ v ∈ V, x * v ∈ V) : FiniteDimensional (RatFunc Fq) E := by
  have hfin : FiniteDimensional (RatFunc Fq) (stabAlg V) :=
    Module.Finite.of_injective _ (stabAlgMul_injective hV)
  have hSst : S ⊆ stabAlg V := fun x hx => hS x hx
  have halg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    have : IsIntegral (RatFunc Fq) (⟨x, hSst hx⟩ : stabAlg V) := Algebra.IsIntegral.isIntegral _
    exact (this.map (stabAlg V).val).isAlgebraic
  have hle : Subalgebra.toSubmodule E.toSubalgebra ≤ Subalgebra.toSubmodule (stabAlg V) := by
    rw [hE, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact Algebra.adjoin_le hSst
  have := Submodule.finiteDimensional_of_le hle
  exact this

end EndLattice

/-- **W2-1 (M).** The endomorphism field is finite over `k` (`R_φ` is a finite free `A`-module,
inside `End_A(Λ_φ)`). Route: `exists_basis_kerExp` and `IsMorphism.eval_expVal`: an endomorphism
is determined by `dP`, and `dP` maps the lattice into itself, giving an injective `A`-linear map
`R_φ → End_A(Λ) ≅ M_r(A)`. -/
theorem endField_finiteDimensional {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    FiniteDimensional (RatFunc Fq) (endField φ) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  obtain ⟨ω, hind, hΛ⟩ := exists_basis_kerExp φ hs
  have hmem : ∀ i, ω i ∈ φ.kerExp := by
    intro i
    rw [hΛ]
    refine ⟨Pi.single i 1, ?_⟩
    simp [Pi.single_apply]
  have hV : kSpanLattice φ = Submodule.span (RatFunc Fq) (Set.range ω) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro u hu
      rw [hΛ] at hu
      obtain ⟨c, rfl⟩ := hu
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (hmem i)
  have hfd : FiniteDimensional (RatFunc Fq) (kSpanLattice φ) := by
    rw [hV]; exact FiniteDimensional.span_of_finite _ (Set.finite_range ω)
  have hne : kSpanLattice φ ≠ ⊥ := by
    intro h
    have h0 : ω ⟨0, φ.r_pos⟩ = 0 := by
      have : ω ⟨0, φ.r_pos⟩ ∈ kSpanLattice φ := Submodule.subset_span (hmem _)
      rw [h] at this; simpa using this
    have := hind (Pi.single ⟨0, φ.r_pos⟩ 1) (by simp [Pi.single_apply, h0])
    have := congrFun this ⟨0, φ.r_pos⟩
    simp at this
  exact finiteDimensional_of_le_stabAlg (endField φ) (kSpanLattice φ) hne (endDiffs φ) rfl
    (fun x hx v hv => endDiffs_mul_kSpan hx hv)

end

end DenisAxSchanuel
