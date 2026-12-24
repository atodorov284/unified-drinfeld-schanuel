module

public import Mathlib
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.NoetherNormalization
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Funext
public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.LastRowTransvection
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.AlgebraicIndependent.BaseChange
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.GenericShear
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false

universe u
set_option warningAsError false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-!
# Generic Noether normalization relations

The algebraic core of `l42c_generic_finite`: over an infinite field `K`, for a finitely
generated domain `B` of Krull dimension `d`, module-finite over `K[x_1,..,x_n]`, the generic
linear projection `λ_j = Σ_l Λ_{j,l} x_l` is finite, and integrality can be made polynomial
in the generic matrix entries `Λ`.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Evaluate a polynomial in formal `λ`-variables with coefficients in `K[Λ]` at
`λ_k = Σ_m Λ_{k,m} x_m`, in `B[Λ]`. -/
noncomputable def evalLam {K B : Type u} [CommRing K] [CommRing B] [Algebra K B]
    {d n : ℕ} (x : Fin n → B)
    (A : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin n) K)) :
    MvPolynomial (Fin d × Fin n) B :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap K B))
    (fun k => ∑ m : Fin n,
      (MvPolynomial.X (k, m) : MvPolynomial (Fin d × Fin n) B) *
        MvPolynomial.C (x m)) A

/-- Generic linear forms `λ_j = Σ_l Λ_{j,l} x_l` in `F ⊗[K] B`, where `F` is a field extension
of `K` together with a map from `K[Λ]`. -/
noncomputable def lamF {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    {F : Type u} [Field F] [Algebra K F]
    {d n : ℕ} (x : Fin n → B) (Λ : Fin d → Fin n → F) : Fin d → F ⊗[K] B :=
  fun j => ∑ l : Fin n, Λ j l • ((1 : F) ⊗ₜ[K] x l)

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Base change of `(aeval x).Finite` along a field extension `K → F`. -/
theorem finite_baseChange {K B F : Type u} [Field K] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] {n : ℕ} (x : Fin n → B)
    (hfin : (MvPolynomial.aeval (R := K) x).Finite) :
    (MvPolynomial.aeval (R := F) (fun l => (1 : F) ⊗ₜ[K] x l)).Finite := by
  classical
  let f : MvPolynomial (Fin n) K →ₐ[K] B := MvPolynomial.aeval (R := K) x
  let g : MvPolynomial (Fin n) K ⊗[K] F →ₐ[K] B ⊗[K] F :=
    Algebra.TensorProduct.map f (AlgHom.id K F)
  have hg : g.toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f := f) hfin (g := AlgHom.id K F) (AlgHom.Finite.id K F)
  let eDom : MvPolynomial (Fin n) F ≃+* MvPolynomial (Fin n) K ⊗[K] F :=
    (MvPolynomial.algebraTensorAlgEquiv K F).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm K F (MvPolynomial (Fin n) K)).toRingEquiv
  let eCod : B ⊗[K] F ≃+* F ⊗[K] B :=
    (Algebra.TensorProduct.comm K B F).toRingEquiv
  let h : MvPolynomial (Fin n) F →+* F ⊗[K] B :=
    eCod.toRingHom.comp (g.toRingHom.comp eDom.toRingHom)
  have hh : h.Finite :=
    (RingEquiv.finite eCod).comp (hg.comp (RingEquiv.finite eDom))
  have heq : h = (MvPolynomial.aeval (R := F) (fun l => (1 : F) ⊗ₜ[K] x l)).toRingHom := by
    apply MvPolynomial.ringHom_ext (R := F)
    · intro c
      have hs : (MvPolynomial.algebraTensorAlgEquiv K F).symm (MvPolynomial.C c) =
          c ⊗ₜ[K] (1 : MvPolynomial (Fin n) K) := by
        apply_fun (MvPolynomial.algebraTensorAlgEquiv K F)
        simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.smul_eq_C_mul]
      change eCod (g (Algebra.TensorProduct.comm K F (MvPolynomial (Fin n) K)
        ((MvPolynomial.algebraTensorAlgEquiv K F).symm (MvPolynomial.C c)))) = _
      rw [hs]
      simp [eCod, g, f, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        MvPolynomial.aeval_C]
    · intro l
      have hs : (MvPolynomial.algebraTensorAlgEquiv K F).symm (MvPolynomial.X l) =
          (1 : F) ⊗ₜ[K] (MvPolynomial.X l : MvPolynomial (Fin n) K) := by
        apply_fun (MvPolynomial.algebraTensorAlgEquiv K F)
        simp [MvPolynomial.algebraTensorAlgEquiv_tmul]
      change eCod (g (Algebra.TensorProduct.comm K F (MvPolynomial (Fin n) K)
        ((MvPolynomial.algebraTensorAlgEquiv K F).symm (MvPolynomial.X l)))) = _
      rw [hs]
      simp [eCod, g, f, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
        MvPolynomial.aeval_X]
  change (MvPolynomial.aeval (R := F) (fun l => (1 : F) ⊗ₜ[K] x l)).toRingHom.Finite
  rw [← heq]
  exact hh

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Base case of the generic-finiteness induction: with no generators, the base-changed
algebra is finite over any polynomial ring (via the zero specialization). -/
theorem finite_zero_case {K B F : Type u} [Field K] [CommRing B] [Algebra K B]
    [Field F] [Algebra K F] {d : ℕ} (x : Fin 0 → B)
    (hfin : (MvPolynomial.aeval (R := K) x).Finite) :
    (MvPolynomial.aeval (R := F) (fun _ : Fin d => (0 : F ⊗[K] B))).Finite := by
  classical
  have hKR : (algebraMap K (MvPolynomial (Fin 0) K)).Finite := by
    refine RingHom.Finite.of_surjective _ ?_
    intro p
    refine ⟨p.coeff 0, ?_⟩
    have h := MvPolynomial.eq_C_of_isEmpty (p := p)
    simpa [MvPolynomial.algebraMap_eq] using h.symm
  have hcomp : ((MvPolynomial.aeval (R := K) x).toRingHom.comp
      (algebraMap K (MvPolynomial (Fin 0) K))).Finite :=
    hfin.to_isIntegral |> fun _ => RingHom.Finite.comp hfin hKR
  have hcompEq : (MvPolynomial.aeval (R := K) x).toRingHom.comp
      (algebraMap K (MvPolynomial (Fin 0) K)) = algebraMap K B := by
    apply RingHom.ext
    intro c
    simp
  have hmodK : (algebraMap K B).Finite := by
    rw [← hcompEq]; exact hcomp
  have hmodK' : Module.Finite K B := RingHom.finite_algebraMap.mp hmodK
  have hmodF : Module.Finite F (F ⊗[K] B) := Module.Finite.base_change K F B
  have hι : (algebraMap F (F ⊗[K] B)).Finite := RingHom.finite_algebraMap.mpr hmodF
  let f : MvPolynomial (Fin d) F →+* F :=
    MvPolynomial.eval₂Hom (RingHom.id F) (fun _ => 0)
  have hf : f.Finite := by
    refine RingHom.Finite.of_surjective f ?_
    intro c
    exact ⟨MvPolynomial.C c, by simp [f]⟩
  have hcomp2 : ((algebraMap F (F ⊗[K] B)).comp f).Finite := hι.comp hf
  have hEq : (algebraMap F (F ⊗[K] B)).comp f =
      (MvPolynomial.aeval (R := F) (fun _ : Fin d => (0 : F ⊗[K] B))).toRingHom := by
    apply MvPolynomial.ringHom_ext (R := F)
    · intro c
      simp [f]
    · intro i
      simp [f]
  change (MvPolynomial.aeval (R := F) (fun _ : Fin d => (0 : F ⊗[K] B))).toRingHom.Finite
  rw [← hEq]
  exact hcomp2

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- The rational function field `K(Λ)` in the `d × n` generic matrix entries. -/
abbrev Fgen (K : Type u) [Field K] (d n : ℕ) :=
  FractionRing (MvPolynomial (Fin d × Fin n) K)

/-- The generic matrix entries as elements of `K(Λ)`. -/
noncomputable def genMatrix (K : Type u) [Field K] (d n : ℕ) :
    Fin d → Fin n → Fgen K d n :=
  fun j l => algebraMap (MvPolynomial (Fin d × Fin n) K) (Fgen K d n)
    (MvPolynomial.X (j, l))

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Algebraically independent generators: the generic linear projection is an invertible
change of coordinates, so finiteness is preserved. -/
theorem finite_algIndependent_case {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    [IsDomain B] {n : ℕ} (x : Fin n → B)
    (hfin : (MvPolynomial.aeval (R := K) x).Finite)
    (hind : AlgebraicIndependent K x) :
    (MvPolynomial.aeval (R := Fgen K n n)
      (lamF (K := K) x (genMatrix K n n))).Finite := by
  classical
  let F := Fgen K n n
  have hxf : (MvPolynomial.aeval (R := F) (fun l : Fin n => (1 : F) ⊗ₜ[K] x l)).Finite :=
    finite_baseChange x hfin
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.mvPolynomialX (Fin n) (Fin n) K
  let M : Matrix (Fin n) (Fin n) F := Matrix.of (genMatrix K n n)
  have hMmap : M = P.map (algebraMap (MvPolynomial (Fin n × Fin n) K) F) := by
    ext i j; rfl
  have hPdet : P.det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) (K)
  have hdet : M.det ≠ 0 := by
    have hmap : (algebraMap (MvPolynomial (Fin n × Fin n) K) F).mapMatrix P =
        P.map (algebraMap (MvPolynomial (Fin n × Fin n) K) F) := by
      ext i j; rfl
    rw [hMmap, ← hmap, ← RingHom.map_det]
    intro h0
    apply hPdet
    apply IsFractionRing.injective (MvPolynomial (Fin n × Fin n) K) F
    simpa using h0
  have hdetUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let xv : Fin n → F ⊗[K] B := fun l => (1 : F) ⊗ₜ[K] x l
  let lam : Fin n → F ⊗[K] B := lamF (K := K) x (genMatrix K n n)
  let M' : Matrix (Fin n) (Fin n) (F ⊗[K] B) := M.map (algebraMap F (F ⊗[K] B))
  let N' : Matrix (Fin n) (Fin n) (F ⊗[K] B) := M⁻¹.map (algebraMap F (F ⊗[K] B))
  have hlam : lam = Matrix.mulVec M' xv := by
    funext j
    rw [Matrix.mulVec, dotProduct]
    change (∑ l : Fin n, genMatrix K n n j l • xv l) = _
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [M', M, Matrix.map_apply, Matrix.of_apply]
    exact Algebra.smul_def (R := F) (A := F ⊗[K] B) _ _
  have hN'M' : N' * M' = 1 := by
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) F => X.map (algebraMap F (F ⊗[K] B)))
      (Matrix.nonsing_inv_mul M hdetUnit)
    have hmap1 : (1 : Matrix (Fin n) (Fin n) F).map (algebraMap F (F ⊗[K] B)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.one_apply, Algebra.TensorProduct.one_def]
      · simp [Matrix.one_apply, hij]
    simpa [N', M', Matrix.map_mul, hmap1] using h
  have hxv : xv = Matrix.mulVec N' lam := by
    rw [hlam]
    have hmv : Matrix.mulVec N' (Matrix.mulVec M' xv) = Matrix.mulVec (N' * M') xv :=
      Matrix.mulVec_mulVec xv N' M'
    rw [hmv, hN'M']
    simp
  let ψ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval (R := F) (fun l => ∑ j, MvPolynomial.C (M⁻¹ l j) * MvPolynomial.X j)
  have hcomp : (MvPolynomial.aeval (R := F) lam).comp ψ =
      MvPolynomial.aeval (R := F) xv := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hxvl : xv l = ∑ j : Fin n, algebraMap F (F ⊗[K] B) (M⁻¹ l j) * lam j := by
      have h := congrFun hxv l
      rw [h]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [N', Matrix.map_apply]
    rw [hxvl]
  change (MvPolynomial.aeval (R := F) lam).toRingHom.Finite
  refine RingHom.Finite.of_comp_finite (f := ψ.toRingHom) ?_
  change ((MvPolynomial.aeval (R := F) lam).comp ψ).toRingHom.Finite
  rw [hcomp]
  exact hxf

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Base change of generic finiteness along a `K`-algebra hom of field extensions. -/
theorem finite_baseChange_field {K B F' F : Type u} [Field K] [CommRing B] [Algebra K B]
    [Field F'] [Algebra K F'] [Field F] [Algebra K F]
    (h : F' →ₐ[K] F) {d : ℕ} (lam' : Fin d → F' ⊗[K] B)
    (hfin : (MvPolynomial.aeval (R := F') lam').Finite) :
    (MvPolynomial.aeval (R := F)
      (fun j => Algebra.TensorProduct.map h (AlgHom.id K B) (lam' j))).Finite := by
  classical
  letI : Algebra F' F := h.toRingHom.toAlgebra
  haveI : IsScalarTower K F' F :=
    IsScalarTower.of_algebraMap_eq (fun c => (h.commutes c).symm)
  let f : MvPolynomial (Fin d) F' →ₐ[F'] F' ⊗[K] B :=
    MvPolynomial.aeval (R := F') lam'
  let g : F →ₐ[F'] F := AlgHom.id F' F
  have hmap := RingHom.Finite.tensorProductMap (f := f) hfin (g := g) (AlgHom.Finite.id F' F)
  let eDom : MvPolynomial (Fin d) F ≃+* MvPolynomial (Fin d) F' ⊗[F'] F :=
    (MvPolynomial.algebraTensorAlgEquiv F' F).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm F' F (MvPolynomial (Fin d) F')).toRingEquiv
  let eCod : (F' ⊗[K] B) ⊗[F'] F ≃+* F ⊗[K] B :=
    (Algebra.TensorProduct.comm F' (F' ⊗[K] B) F).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange K F' F F B).toRingEquiv
  let Φ : MvPolynomial (Fin d) F →+* F ⊗[K] B :=
    eCod.toRingHom.comp ((Algebra.TensorProduct.map f g).toRingHom.comp eDom.toRingHom)
  have hΦ : Φ.Finite :=
    (RingEquiv.finite eCod).comp (hmap.comp (RingEquiv.finite eDom))
  have hsymmC : ∀ c : F, (MvPolynomial.algebraTensorAlgEquiv F' F).symm
      (MvPolynomial.C c : MvPolynomial (Fin d) F) =
      c ⊗ₜ[F'] (1 : MvPolynomial (Fin d) F') := by
    intro c
    apply_fun (MvPolynomial.algebraTensorAlgEquiv F' F)
    simp [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.smul_eq_C_mul]
  have hsymmX : ∀ j : Fin d, (MvPolynomial.algebraTensorAlgEquiv F' F).symm
      (MvPolynomial.X j : MvPolynomial (Fin d) F) =
      (1 : F) ⊗ₜ[F'] (MvPolynomial.X j : MvPolynomial (Fin d) F') := by
    intro j
    apply_fun (MvPolynomial.algebraTensorAlgEquiv F' F)
    simp [MvPolynomial.algebraTensorAlgEquiv_tmul]
  have hcancel : ∀ z : F' ⊗[K] B,
      Algebra.TensorProduct.cancelBaseChange K F' F F B (1 ⊗ₜ[F'] z) =
        Algebra.TensorProduct.map h (AlgHom.id K B) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s b =>
        simp [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.smul_def]
        rfl
    | add x y hx hy =>
        simp [TensorProduct.tmul_add, hx, hy]
  have heq : Φ = (MvPolynomial.aeval (R := F)
      (fun j => Algebra.TensorProduct.map h (AlgHom.id K B) (lam' j))).toRingHom := by
    apply MvPolynomial.ringHom_ext (R := F)
    · intro c
      simp [Φ, eDom, eCod, f, g, hsymmC, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.TensorProduct.one_def]
    · intro j
      simp [Φ, eDom, eCod, f, g, lamF, hsymmX, hcancel, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.TensorProduct.one_def]
  change (MvPolynomial.aeval (R := F)
      (fun j => Algebra.TensorProduct.map h (AlgHom.id K B) (lam' j))).toRingHom.Finite
  rw [← heq]
  exact hΦ

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial

/-- The entries of the generic matrix are algebraically independent over `K`. -/
theorem algIndependent_genMatrix (K : Type u) [Field K] (d n : ℕ) :
    AlgebraicIndependent K (fun il : Fin d × Fin n => genMatrix K d n il.1 il.2) := by
  classical
  rw [algebraicIndependent_iff_injective_aeval]
  have hmap : (MvPolynomial.aeval (R := K)
        (fun il : Fin d × Fin n => genMatrix K d n il.1 il.2)).toRingHom =
      algebraMap (MvPolynomial (Fin d × Fin n) K) (Fgen K d n) := by
    apply MvPolynomial.ringHom_ext (R := K)
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d × Fin n) K) (Fgen K d n) c).symm
    · intro i
      simp [genMatrix]
  intro P Q hPQ
  exact (IsFractionRing.injective (MvPolynomial (Fin d × Fin n) K) (Fgen K d n))
    (a₁ := P) (a₂ := Q) (by rw [← hmap]; exact hPQ)


end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

/-- Perturbation step for generic finiteness: if `B ⊗ F'` is finite over `F'[λ']` and
`c : Fin d → F` is algebraically independent over `F'` (inside `F`), then `B ⊗ F` is finite over
`F[λ]` where `λ_j = Φ(λ'_j) + c_j (1 ⊗ x)`. -/
theorem perturb_finite {K B F' F : Type u} [Field K] [CommRing B] [Algebra K B] [IsDomain B]
    [Field F'] [Algebra K F'] [Field F] [Algebra K F]
    (h : F' →ₐ[K] F) {d : ℕ} (lam' : Fin d → F' ⊗[K] B)
    (hfin : (MvPolynomial.aeval (R := F') lam').Finite) (x : B) (c : Fin d → F)
    (hind : ∀ P : MvPolynomial (Fin d) F', P ≠ 0 →
      MvPolynomial.eval₂ h.toRingHom c P ≠ 0)
    (lam : Fin d → F ⊗[K] B)
    (hlam : ∀ j, lam j = Algebra.TensorProduct.map h (AlgHom.id K B) (lam' j) +
      (c j) • ((1 : F) ⊗ₜ[K] x)) :
    (MvPolynomial.aeval (R := F) lam).Finite := by
  classical
  letI : Algebra F' F := h.toRingHom.toAlgebra
  haveI hST : IsScalarTower K F' F :=
    IsScalarTower.of_algebraMap_eq (fun q => (h.commutes q).symm)
  have hAlgebraMap : (algebraMap F' F) = h.toRingHom := rfl
  let A' := F' ⊗[K] B
  let A := F ⊗[K] B
  let z' : A' := (1 : F') ⊗ₜ[K] x
  let φ : A' →ₐ[K] A := Algebra.TensorProduct.map h (AlgHom.id K B)
  let z : A := (1 : F) ⊗ₜ[K] x
  let lam'' : Fin d → A := fun j => φ (lam' j)
  have hbase : (MvPolynomial.aeval (R := F) lam'').Finite := by
    simpa [lam'', φ] using finite_baseChange_field h lam' hfin
  -- semilinear evaluation of a mapped polynomial
  have haeval_map : ∀ {σ : Type} (x' : σ → A') (r : MvPolynomial σ F'),
      MvPolynomial.aeval (R := F) (fun i => φ (x' i)) (r.map h.toRingHom) =
        φ (MvPolynomial.aeval (R := F') x' r) := by
    intro σ x' r
    induction r using MvPolynomial.induction_on with
    | C a =>
        have hφmap : φ (algebraMap F' A' a) = algebraMap F A (h a) := by
          rw [Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.algebraMap_apply]
          change φ (a ⊗ₜ[K] (1 : B)) = h a ⊗ₜ[K] (1 : B)
          rw [Algebra.TensorProduct.map_tmul]
          simp
        simpa [MvPolynomial.map_C, MvPolynomial.aeval_C] using hφmap.symm
    | add r q hr hq =>
        simp only [map_add, hr, hq]
    | mul_X r i hr =>
        simp only [map_mul, MvPolynomial.map_X, map_mul,
          MvPolynomial.aeval_X, hr]
  -- integral relation for `z'` over `F'[λ']`
  have hzint : (MvPolynomial.aeval (R := F') lam').toRingHom.IsIntegralElem z' :=
    (RingHom.Finite.to_isIntegral (f := (MvPolynomial.aeval (R := F') lam').toRingHom)
      hfin) z'
  obtain ⟨q, hqmon, hqzero⟩ := hzint
  let x' : Fin (d + 1) → A' := Fin.cons z' lam'
  let p' : MvPolynomial (Fin (d + 1)) F' := (MvPolynomial.finSuccEquiv F' d).symm q
  let p : MvPolynomial (Fin (d + 1)) F := p'.map h.toRingHom
  let xF : Fin (d + 1) → A := Fin.cons z lam''
  -- `aeval x' p' = 0`
  have hp' : MvPolynomial.aeval (R := F') x' p' = 0 := by
    have hcomp : (Polynomial.eval₂RingHom
        (MvPolynomial.aeval (R := F') lam').toRingHom z').comp
        (MvPolynomial.finSuccEquiv F' d).toRingHom =
        (MvPolynomial.aeval (R := F') x').toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Polynomial.eval₂RingHom (MvPolynomial.aeval (R := F') lam').toRingHom z'
            ((MvPolynomial.finSuccEquiv F' d) (MvPolynomial.C r)) =
            MvPolynomial.aeval (R := F') x' (MvPolynomial.C r)
        have hC : (MvPolynomial.finSuccEquiv F' d) (MvPolynomial.C r) =
            Polynomial.C (MvPolynomial.C r) := by
          simp [MvPolynomial.finSuccEquiv_apply]
        rw [hC]
        simp only [x', Fin.cons_zero, MvPolynomial.aeval_C]
        rw [Algebra.TensorProduct.algebraMap_apply (S := F')]
        simp
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp [x', MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [x', MvPolynomial.finSuccEquiv_X_succ]
    have h := congrArg (fun ψ => ψ p') hcomp
    have h' : Polynomial.eval₂ (MvPolynomial.aeval (R := F') lam').toRingHom z' q =
        MvPolynomial.aeval (R := F') x' p' := by
      simpa [p', Polynomial.coe_eval₂RingHom] using h
    rw [← h']
    exact hqzero
  have hp : MvPolynomial.aeval (R := F) xF p = 0 := by
    have hxeq : (fun i => φ (x' i)) = xF := by
      funext i
      refine Fin.cases ?_ ?_ i
      · change Algebra.TensorProduct.map h (AlgHom.id K B) ((1 : F') ⊗ₜ[K] x) =
            (1 : F) ⊗ₜ[K] x
        rw [Algebra.TensorProduct.map_tmul]
        simp
      · intro j; simp [x', xF, lam'']
    rw [← hxeq]
    simp only [p]
    rw [haeval_map (σ := Fin (d + 1)) x' p', hp', map_zero]
  -- finiteness of `F[λ'][z]`
  have hxfin : (MvPolynomial.aeval (R := F) xF).Finite := by
    let lift : MvPolynomial (Fin d) F →ₐ[F] MvPolynomial (Fin (d + 1)) F :=
      MvPolynomial.rename Fin.succ
    have hcomp : (MvPolynomial.aeval (R := F) xF).toRingHom.comp lift.toRingHom =
        (MvPolynomial.aeval (R := F) lam'').toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [lift]
      · intro j; simp [lift, xF, lam'']
    rw [AlgHom.Finite]
    apply RingHom.Finite.of_comp_finite (f := lift.toRingHom) ?_
    rw [hcomp]
    exact hbase
  -- algebraic independence of `-c` from algebraic independence of `c`
  let negVar : MvPolynomial (Fin d) F' →ₐ[F'] MvPolynomial (Fin d) F' :=
    MvPolynomial.aeval (fun i => -(MvPolynomial.X i))
  have hneg_inv : ∀ r : MvPolynomial (Fin d) F', negVar (negVar r) = r := by
    have hcomp : negVar.comp negVar = AlgHom.id F' (MvPolynomial (Fin d) F') := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [negVar]
    intro r
    have := congrArg (fun ψ => ψ r) hcomp
    simpa using this
  have hneg_eval : ∀ r : MvPolynomial (Fin d) F',
      MvPolynomial.eval₂ h.toRingHom c (negVar r) =
        MvPolynomial.eval₂ h.toRingHom (fun j => -c j) r := by
    intro r
    have hcompaeval : (MvPolynomial.aeval (R := F') c).comp negVar =
        MvPolynomial.aeval (R := F') (fun j => -c j) := by
      have := MvPolynomial.comp_aeval (R := F')
        (S₁ := MvPolynomial (Fin d) F')
        (f := fun i : Fin d => -(MvPolynomial.X i : MvPolynomial (Fin d) F'))
        (φ := MvPolynomial.aeval (R := F') c)
      simpa [negVar] using this
    have h1 : MvPolynomial.aeval (R := F') c (negVar r) =
        MvPolynomial.aeval (R := F') (fun j => -c j) r := by
      simpa using congrArg (fun ψ => ψ r) hcompaeval
    simpa [MvPolynomial.aeval_def, hAlgebraMap] using h1
  have hind_neg : ∀ r : MvPolynomial (Fin d) F', r ≠ 0 →
      MvPolynomial.eval₂ h.toRingHom (fun j => -c j) r ≠ 0 := by
    intro r hr hzero
    rw [← hneg_eval] at hzero
    have hnr : negVar r ≠ 0 := by
      intro h0
      apply hr
      have := congrArg negVar h0
      simpa [hneg_inv] using this
    exact hind (negVar r) hnr hzero
  -- top homogeneous part of `p` and its dehomogenization
  have hp'_ne : p' ≠ 0 := fun h0 => hqmon.ne_zero (by
    have := congrArg (MvPolynomial.finSuccEquiv F' d) h0
    simpa [p'] using this)
  have hp_ne : p ≠ 0 := by
    intro h0
    have hinj : Function.Injective (MvPolynomial.map h.toRingHom :
        MvPolynomial (Fin (d + 1)) F' → MvPolynomial (Fin (d + 1)) F) :=
      MvPolynomial.map_injective _ h.injective
    exact hp'_ne (hinj (by simpa [p] using h0))
  have hp_total : p.totalDegree = p'.totalDegree := by
    rw [show p = MvPolynomial.map h.toRingHom p' from rfl,
      MvPolynomial.totalDegree, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ h.injective]
  have hhom : (MvPolynomial.homogeneousComponent p.totalDegree p) =
      (MvPolynomial.homogeneousComponent p'.totalDegree p').map h.toRingHom := by
    rw [hp_total]
    ext m
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hdeg
    · simpa [p] using MvPolynomial.coeff_map h.toRingHom p' m
    · simp
  let H' : MvPolynomial (Fin (d + 1)) F' :=
    MvPolynomial.homogeneousComponent p'.totalDegree p'
  let Q : MvPolynomial (Fin d) F' := TauCeti.dehomogenize (0 : Fin (d + 1)) H'
  have hH'hom : H'.IsHomogeneous p'.totalDegree := by
    simpa [H'] using MvPolynomial.homogeneousComponent_isHomogeneous p'.totalDegree p' 
  have hH'ne : H' ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero p' hp'_ne
  have hQne : Q ≠ 0 := by
    simpa [Q] using
      TauCeti.dehomogenize_ne_zero_of_isHomogeneous (0 : Fin (d + 1)) hH'hom hH'ne
  -- unit hypothesis for the shear at `a = -c`
  have hu : IsUnit (MvPolynomial.eval
      (((0 : Fin (d + 1)).insertNth 1 (fun j => -c j)))
      (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
    rw [isUnit_iff_ne_zero]
    intro hzero
    -- rewrite evaluation on the mapped top homogeneous component as evaluation of `Q`
    have hev : MvPolynomial.eval
        (((0 : Fin (d + 1)).insertNth 1 (fun j => -c j)))
        (MvPolynomial.homogeneousComponent p.totalDegree p) =
        MvPolynomial.eval₂ h.toRingHom (fun j => -c j) Q := by
      rw [hhom, MvPolynomial.eval_map]
      have hde := TauCeti.aeval_dehomogenize (R := F') (S := F)
        (i := (0 : Fin (d + 1))) (p := H') (a := fun j : Fin d => -c j)
      simpa [MvPolynomial.aeval_def, hAlgebraMap, Q] using hde.symm
    rw [hev] at hzero
    exact hind_neg Q hQne hzero
  -- apply the shear theorem
  have hshear := TauCeti.finite_aeval_shear (R := F) (A := A) (x := xF) (p := p)
    (i := (0 : Fin (d + 1))) (a := fun j => -c j) hp hu hxfin
  have hshear_eq : (fun j : Fin d =>
      xF ((0 : Fin (d + 1)).succAbove j) - (fun j => -c j) j • xF 0) = lam := by
    funext j
    rw [Fin.succAbove_zero]
    simp only [xF, lam'', z, Fin.cons_succ, Fin.cons_zero, neg_smul, sub_neg_eq_add]
    exact (hlam j).symm
  rw [hshear_eq] at hshear
  exact hshear

/-- Generic finiteness over the rational function field in a generic matrix. -/
theorem generic_finite_aux : ∀ (n : ℕ) {K B : Type u} [Field K] [Infinite K]
    [CommRing B] [Algebra K B] [IsDomain B] (d : ℕ) (hdim : ringKrullDim B = d)
    (x : Fin n → B), (MvPolynomial.aeval (R := K) x).Finite →
    (MvPolynomial.aeval (R := Fgen K d n)
      (lamF (K := K) x (genMatrix K d n))).Finite := by
  intro n
  induction n with
  | zero =>
      intro K B _ _ _ _ _ d hdim x hfin
      have h0 : (MvPolynomial.aeval (R := Fgen K d 0)
          (fun _ : Fin d => (0 : Fgen K d 0 ⊗[K] B))).Finite :=
        finite_zero_case (K := K) (B := B) (F := Fgen K d 0) x hfin
      have hfun : lamF (K := K) x (genMatrix K d 0) =
          fun _ : Fin d => (0 : Fgen K d 0 ⊗[K] B) := by
        funext j
        simp [lamF]
      rw [hfun]
      exact h0
  | succ n ih =>
      intro K B _ _ _ _ _ d hdim x hfin
      by_cases hind : AlgebraicIndependent K x
      · have hn : ringKrullDim B = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          have hinj : Function.Injective (MvPolynomial.aeval (R := K) x).toRingHom :=
            (algebraicIndependent_iff_injective_aeval).mp hind
          have h := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
            (k := K) (aeval (R := K) x).toRingHom hinj (RingHom.Finite.to_isIntegral hfin)
          simpa using h
        have hd : d = n + 1 := by
          have h' : (((d : ℕ) : ℕ∞) : WithBot ℕ∞) =
              (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := hdim.symm.trans hn
          have h'' : ((d : ℕ) : ℕ∞) = (((n + 1 : ℕ) : ℕ∞)) := WithBot.coe_inj.mp h'
          exact_mod_cast h''
        subst d
        exact finite_algIndependent_case (K := K) (B := B) x hfin hind
      · rw [algebraicIndependent_iff] at hind
        push Not at hind
        obtain ⟨p, hp_eq, hp_ne⟩ := hind
        obtain ⟨a, ha⟩ := TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero
          (p := p) hp_ne (Fin.last n)
        let z : Fin n → B := fun j => x j.castSucc - a j • x (Fin.last n)
        have hzfin : (MvPolynomial.aeval (R := K) z).Finite := by
          simpa only [z, Fin.succAbove_last] using
            TauCeti.finite_aeval_shear (R := K) (x := x) (p := p) (i := Fin.last n) (a := a)
              hp_eq ha.isUnit hfin
        let F' := Fgen K d n
        let F := Fgen K d (n + 1)
        let lam' : Fin d → F' ⊗[K] B := lamF (K := K) z (genMatrix K d n)
        have hih : (MvPolynomial.aeval (R := F') lam').Finite := ih d hdim z hzfin
        let inclA : MvPolynomial (Fin d × Fin n) K →ₐ[K]
            MvPolynomial (Fin d × Fin (n + 1)) K :=
          MvPolynomial.rename (fun il : Fin d × Fin n => (il.1, Fin.castSucc il.2))
        have hincl_inj : Function.Injective inclA := by
          simpa [inclA] using (MvPolynomial.rename_injective
            (R := K) (f := fun il : Fin d × Fin n => (il.1, Fin.castSucc il.2))
            (fun a b hab => Prod.ext (Prod.mk.inj hab).1
              (Fin.castSucc_injective n (Prod.mk.inj hab).2)))
        let g : MvPolynomial (Fin d × Fin n) K →ₐ[K] F :=
          { toRingHom := (algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F).comp
              inclA.toRingHom
            commutes' := fun c => by
              change algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F
                (inclA (algebraMap K (MvPolynomial (Fin d × Fin n) K) c)) =
                algebraMap K F c
              rw [inclA.commutes c]
              exact IsScalarTower.algebraMap_apply K
                (MvPolynomial (Fin d × Fin (n + 1)) K) F c }
        have hg_inj : Function.Injective g := by
          intro q1 q2 hq
          apply hincl_inj
          exact IsFractionRing.injective (MvPolynomial (Fin d × Fin (n + 1)) K) F (by
            simpa [g] using hq)
        let hAlg : F' →ₐ[K] F :=
          IsFractionRing.liftAlgHom (K := F') (L := F) (R := K)
            (A := MvPolynomial (Fin d × Fin n) K) (g := g) hg_inj
        let lam'' : Fin d → F ⊗[K] B :=
          fun j => Algebra.TensorProduct.map hAlg (AlgHom.id K B) (lam' j)
        have hbase : (MvPolynomial.aeval (R := F) lam'').Finite :=
          finite_baseChange_field hAlg lam' hih
        let c : Fin d → F := fun j =>
          algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F
            (MvPolynomial.X (j, Fin.last n)) +
          ∑ l : Fin n, a l • algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F
            (MvPolynomial.X (j, Fin.castSucc l))
        let lamFull : Fin d → F ⊗[K] B := lamF (K := K) x (genMatrix K d (n + 1))
        let G : Fin d → Fin (n + 1) → F := fun j k =>
          algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F (MvPolynomial.X (j, k))
        let T : Fin (n + 1) → F ⊗[K] B := fun k => (1 : F) ⊗ₜ[K] x k
        have hhAlg_gen : ∀ (j : Fin d) (l : Fin n),
            hAlg (genMatrix K d n j l) = G j l.castSucc := by
          intro j l
          have hlift : hAlg (algebraMap (MvPolynomial (Fin d × Fin n) K) F'
              (MvPolynomial.X (j, l))) =
              g (MvPolynomial.X (j, l)) := by
            have := IsFractionRing.lift_algebraMap (A := MvPolynomial (Fin d × Fin n) K)
              (K := F') (L := F) (g := g.toRingHom) hg_inj (MvPolynomial.X (j, l))
            simpa [hAlg, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_toRingHom]
              using this
          change hAlg (algebraMap (MvPolynomial (Fin d × Fin n) K) F'
              (MvPolynomial.X (j, l))) = G j l.castSucc
          rw [hlift]
          simp [g, G, inclA, AlgHom.coe_mk, RingHom.comp_apply]
        have hmap_term : ∀ (r : F') (y : B),
            Algebra.TensorProduct.map hAlg (AlgHom.id K B)
              (r • ((1 : F') ⊗ₜ[K] y)) =
              hAlg r • ((1 : F) ⊗ₜ[K] y) := by
          intro r y
          have h1 : r • ((1 : F') ⊗ₜ[K] y) = r ⊗ₜ[K] y := by
            rw [Algebra.smul_def (R := F') (A := F' ⊗[K] B),
              Algebra.TensorProduct.algebraMap_apply,
              Algebra.TensorProduct.tmul_mul_tmul]
            simp
          have h2 : hAlg r • ((1 : F) ⊗ₜ[K] y) = hAlg r ⊗ₜ[K] y := by
            rw [Algebra.smul_def (R := F) (A := F ⊗[K] B),
              Algebra.TensorProduct.algebraMap_apply,
              Algebra.TensorProduct.tmul_mul_tmul]
            simp
          rw [h1, h2, Algebra.TensorProduct.map_tmul]
          simp
        have hlam : ∀ j, lamFull j = lam'' j + (c j) • T (Fin.last n) := by
          intro j
          have hlam''1 : lam'' j = ∑ l : Fin n, (G j l.castSucc) •
              ((1 : F) ⊗ₜ[K] (x l.castSucc - a l • x (Fin.last n))) := by
            simp only [lam'', lam', lamF, map_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hmap_term, hhAlg_gen]
          have hscalar : ∀ (r : F) (b : K) (u : F ⊗[K] B),
              r • (b • u) = (r * algebraMap K F b) • u := by
            intro r b u
            rw [← IsScalarTower.algebraMap_smul (R := K) F b u, ← mul_smul]
          have hterm : ∀ l : Fin n,
              (G j l.castSucc) •
                ((1 : F) ⊗ₜ[K] (x l.castSucc - a l • x (Fin.last n))) =
              (G j l.castSucc) • T l.castSucc -
                (G j l.castSucc * algebraMap K F (a l)) • T (Fin.last n) := by
            intro l
            rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, smul_sub, hscalar]
          have hmain : lam'' j + (c j) • T (Fin.last n) =
              (G j (Fin.last n)) • T (Fin.last n) +
                ∑ l : Fin n, (G j l.castSucc) • T l.castSucc := by
            have hc : c j = G j (Fin.last n) +
                ∑ l : Fin n, a l • G j l.castSucc := by
              simp [c, G]
            rw [hlam''1, Finset.sum_congr rfl (fun l _ => hterm l),
              Finset.sum_sub_distrib, hc, add_smul, Finset.sum_smul]
            have hL : (∑ l : Fin n,
                (G j l.castSucc * algebraMap K F (a l)) • T (Fin.last n)) =
                ∑ l : Fin n, (a l • G j l.castSucc) • T (Fin.last n) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp [Algebra.smul_def, mul_comm]
            rw [hL]
            abel
          have hfull : lamFull j = (G j (Fin.last n)) • T (Fin.last n) +
                ∑ l : Fin n, (G j l.castSucc) • T l.castSucc := by
            have hsum := Fin.sum_univ_castSucc (fun i : Fin (n + 1) =>
              algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F
                (MvPolynomial.X (j, i)) • T i)
            change (∑ i : Fin (n + 1),
              algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F
                (MvPolynomial.X (j, i)) • T i) = _
            exact hsum.trans (add_comm _ _)
          exact hfull.trans hmain.symm
        have hind_c : ∀ P : MvPolynomial (Fin d) F', P ≠ 0 →
            MvPolynomial.eval₂ hAlg.toRingHom c P ≠ 0 := by
          intro P hPne
          classical
          let R' := MvPolynomial (Fin d × Fin n) K
          -- coordinates of the generic matrix split into first `n` columns and last column
          let first : Fin d × Fin n → F := fun il => G il.1 il.2.castSucc
          let last : Fin d → F := fun j => G j (Fin.last n)
          let R0 : Subalgebra K F := Algebra.adjoin K (Set.range first)
          -- algebraic independence of the last column over the first columns
          have hY : AlgebraicIndependent K (fun il : Fin d × Fin (n + 1) => G il.1 il.2) := by
            simpa [G, genMatrix] using algIndependent_genMatrix K d (n + 1)
          let toE : Fin d × Fin (n + 1) → (Fin d ⊕ (Fin d × Fin n)) :=
            fun il => Fin.lastCases (motive := fun _ => Fin d ⊕ (Fin d × Fin n))
              (Sum.inl il.1) (fun l => Sum.inr (il.1, l)) il.2
          let invE : (Fin d ⊕ (Fin d × Fin n)) → Fin d × Fin (n + 1) :=
            fun s => match s with
              | Sum.inl j => (j, Fin.last n)
              | Sum.inr p => (p.1, p.2.castSucc)
          let e : Fin d × Fin (n + 1) ≃ (Fin d ⊕ (Fin d × Fin n)) :=
            { toFun := toE
              invFun := invE
              left_inv := by
                rintro ⟨j, k⟩
                change invE (toE (j, k)) = (j, k)
                refine Fin.lastCases ?_ ?_ k
                · simp [toE, invE]
                · intro l; simp [toE, invE]
              right_inv := by
                rintro (j | ⟨j, l⟩)
                · change toE (invE (Sum.inl j)) = Sum.inl j
                  simp [toE, invE]
                · change toE (invE (Sum.inr (j, l))) = Sum.inr (j, l)
                  simp [toE, invE] }
          have hY_e : AlgebraicIndependent K ((Sum.elim last first) ∘ e) := by
            convert hY using 1
            funext il
            rcases il with ⟨j, k⟩
            refine Fin.lastCases ?_ ?_ k
            · simp [e, toE, last]
            · intro l; simp [e, toE, first]
          have hSum : AlgebraicIndependent K (Sum.elim last first) :=
            (algebraicIndependent_equiv e).mp hY_e
          have hlast_ind : AlgebraicIndependent (Algebra.adjoin K (Set.range first)) last :=
            (AlgebraicIndependent.sumElim_iff.mp hSum).2
          -- the translation of the last column by a combination of first columns
          have hb_mem : ∀ j : Fin d,
              (∑ l : Fin n, a l • first (j, l)) ∈ R0 := by
            intro j
            refine Subalgebra.sum_mem _ fun l _ => ?_
            exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (j, l))) (a l)
          let b : Fin d → R0 := fun j =>
            ⟨∑ l : Fin n, a l • first (j, l), hb_mem j⟩
          have hc_eq : c = fun j => last j + (b j : F) := by
            funext j
            simp [c, last, first, b, G]
          have hc0 : AlgebraicIndependent R0 c := by
            let fmin : Fin d → MvPolynomial (Fin d) R0 :=
              fun j => MvPolynomial.X j + MvPolynomial.C (b j)
            let trans : MvPolynomial (Fin d) R0 ≃ₐ[R0] MvPolynomial (Fin d) R0 :=
              AlgEquiv.ofAlgHom
                (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (b j)))
                (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (b j)))
                (by
                  apply MvPolynomial.algHom_ext
                  intro j
                  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_sub,
                    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                  abel)
                (by
                  apply MvPolynomial.algHom_ext
                  intro j
                  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_sub,
                    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                  abel)
            have hf : AlgebraicIndependent R0 fmin := by
              rw [algebraicIndependent_iff_injective_aeval]
              have hcompRH : (MvPolynomial.aeval (R := R0) fmin).toRingHom =
                  trans.toAlgHom.toRingHom := by
                apply MvPolynomial.ringHom_ext
                · intro c
                  change MvPolynomial.aeval (R := R0) fmin (MvPolynomial.C c) =
                    trans (MvPolynomial.C c)
                  simp [trans, fmin]
                · intro j
                  change MvPolynomial.aeval (R := R0) fmin (MvPolynomial.X j) =
                    trans (MvPolynomial.X j)
                  simp [trans, fmin]
              have hcomp : ⇑(MvPolynomial.aeval (R := R0) fmin) = ⇑trans := by
                funext r
                have := congrArg (fun f => f r) hcompRH
                simpa using this
              rw [hcomp]
              exact trans.injective
            have hc0' : AlgebraicIndependent R0 (fun j => MvPolynomial.aeval last (fmin j)) :=
              AlgebraicIndependent.aeval_of_algebraicIndependent hlast_ind hf
            have hfun : (fun j => MvPolynomial.aeval last (fmin j)) =
                fun j => last j + (b j : F) := by
              funext j
              simp [fmin]
            rw [hfun] at hc0'
            rw [← hc_eq] at hc0'
            exact hc0'
          -- clear denominators of the coefficients of `P`
          have hdiv : ∀ m : Fin d →₀ ℕ, ∃ x y : R',
              y ∈ nonZeroDivisors R' ∧
                algebraMap R' F' x / algebraMap R' F' y = P.coeff m :=
            fun m => IsFractionRing.div_surjective R' (P.coeff m)
          choose xm ym hxy using hdiv
          have hym : ∀ m, ym m ∈ nonZeroDivisors R' := fun m => (hxy m).1
          have hxyeq : ∀ m, algebraMap R' F' (xm m) / algebraMap R' F' (ym m) =
              P.coeff m := fun m => (hxy m).2
          let S : R' := ∏ m ∈ P.support, ym m
          have hSne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ =>
            nonZeroDivisors.ne_zero (hym m)
          let am : (Fin d →₀ ℕ) → R' := fun m =>
            if hm : m ∈ P.support then
              xm m * ∏ m' ∈ P.support.erase m, ym m'
            else 0
          let A : MvPolynomial (Fin d) R' :=
            ∑ m ∈ P.support, MvPolynomial.monomial m (am m)
          have hAcoeff : ∀ n, A.coeff n = am n := by
            intro n
            simp only [A, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            by_cases hn : n ∈ P.support
            · rw [Finset.sum_eq_single n]
              · simp
              · intro k _ hkn
                simp [hkn]
              · intro hn'; exact (hn' hn).elim
            · have hamn : am n = 0 := by
                dsimp only [am]
                rw [dif_neg hn]
              rw [hamn]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkn : k ≠ n := fun h => hn (h ▸ hk)
              simp [hkn]
          have hyne : ∀ m, algebraMap R' F' (ym m) ≠ 0 := fun m =>
            (map_ne_zero_iff _ (IsFractionRing.injective R' F')).mpr
              (nonZeroDivisors.ne_zero (hym m))
          have hAeq : (A.map (algebraMap R' F')) = MvPolynomial.C (algebraMap R' F' S) * P := by
            ext n
            rw [MvPolynomial.coeff_map, hAcoeff]
            by_cases hn : n ∈ P.support
            · have hSsplit : algebraMap R' F' S = algebraMap R' F' (ym n) *
                  algebraMap R' F' (∏ m' ∈ P.support.erase n, ym m') := by
                have hSp : ym n * (∏ m' ∈ P.support.erase n, ym m') = S := by
                  simpa [S] using Finset.mul_prod_erase P.support ym hn
                rw [← hSp, map_mul]
              have hx_eq : algebraMap R' F' (xm n) =
                  P.coeff n * algebraMap R' F' (ym n) := by
                rw [← hxyeq n]
                exact (div_mul_cancel₀ _ (hyne n)).symm
              simp only [am, dif_pos hn, map_mul]
              rw [hx_eq, hSsplit, MvPolynomial.coeff_C_mul]
              ring
            · have hc0n : P.coeff n = 0 := by
                by_contra hne
                exact hn ((MvPolynomial.mem_support_iff).mpr hne)
              simp only [am, dif_neg hn, map_zero]
              rw [MvPolynomial.coeff_C_mul, hc0n, mul_zero]
          have hAne : A ≠ 0 := by
            intro hA0
            have hmap0 : A.map (algebraMap R' F') = 0 := by simp [hA0]
            rw [hAeq] at hmap0
            have hCS : (MvPolynomial.C (algebraMap R' F' S) :
                MvPolynomial (Fin d) F') ≠ 0 := by
              intro hC0
              have : algebraMap R' F' S = 0 := by simpa using hC0
              exact hSne ((IsFractionRing.injective R' F') (by simpa using this))
            exact (mul_eq_zero.mp hmap0).elim (fun h => hCS h) (fun h => hPne h)
          -- map coefficients to the subalgebra `R0`
          let firstR0 : Fin d × Fin n → R0 := fun il =>
            ⟨first il, Algebra.subset_adjoin (Set.mem_range_self il)⟩
          let gR0 : R' →+* R0 := (MvPolynomial.aeval (R := K) firstR0).toRingHom
          have hval_gR0 : (Subalgebra.val R0).toRingHom.comp gR0 = g.toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c
              change (Subalgebra.val R0) (gR0 (MvPolynomial.C c)) = g (MvPolynomial.C c)
              have h1 : gR0 (MvPolynomial.C c) = algebraMap K R0 c := by
                change (MvPolynomial.aeval (R := K) firstR0) (MvPolynomial.C c) = algebraMap K R0 c
                exact MvPolynomial.aeval_C firstR0 c
              rw [h1]
              exact ((Subalgebra.val R0).commutes c).trans (g.commutes c).symm
            · intro il
              change (Subalgebra.val R0) (gR0 (MvPolynomial.X il)) = g (MvPolynomial.X il)
              have h1 : gR0 (MvPolynomial.X il) = firstR0 il := by
                change (MvPolynomial.aeval (R := K) firstR0) (MvPolynomial.X il) = firstR0 il
                exact MvPolynomial.aeval_X firstR0 il
              rw [h1]
              change first il = (algebraMap (MvPolynomial (Fin d × Fin (n + 1)) K) F)
                (inclA (MvPolynomial.X il))
              simp [first, G, inclA]
          have hg_inj' : Function.Injective g := by
            intro p q hpq
            -- g = hAlg ∘ algebraMap, both injective
            have hlift : ∀ r : R', hAlg (algebraMap R' F' r) = g r := by
              intro r
              have hcoe : ⇑hAlg = ⇑(IsFractionRing.lift (g := g.toRingHom) hg_inj) := by
                exact IsFractionRing.coe_liftAlgHom (g := g) hg_inj
              rw [hcoe]
              exact IsFractionRing.lift_algebraMap (g := g.toRingHom) hg_inj r
            have h1 : hAlg (algebraMap R' F' p) = hAlg (algebraMap R' F' q) := by
              rw [hlift p, hlift q, hpq]
            exact IsFractionRing.injective R' F' (hAlg.injective h1)
          have hgR0_inj : Function.Injective gR0 := by
            intro p q hpq
            have hval_app : ∀ r : R', (gR0 r : F) = g r := by
              intro r
              have := congrArg (fun f => f r) hval_gR0
              simpa using this
            apply hg_inj'
            rw [← hval_app p, ← hval_app q]
            exact congrArg Subtype.val hpq
          let AR0 : MvPolynomial (Fin d) R0 := A.map gR0
          have hAR0ne : AR0 ≠ 0 := by
            intro h0
            apply hAne
            exact (MvPolynomial.map_injective gR0 hgR0_inj) (by simpa [AR0] using h0)
          -- suppose evaluation of `P` at `c` vanishes
          intro hzero
          -- evaluate the cleared-denominator identity
          have heval_A : MvPolynomial.eval₂ g.toRingHom c A = 0 := by
            have h1 : MvPolynomial.eval₂ hAlg.toRingHom c
                (A.map (algebraMap R' F')) = 0 := by
              rw [hAeq, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hzero, mul_zero]
            change (MvPolynomial.eval₂Hom hAlg.toRingHom c)
              (A.map (algebraMap R' F')) = 0 at h1
            rw [MvPolynomial.eval₂Hom_map_hom] at h1
            have hcomp : (hAlg.toRingHom.comp (algebraMap R' F')) = g.toRingHom := by
              refine RingHom.ext fun r => ?_
              have hcoe : ⇑hAlg = ⇑(IsFractionRing.lift (g := g.toRingHom) hg_inj) :=
                IsFractionRing.coe_liftAlgHom (g := g) hg_inj
              change hAlg (algebraMap R' F' r) = g r
              rw [hcoe]
              exact IsFractionRing.lift_algebraMap (g := g.toRingHom) hg_inj r
            rw [hcomp] at h1
            exact h1
          -- express this as evaluation of `AR0` over `R0`
          have hcoeff_comp : (algebraMap R0 F).comp gR0 = g.toRingHom := by
            have : (algebraMap R0 F) = (Subalgebra.val R0).toRingHom := rfl
            rw [this]
            exact hval_gR0
          have heval_R0 : MvPolynomial.aeval c AR0 = 0 := by
            have h1 := MvPolynomial.eval₂Hom_map_hom gR0 c (algebraMap R0 F) A
            have h2 : MvPolynomial.eval₂ (algebraMap R0 F) c AR0 =
                MvPolynomial.eval₂ g.toRingHom c A := by
              change (MvPolynomial.eval₂Hom (algebraMap R0 F) c) (A.map gR0) =
                (MvPolynomial.eval₂Hom g.toRingHom c) A
              rw [← hcoeff_comp]
              exact h1
            rw [MvPolynomial.aeval_def, h2, heval_A]
          have hAR0zero : AR0 = 0 := (algebraicIndependent_iff.mp hc0) AR0 heval_R0
          exact hAR0ne hAR0zero
        exact perturb_finite hAlg lam' hih (x (Fin.last n)) c hind_c lamFull hlam

end DenisAxSchanuel

namespace DenisAxSchanuel

open MvPolynomial
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 400000 in
/-- Universal cleared-denominator integral relation obtained from generic finiteness of the
generic linear combinations `λ = Λ x`. -/
theorem exists_universal_relation_of_generic_finite
    {K B : Type u} [Field K] [CommRing B] [Algebra K B] [IsDomain B]
    {d n : ℕ} (x : Fin n → B)
    (hfin : (MvPolynomial.aeval (R := Fgen K d n)
      (lamF (K := K) x (genMatrix K d n))).Finite) (l : Fin n) :
    ∃ (cl : MvPolynomial (Fin d × Fin n) K),
      cl ≠ 0 ∧
      ∃ (D : ℕ) (Ψ : Polynomial (MvPolynomial (Fin d)
          (MvPolynomial (Fin d × Fin n) K))),
        0 < D ∧ Ψ.coeff D = MvPolynomial.C cl ∧
        (∀ k, D < k → Ψ.coeff k = 0) ∧
        Polynomial.eval₂
          (MvPolynomial.eval₂Hom
            ((algebraMap (Fgen K d n) (Fgen K d n ⊗[K] B)).comp
              (algebraMap (MvPolynomial (Fin d × Fin n) K) (Fgen K d n)))
            (lamF (K := K) x (genMatrix K d n)))
          ((1 : Fgen K d n) ⊗ₜ[K] x l) Ψ = 0 := by
  classical
  let S0 := MvPolynomial (Fin d × Fin n) K
  let F := Fgen K d n
  let Rint := MvPolynomial (Fin d) S0
  let Sint := MvPolynomial (Fin d) F
  let M : Submonoid Rint := (nonZeroDivisors S0).map (MvPolynomial.C : S0 →+* Rint)
  letI : Algebra Rint Sint := (MvPolynomial.map (algebraMap S0 F)).toAlgebra
  haveI hloc : IsLocalization M Sint :=
    MvPolynomial.isLocalization (σ := Fin d) (R := S0) (nonZeroDivisors S0) F
  let A := F ⊗[K] B
  let z : Fin n → A := fun l => (1 : F) ⊗ₜ[K] x l
  let aevalF : Sint →ₐ[F] A := MvPolynomial.aeval (R := F)
    (lamF (K := K) x (genMatrix K d n))
  have hzint : aevalF.toRingHom.IsIntegralElem (z l) :=
    (RingHom.Finite.to_isIntegral (f := aevalF.toRingHom) hfin) (z l)
  obtain ⟨q, hqmon, hqzero⟩ := hzint
  let Ψ : Polynomial Rint := IsLocalization.integerNormalization M q
  obtain ⟨b, hbM, hbmap⟩ := IsLocalization.integerNormalization_spec (R := Rint) (S := Sint) M q
  obtain ⟨r, hr, hrb⟩ := Submonoid.mem_map.mp hbM
  subst hrb
  have hrne : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have hmapinj : Function.Injective (MvPolynomial.map (algebraMap S0 F) : Rint →+* Sint) := by
    apply MvPolynomial.map_injective
    exact IsFractionRing.injective S0 F
  have hbmap_coeff : ∀ k : ℕ, (MvPolynomial.map (algebraMap S0 F)) (Ψ.coeff k) =
      MvPolynomial.C (algebraMap S0 F r) * q.coeff k := by
    intro k
    have hc := congrArg (fun p : Polynomial Sint => p.coeff k) hbmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at hc
    change algebraMap Rint Sint (Ψ.coeff k) =
      MvPolynomial.C (algebraMap S0 F r) * q.coeff k
    rw [hc, Algebra.smul_def]
    change (MvPolynomial.map (algebraMap S0 F)) (MvPolynomial.C r) * q.coeff k =
      MvPolynomial.C (algebraMap S0 F r) * q.coeff k
    simp
  have hΨtop : Ψ.coeff q.natDegree = MvPolynomial.C r := by
    apply hmapinj
    rw [hbmap_coeff q.natDegree, hqmon.coeff_natDegree, mul_one]
    simp
  have hΨhigh : ∀ k, q.natDegree < k → Ψ.coeff k = 0 := by
    intro k hk
    apply hmapinj
    rw [hbmap_coeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero, map_zero]
  have hqdegpos : 0 < q.natDegree := by
    by_contra hle
    have h0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hq1 : q = 1 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_one]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte]
        simpa [h0] using hqmon.coeff_natDegree
      · simp only [hk, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hq1, Polynomial.eval₂_one] at hqzero
    exact one_ne_zero hqzero
  refine ⟨r, hrne, q.natDegree, Ψ, hqdegpos, hΨtop, hΨhigh, ?_⟩
  -- evaluate the cleared relation
  let χ : Rint →+* A := MvPolynomial.eval₂Hom
    ((algebraMap F A).comp (algebraMap S0 F))
    (lamF (K := K) x (genMatrix K d n))
  have hχ : χ = aevalF.toRingHom.comp (MvPolynomial.map (algebraMap S0 F) : Rint →+* Sint) := by
    apply RingHom.ext
    intro p
    symm
    change (MvPolynomial.aeval (R := F) (lamF (K := K) x (genMatrix K d n)))
      (MvPolynomial.map (algebraMap S0 F) p) = χ p
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.eval₂Hom_map_hom (algebraMap S0 F)
      (lamF (K := K) x (genMatrix K d n)) (algebraMap F A) p
  have hmapΨ : Polynomial.eval₂ χ (z l) Ψ =
      Polynomial.eval₂ aevalF.toRingHom (z l)
        (Polynomial.map (MvPolynomial.map (algebraMap S0 F)) Ψ) := by
    rw [hχ]
    exact (Polynomial.eval₂_map (algebraMap Rint Sint) aevalF.toRingHom (z l)).symm
  have hbmap' : Polynomial.map (MvPolynomial.map (algebraMap S0 F)) Ψ =
      (MvPolynomial.C r : Rint) • q := by
    change Polynomial.map (algebraMap Rint Sint) Ψ = _
    exact hbmap
  rw [hmapΨ, hbmap']
  have hscale : (MvPolynomial.C r : Rint) • q =
      (Polynomial.C (MvPolynomial.C (algebraMap S0 F r)) : Polynomial Sint) * q := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, Algebra.smul_def]
    congr 1
    change algebraMap Rint Sint (MvPolynomial.C r) =
      MvPolynomial.C (algebraMap S0 F r)
    change (MvPolynomial.map (algebraMap S0 F)) (MvPolynomial.C r) = _
    simp
  rw [hscale, Polynomial.eval₂_mul, hqzero, mul_zero]

end DenisAxSchanuel
