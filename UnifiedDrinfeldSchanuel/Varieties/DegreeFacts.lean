module

public import UnifiedDrinfeldSchanuel.Varieties.Degree
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.RingTheory.FiniteType.PointSeparation

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Degree facts V1-V5 (frozen; moved here from `Varieties/Basic.lean` so that their proofs can use
the degree-theory leaves of `Varieties/Degree.lean`, which imports `Basic`). Statements unchanged.
-/

namespace DenisAxSchanuel.Var

open MvPolynomial
open scoped TensorProduct

variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] {m : ℕ}
variable {F Ω}
variable [IsAlgClosed Ω]

/-! ### V1–V4. Heintz's facts (`fact:heintz`) -/

private noncomputable def polyBaseChangeEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} :
    MvPolynomial (Fin m) K ⊗[K] L ≃+* MvPolynomial (Fin m) L :=
  (Algebra.TensorProduct.comm K (MvPolynomial (Fin m) K) L).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv K L).toRingEquiv

private lemma polyBaseChangeEquiv_tmul_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (q : MvPolynomial (Fin m) K) :
    polyBaseChangeEquiv (K := K) (L := L) (m := m) (q ⊗ₜ[K] (1 : L)) =
      MvPolynomial.map (algebraMap K L) q := by
  change (MvPolynomial.algebraTensorAlgEquiv K L)
    ((Algebra.TensorProduct.comm K (MvPolynomial (Fin m) K) L)
      (q ⊗ₜ[K] (1 : L))) = _
  rw [Algebra.TensorProduct.comm_tmul]
  rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) K L) ((1 : L) ⊗ₜ[K] q) =
      (1 : L) • MvPolynomial.map (algebraMap K L) q from
    MvPolynomial.algebraTensorAlgEquiv_tmul (R := K) (A := L) (σ := Fin m) (1 : L) q]
  simp

private noncomputable def quotientTensorPolyEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    (MvPolynomial (Fin m) K ⧸ p) ⊗[K] L ≃+*
      (MvPolynomial (Fin m) K ⊗[K] L) ⧸
        p.map (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := L)
    (A := MvPolynomial (Fin m) K) p).toRingEquiv

private lemma quotientTensorPolyEquiv_mk_tmul_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (q : MvPolynomial (Fin m) K) :
    quotientTensorPolyEquiv (L := L) p
        (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) =
      Ideal.Quotient.mk _ (q ⊗ₜ[K] (1 : L)) := by
  change (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := L)
    (A := MvPolynomial (Fin m) K) p)
      (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) = _
  rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul]

private lemma quotientTensorPolyEquiv_mk_tmul {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (q : MvPolynomial (Fin m) K) (l : L) :
    quotientTensorPolyEquiv (L := L) p
        (Ideal.Quotient.mk p q ⊗ₜ[K] l) =
      Ideal.Quotient.mk _ (q ⊗ₜ[K] l) := by
  change (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := L)
    (A := MvPolynomial (Fin m) K) p)
      (Ideal.Quotient.mk p q ⊗ₜ[K] l) = _
  rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul]

private lemma polyBaseChangeEquiv_one_tmul {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (l : L) :
    polyBaseChangeEquiv (K := K) (L := L) (m := m)
        ((1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l) =
      MvPolynomial.C l := by
  change (MvPolynomial.algebraTensorAlgEquiv K L)
    ((Algebra.TensorProduct.comm K (MvPolynomial (Fin m) K) L)
      ((1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l)) = _
  rw [Algebra.TensorProduct.comm_tmul]
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
  rw [map_one]
  change l • (1 : MvPolynomial (Fin m) L) = MvPolynomial.C l
  rw [Algebra.smul_def l (1 : MvPolynomial (Fin m) L), mul_one]
  rfl

private lemma polyBaseChangeEquiv_comp_algebraMap {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} :
    (polyBaseChangeEquiv (K := K) (L := L) (m := m)).toRingHom.comp
        (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) =
      MvPolynomial.map (algebraMap K L) := by
  apply RingHom.ext
  intro q
  have h1 : algebraMap (MvPolynomial (Fin m) K)
      (MvPolynomial (Fin m) K ⊗[K] L) q = q ⊗ₜ[K] (1 : L) := rfl
  rw [RingHom.comp_apply, h1]
  exact polyBaseChangeEquiv_tmul_one q

private noncomputable def quotientPolyBaseEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    (MvPolynomial (Fin m) K ⊗[K] L) ⧸
        p.map (algebraMap (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K ⊗[K] L)) ≃+*
      (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) := by
  have hmap : p.map (MvPolynomial.map (algebraMap K L)) =
      (p.map (algebraMap (MvPolynomial (Fin m) K)
        (MvPolynomial (Fin m) K ⊗[K] L))).map (polyBaseChangeEquiv).toRingHom := by
    rw [Ideal.map_map, polyBaseChangeEquiv_comp_algebraMap (K := K) (L := L) (m := m)]
  exact Ideal.quotientEquiv _ _ polyBaseChangeEquiv hmap

private lemma quotientPolyBaseEquiv_mk {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (q : MvPolynomial (Fin m) K) :
    quotientPolyBaseEquiv (L := L) p (Ideal.Quotient.mk _ (q ⊗ₜ[K] (1 : L))) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K L) q) := by
  change Ideal.Quotient.mk _ (polyBaseChangeEquiv (K := K) (L := L) (m := m)
    (q ⊗ₜ[K] (1 : L))) = _
  rw [polyBaseChangeEquiv_tmul_one q]

private lemma quotientPolyBaseEquiv_mk_one_tmul {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) (l : L) :
    quotientPolyBaseEquiv (L := L) p
        (Ideal.Quotient.mk _ ((1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l)) =
      Ideal.Quotient.mk _ (MvPolynomial.C l) := by
  change Ideal.Quotient.mk _ (polyBaseChangeEquiv (K := K) (L := L) (m := m)
    ((1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l)) = _
  rw [polyBaseChangeEquiv_one_tmul l]

private noncomputable def baseChangeQuotEquiv {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) :
    L ⊗[K] (MvPolynomial (Fin m) K ⧸ p) ≃+*
      (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) :=
  (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv.trans
    ((quotientTensorPolyEquiv (L := L) p).trans (quotientPolyBaseEquiv (L := L) p))

private lemma baseChangeQuotEquiv_one_tmul {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (q : MvPolynomial (Fin m) K) :
    baseChangeQuotEquiv (L := L) p ((1 : L) ⊗ₜ[K] (Ideal.Quotient.mk p q)) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K L) q) := by
  change quotientPolyBaseEquiv (L := L) p
    (quotientTensorPolyEquiv (L := L) p
      ((Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv
        ((1 : L) ⊗ₜ[K] (Ideal.Quotient.mk p q)))) = _
  have hcomm : (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p))
      ((1 : L) ⊗ₜ[K] (Ideal.Quotient.mk p q)) =
      (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) := by
    rw [Algebra.TensorProduct.comm_tmul]
  rw [show (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv
        ((1 : L) ⊗ₜ[K] (Ideal.Quotient.mk p q)) =
      (Ideal.Quotient.mk p q ⊗ₜ[K] (1 : L)) from hcomm]
  rw [quotientTensorPolyEquiv_mk_tmul_one, quotientPolyBaseEquiv_mk]

private lemma baseChangeQuotEquiv_tmul_one_left {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K)) (l : L) :
    baseChangeQuotEquiv (L := L) p
        (l ⊗ₜ[K] (1 : MvPolynomial (Fin m) K ⧸ p)) =
      algebraMap L (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) l := by
  change quotientPolyBaseEquiv (L := L) p
    (quotientTensorPolyEquiv (L := L) p
      ((Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv
        (l ⊗ₜ[K] (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K))))) = _
  have hcomm : (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p))
      (l ⊗ₜ[K] (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K))) =
      (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l) := by
    rw [Algebra.TensorProduct.comm_tmul]
  rw [show (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toRingEquiv
        (l ⊗ₜ[K] (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K))) =
      (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l) from hcomm]
  change quotientPolyBaseEquiv (L := L) p
    (quotientTensorPolyEquiv (L := L) p
      (Ideal.Quotient.mk p (1 : MvPolynomial (Fin m) K) ⊗ₜ[K] l)) = _
  rw [quotientTensorPolyEquiv_mk_tmul, quotientPolyBaseEquiv_mk_one_tmul]
  exact (Ideal.Quotient.mk_algebraMap (R₁ := L) (I :=
    p.map (MvPolynomial.map (algebraMap K L))) l).symm

private lemma baseChangeQuotEquiv_smul_left {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (p : Ideal (MvPolynomial (Fin m) K))
    (l : L) (x : L ⊗[K] (MvPolynomial (Fin m) K ⧸ p)) :
    baseChangeQuotEquiv (L := L) p (l • x) =
      l • baseChangeQuotEquiv (L := L) p x := by
  classical
  letI : Algebra L (L ⊗[K] (MvPolynomial (Fin m) K ⧸ p)) :=
    Algebra.TensorProduct.leftAlgebra
  let e := baseChangeQuotEquiv (L := L) p
  let g : L →+* L ⊗[K] (MvPolynomial (Fin m) K ⧸ p) :=
    (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := L)
      (B := MvPolynomial (Fin m) K ⧸ p))
  have hg : g l = l ⊗ₜ[K] (1 : MvPolynomial (Fin m) K ⧸ p) := rfl
  have hsmul : l • x = g l * x := by
    rw [Algebra.smul_def l x]
    congr 1
  have hgl : e (g l) = algebraMap L (MvPolynomial (Fin m) L ⧸
      p.map (MvPolynomial.map (algebraMap K L))) l := by
    rw [hg]
    exact baseChangeQuotEquiv_tmul_one_left p l
  calc e (l • x) = e (g l * x) := by rw [hsmul]
    _ = e (g l) * e x := by rw [map_mul]
    _ = (algebraMap L (MvPolynomial (Fin m) L ⧸
        p.map (MvPolynomial.map (algebraMap K L))) l) * e x := by rw [hgl]
    _ = l • e x := by rw [Algebra.smul_def l (e x)]

set_option maxHeartbeats 1000000 in
private lemma map_prime_of_isAlgClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [hp : p.IsPrime] :
    (p.map (MvPolynomial.map (algebraMap K L))).IsPrime := by
  classical
  let e := baseChangeQuotEquiv (L := L) p
  haveI hdom1 : IsDomain ((MvPolynomial (Fin m) K ⧸ p) ⊗[K] L) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed (K := K)
      (MvPolynomial (Fin m) K ⧸ p) L
  haveI hdom2 : IsDomain (L ⊗[K] (MvPolynomial (Fin m) K ⧸ p)) :=
    (Algebra.TensorProduct.comm K L (MvPolynomial (Fin m) K ⧸ p)).toMulEquiv.isDomain_iff.mpr hdom1
  haveI hdom3 : IsDomain (MvPolynomial (Fin m) L ⧸
      p.map (MvPolynomial.map (algebraMap K L))) := e.toMulEquiv.isDomain_iff.mp hdom2
  exact (Ideal.Quotient.isDomain_iff_prime (I :=
    p.map (MvPolynomial.map (algebraMap K L)))).mp hdom3



open DenisAxSchanuel.Var

private lemma quotientMap_prime_injective {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] :
    Function.Injective (Ideal.quotientMap
      (p.map (MvPolynomial.map (algebraMap K L)))
      (MvPolynomial.map (algebraMap K L)) Ideal.le_comap_map) := by
  classical
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  let ψ : MvPolynomial (Fin m) K ⧸ p →+*
      MvPolynomial (Fin m) L ⧸ p.map φ :=
    Ideal.quotientMap (p.map φ) φ Ideal.le_comap_map
  let e := baseChangeQuotEquiv (L := L) p
  let j : MvPolynomial (Fin m) K ⧸ p →+*
      L ⊗[K] (MvPolynomial (Fin m) K ⧸ p) :=
    (Algebra.TensorProduct.includeRight (R := K) (A := L)
      (B := MvPolynomial (Fin m) K ⧸ p)).toRingHom
  have hcomp : ψ = e.toRingHom.comp j := by
    apply RingHom.ext
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) x
    change Ideal.quotientMap (p.map φ) φ Ideal.le_comap_map
        (Ideal.Quotient.mk p q) =
      e (Algebra.TensorProduct.includeRight (R := K) (A := L)
        (B := MvPolynomial (Fin m) K ⧸ p) (Ideal.Quotient.mk p q))
    rw [Ideal.quotientMap_mk, Algebra.TensorProduct.includeRight_apply]
    exact (baseChangeQuotEquiv_one_tmul (L := L) p q).symm
  have hψ : ψ = e.toRingHom.comp j := hcomp
  change Function.Injective ψ
  rw [hcomp]
  refine e.injective.comp ?_
  exact Algebra.TensorProduct.includeRight_injective (R := K) (A := L)
    (B := MvPolynomial (Fin m) K ⧸ p) (algebraMap K L).injective

private lemma map_monomial_one {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {m : ℕ} (n : Fin m →₀ ℕ) :
    MvPolynomial.map (algebraMap K L) (MvPolynomial.monomial n (1 : K)) =
      MvPolynomial.monomial n (1 : L) := by
  rw [MvPolynomial.map_monomial]
  simp

private lemma finrank_map_of_ideal_eq {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {I J : Ideal R} (h : I = J) (P : Submodule K R) :
    Module.finrank K (P.map (Ideal.Quotient.mkₐ K I).toLinearMap) =
      Module.finrank K (P.map (Ideal.Quotient.mkₐ K J).toLinearMap) := by
  let e := Ideal.quotientEquivAlgOfEq K h
  have hcomp : ∀ r : R, e.toLinearEquiv.toLinearMap
      ((Ideal.Quotient.mkₐ K I).toLinearMap r) =
      (Ideal.Quotient.mkₐ K J).toLinearMap r := by
    intro r
    change e (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r
    exact Ideal.quotientEquivAlgOfEq_mk K h r
  have hmap : (P.map (Ideal.Quotient.mkₐ K I).toLinearMap).map
        e.toLinearEquiv.toLinearMap =
      P.map (Ideal.Quotient.mkₐ K J).toLinearMap := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Submodule.mem_map.mp hy with ⟨r, hr, rfl⟩
      refine Submodule.mem_map.mpr ⟨r, hr, ?_⟩
      exact hcomp r
    · intro hz
      rcases Submodule.mem_map.mp hz with ⟨r, hr, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨(Ideal.Quotient.mkₐ K I).toLinearMap r, ?_, ?_⟩
      · exact Submodule.mem_map.mpr ⟨r, hr, rfl⟩
      · exact (hcomp r).symm
  have he := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
    e.toLinearEquiv.injective
    (P.map (Ideal.Quotient.mkₐ K I).toLinearMap)).finrank_eq
  rw [hmap] at he
  exact he

set_option maxHeartbeats 1000000 in
private lemma HF_baseChange_prime {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] [IsAlgClosed L] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] (H : ℕ) :
    HF K (zeroLocus K p) H =
      HF L (zeroLocus L (p.map (MvPolynomial.map (algebraMap K L)))) H := by
  classical
  let R := MvPolynomial (Fin m) K
  let S := MvPolynomial (Fin m) L
  let φ : R →+* S := MvPolynomial.map (algebraMap K L)
  let pL : Ideal S := p.map φ
  haveI hpL : pL.IsPrime := map_prime_of_isAlgClosed (L := L) p
  have hvanK : vanishingIdeal K (zeroLocus K p) = p :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus p
  have hvanL : vanishingIdeal L (zeroLocus L pL) = pL :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus pL
  let qK : R →ₗ[K] R ⧸ p := (Ideal.Quotient.mkₐ K p).toLinearMap
  let qL : S →ₗ[L] S ⧸ pL := (Ideal.Quotient.mkₐ L pL).toLinearMap
  -- The finite set of monomials of total degree at most H.
  let T : Set (Fin m →₀ ℕ) := {n | n.degree ≤ H}
  have hTfin : T.Finite := Finsupp.finite_of_degree_le (σ := Fin m) H
  let sK : Set (R ⧸ p) := Set.range fun n : T => qK (MvPolynomial.monomial n.1 1)
  let sL : Set (S ⧸ pL) := Set.range fun n : T => qL (MvPolynomial.monomial n.1 1)
  have hspanK : (restrictTotalDegree (Fin m) K H).map qK = Submodule.span K sK := by
    have hP : restrictTotalDegree (Fin m) K H =
        Submodule.span K ((fun n => MvPolynomial.monomial n (1 : K)) '' T) := by
      rw [restrictTotalDegree]
      exact MvPolynomial.restrictSupport_eq_span (R := K) (σ := Fin m) T
    rw [hP, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n.1, n.2, rfl⟩, rfl⟩
  have hspanL : (restrictTotalDegree (Fin m) L H).map qL = Submodule.span L sL := by
    have hP : restrictTotalDegree (Fin m) L H =
        Submodule.span L ((fun n => MvPolynomial.monomial n (1 : L)) '' T) := by
      rw [restrictTotalDegree]
      exact MvPolynomial.restrictSupport_eq_span (R := L) (σ := Fin m) T
    rw [hP, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n.1, n.2, rfl⟩, rfl⟩
  -- The induced map between quotient rings.
  let ψ : R ⧸ p →+* S ⧸ pL :=
    Ideal.quotientMap pL φ Ideal.le_comap_map
  have hψinj : Function.Injective ψ := quotientMap_prime_injective (L := L) p
  let φalg : R →ₐ[K] S := MvPolynomial.mapAlgHom (Algebra.ofId K L)
  have hφ_lin : ∀ (c : K) (q : R), φ (c • q) = c • φ q := by
    intro c q
    change φalg (c • q) = c • φalg q
    exact φalg.toLinearMap.map_smul c q
  let ψlin : R ⧸ p →ₗ[K] S ⧸ pL :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := by
        intro c x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := p) x
        change ψ (c • Ideal.Quotient.mk p q) = c • ψ (Ideal.Quotient.mk p q)
        rw [show c • Ideal.Quotient.mk p q =
            Ideal.Quotient.mk p (c • q) from
          (map_smul (Ideal.Quotient.mkₐ K p).toLinearMap c q).symm]
        rw [show ψ (Ideal.Quotient.mk p (c • q)) =
            Ideal.Quotient.mk pL (φ (c • q)) from Ideal.quotientMap_mk]
        rw [show c • ψ (Ideal.Quotient.mk p q) =
            Ideal.Quotient.mk pL (c • φ q) from
          (map_smul (Ideal.Quotient.mkₐ K pL).toLinearMap c (φ q)).symm]
        rw [hφ_lin c q] }
  have hψsK : sL = ψlin '' sK := by
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨qK (MvPolynomial.monomial n.1 1), ⟨n, rfl⟩, ?_⟩
      change ψ (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1)) =
        Ideal.Quotient.mk pL (MvPolynomial.monomial n.1 (1 : L))
      rw [show ψ (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1)) =
        Ideal.Quotient.mk pL (φ (MvPolynomial.monomial n.1 1)) from Ideal.quotientMap_mk]
      congr 1
      exact map_monomial_one n.1
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      change Ideal.Quotient.mk pL (MvPolynomial.monomial n.1 (1 : L)) =
        ψ (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1))
      rw [show ψ (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1)) =
        Ideal.Quotient.mk pL (φ (MvPolynomial.monomial n.1 1)) from Ideal.quotientMap_mk]
      congr 1
      exact (map_monomial_one n.1).symm
  haveI : Fintype T := hTfin.fintype
  have hfinK : Module.Finite K (Submodule.span K sK) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hfinM : Module.Finite K (Submodule.span K sL) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  -- The ring equivalence is linear over L.
  let e := baseChangeQuotEquiv (L := L) p
  letI : Algebra L (L ⊗[K] (R ⧸ p)) := Algebra.TensorProduct.leftAlgebra
  let eL : L ⊗[K] (R ⧸ p) ≃ₗ[L] S ⧸ pL :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun l x => baseChangeQuotEquiv_smul_left p l x }
  -- Finrank of the K-span of sL equals that of sK, by injectivity of ψ.
  have hspanK_compare : Module.finrank K (Submodule.span K sK) =
      Module.finrank K (Submodule.span K sL) := by
    have hmap : (Submodule.span K sK).map ψlin = Submodule.span K sL := by
      rw [Submodule.map_span, ← hψsK]
    exact (Submodule.equivMapOfInjective ψlin hψinj
      (Submodule.span K sK)).finrank_eq.trans (by rw [hmap])
  -- Finrank of the L-span is the same as that of the K-span, via `L ⊗`.
  have hspanThem : Module.finrank L (Submodule.span L sL) =
      Module.finrank K (Submodule.span K sK) := by
    let pK : Submodule K (R ⧸ p) := Submodule.span K sK
    let mk : (R ⧸ p) →ₗ[K] L ⊗[K] (R ⧸ p) :=
      TensorProduct.mk K L (R ⧸ p) 1
    have hbase : pK.baseChange L = Submodule.span L (mk '' sK) := by
      rw [Submodule.baseChange_eq_span]
      have hmap : pK.map mk = Submodule.span K (mk '' sK) := by
        dsimp [pK]
        exact Submodule.map_span mk sK
      rw [hmap]
      exact Submodule.span_span_of_tower K L (mk '' sK)
    have hmap_base : (pK.baseChange L).map eL.toLinearMap =
        Submodule.span L sL := by
      apply le_antisymm
      · rw [hbase, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rcases hx with ⟨n, rfl⟩
        change e ((1 : L) ⊗ₜ[K]
          (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1))) ∈ _
        rw [baseChangeQuotEquiv_one_tmul, map_monomial_one]
        refine Submodule.subset_span ⟨n, ?_⟩
        rfl
      · rw [Submodule.span_le]
        rintro z ⟨n, rfl⟩
        let x : L ⊗[K] (R ⧸ p) :=
          mk (qK (MvPolynomial.monomial n.1 1))
        have hxmem : x ∈ pK.baseChange L := by
          rw [hbase]
          refine Submodule.subset_span ⟨_, ⟨n, rfl⟩, rfl⟩
        refine Submodule.mem_map.mpr ⟨x, hxmem, ?_⟩
        change e ((1 : L) ⊗ₜ[K]
          (Ideal.Quotient.mk p (MvPolynomial.monomial n.1 1))) =
          qL (MvPolynomial.monomial n.1 (1 : L))
        rw [baseChangeQuotEquiv_one_tmul, map_monomial_one]
        rfl
    have hfin_base : Module.finrank L (pK.baseChange L) =
        Module.finrank L (L ⊗[K] pK) := by
      let incl : pK →ₗ[K] (R ⧸ p) := pK.subtype
      have hinj : Function.Injective (incl.baseChange L) := by
        rw [LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_preserves_injective_linearMap (M := L)
          incl pK.injective_subtype
      have hto : Function.Injective (pK.toBaseChange L) := by
        intro a b hab
        apply hinj
        exact congrArg Subtype.val hab
      have hbij : Function.Bijective (pK.toBaseChange L) :=
        ⟨hto, pK.toBaseChange_surjective L⟩
      exact (LinearEquiv.ofBijective (pK.toBaseChange L) hbij).symm.finrank_eq
    have hfin_tensor : Module.finrank L (L ⊗[K] pK) = Module.finrank K pK := by
      let b := Module.Basis.ofVectorSpace K pK
      rw [Module.finrank_eq_card_basis (b.baseChange L),
        Module.finrank_eq_card_basis b]
    have hfin_map : Module.finrank L (pK.baseChange L) =
        Module.finrank L (Submodule.span L sL) := by
      have he := (Submodule.equivMapOfInjective eL.toLinearMap eL.injective
        (pK.baseChange L)).finrank_eq
      rw [hmap_base] at he
      exact he
    calc Module.finrank L (Submodule.span L sL)
        = Module.finrank L (pK.baseChange L) := hfin_map.symm
      _ = Module.finrank L (L ⊗[K] pK) := hfin_base
      _ = Module.finrank K pK := hfin_tensor
  -- Rewrite the Hilbert functions as finranks of these spans.
  have hHFK : HF K (zeroLocus K p) H =
      Module.finrank K (Submodule.span K sK) := by
    unfold HF
    exact (finrank_map_of_ideal_eq hvanK (restrictTotalDegree (Fin m) K H)).trans
      (by rw [hspanK])
  have hHFL : HF L (zeroLocus L pL) H =
      Module.finrank L (Submodule.span L sL) := by
    unfold HF
    exact (finrank_map_of_ideal_eq hvanL (restrictTotalDegree (Fin m) L H)).trans
      (by rw [hspanL])
  rw [hHFK, hHFL]
  exact hspanThem.symm


private lemma zeroLocus_map_ideal_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m : ℕ} (I : Ideal (MvPolynomial (Fin m) K)) :
    zeroLocus L I =
      zeroLocus L (I.map (MvPolynomial.map (algebraMap K L))) := by
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  ext x
  change (∀ p ∈ I, (MvPolynomial.aeval (R := K) x) p = 0) ↔
    (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := L) x) p = 0)
  have hcomap : Ideal.comap φ
      (RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom) =
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [show (MvPolynomial.aeval (R := L) x) (φ q) =
        (MvPolynomial.aeval (R := K) x) q from
      MvPolynomial.aeval_map_algebraMap (A := L) x q]
  constructor
  · intro h p hp
    have hI : I ≤ Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom) := by
      rw [hcomap]
      exact h
    exact (Ideal.map_le_iff_le_comap).mpr hI hp
  · intro h q hq
    have hz := h (φ q) (Ideal.mem_map_of_mem _ hq)
    rwa [show (MvPolynomial.aeval (R := L) x) (φ q) =
        (MvPolynomial.aeval (R := K) x) q from
      MvPolynomial.aeval_map_algebraMap (A := L) x q] at hz

set_option maxHeartbeats 1000000 in
private lemma degIrr_zeroLocus_map_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] [IsAlgClosed L] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] :
    degIrr (zeroLocus K p) =
      degIrr (zeroLocus L (p.map (MvPolynomial.map (algebraMap K L)))) := by
  classical
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  let pL : Ideal (MvPolynomial (Fin m) L) := p.map φ
  have hdim : dim (zeroLocus K p) = dim (zeroLocus L pL) := by
    calc dim (zeroLocus K p) = dim (zeroLocus L p) :=
          dim_zeroLocus_eq (F := K) (Ω := K) (m := m) L p
      _ = dim (zeroLocus L pL) := by rw [zeroLocus_map_ideal_eq p]
  have hHF : ∀ H : ℕ, HF K (zeroLocus K p) H = HF L (zeroLocus L pL) H := by
    intro H
    exact HF_baseChange_prime (K := K) (L := L) (m := m) p H
  have hpred : ∀ δ : ℕ,
      (∃ e : ℕ, dim (zeroLocus K p) = e ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H in Filter.atTop,
        (Module.finrank K ((restrictTotalDegree (Fin m) K H).map
          (Ideal.Quotient.mkₐ K (vanishingIdeal K (zeroLocus K p))).toLinearMap) : ℝ) *
            e.factorial ≤ (δ + ε) * (H : ℝ) ^ e) ↔
      (∃ e : ℕ, dim (zeroLocus L pL) = e ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H in Filter.atTop,
        (Module.finrank L ((restrictTotalDegree (Fin m) L H).map
          (Ideal.Quotient.mkₐ L (vanishingIdeal L (zeroLocus L pL))).toLinearMap) : ℝ) *
            e.factorial ≤ (δ + ε) * (H : ℝ) ^ e) := by
    intro δ
    constructor <;> rintro ⟨e, he, hbound⟩ <;> refine ⟨e, ?_, ?_⟩
    · exact hdim.symm.trans he
    · intro ε hε
      filter_upwards [hbound ε hε] with H hH
      change (HF K (zeroLocus K p) H : ℝ) * e.factorial ≤
        (δ + ε) * (H : ℝ) ^ e at hH
      change (HF L (zeroLocus L pL) H : ℝ) * e.factorial ≤
        (δ + ε) * (H : ℝ) ^ e
      rw [← hHF H]
      exact hH
    · exact hdim.trans he
    · intro ε hε
      filter_upwards [hbound ε hε] with H hH
      change (HF L (zeroLocus L pL) H : ℝ) * e.factorial ≤
        (δ + ε) * (H : ℝ) ^ e at hH
      change (HF K (zeroLocus K p) H : ℝ) * e.factorial ≤
        (δ + ε) * (H : ℝ) ^ e
      rw [hHF H]
      exact hH
  unfold degIrr
  apply le_antisymm
  · refine le_iInf fun δ => le_iInf fun hQ => ?_
    have hP := (hpred δ).mpr hQ
    exact iInf_le_of_le δ (iInf_le_of_le hP le_rfl)
  · refine le_iInf fun δ => le_iInf fun hP => ?_
    have hQ := (hpred δ).mp hP
    exact iInf_le_of_le δ (iInf_le_of_le hQ le_rfl)


private lemma comap_map_prime_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] :
    (p.map (MvPolynomial.map (algebraMap K L))).comap
        (MvPolynomial.map (algebraMap K L)) = p := by
  classical
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  apply le_antisymm
  · intro x hx
    let ψ : MvPolynomial (Fin m) K ⧸ p →+*
        MvPolynomial (Fin m) L ⧸ p.map φ :=
      Ideal.quotientMap (p.map φ) φ Ideal.le_comap_map
    have hψx : ψ (Ideal.Quotient.mk p x) = 0 := by
      rw [show ψ (Ideal.Quotient.mk p x) =
          Ideal.Quotient.mk (p.map φ) (φ x) from Ideal.quotientMap_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hzero : ψ (Ideal.Quotient.mk p x) = ψ 0 := by
      rw [hψx, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (quotientMap_prime_injective (L := L) p hzero)
  · exact Ideal.le_comap_map

set_option maxHeartbeats 1000000 in
private lemma minimalPrimes_map_eq_image {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) K)) :
    (J.map (MvPolynomial.map (algebraMap K L))).minimalPrimes =
      (fun p : Ideal (MvPolynomial (Fin m) K) =>
        p.map (MvPolynomial.map (algebraMap K L))) '' J.minimalPrimes := by
  classical
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  ext P
  constructor
  · intro hP
    have hPprime : P.IsPrime := hP.isPrime
    let p0 : Ideal (MvPolynomial (Fin m) K) := P.comap φ
    have hp0prime : p0.IsPrime := Ideal.IsPrime.comap (f := φ) (K := P)
    have hJp0 : J ≤ p0 := by
      intro x hx
      exact hP.le (Ideal.mem_map_of_mem φ hx)
    obtain ⟨p, hp, hpp0⟩ := Ideal.exists_minimalPrimes_le hJp0
    have hp_prime : p.IsPrime := hp.isPrime
    have hpL_prime : (p.map φ).IsPrime := map_prime_of_isAlgClosed (L := L) p
    have hJpL : J.map φ ≤ p.map φ := Ideal.map_mono hp.le
    have hleP : p.map φ ≤ P := Ideal.map_le_iff_le_comap.mpr hpp0
    have hPle : P ≤ p.map φ := hP.2 ⟨hpL_prime, hJpL⟩ hleP
    exact ⟨p, hp, le_antisymm hleP hPle⟩
  · rintro ⟨p, hp, rfl⟩
    have hp_prime : p.IsPrime := hp.isPrime
    have hpL_prime : (p.map φ).IsPrime := map_prime_of_isAlgClosed (L := L) p
    refine ⟨⟨hpL_prime, Ideal.map_mono hp.le⟩, ?_⟩
    intro Q hQ hQle
    have hQprime : Q.IsPrime := hQ.1
    let q0 : Ideal (MvPolynomial (Fin m) K) := Q.comap φ
    have hq0prime : q0.IsPrime := Ideal.IsPrime.comap (f := φ) (K := Q)
    have hJq0 : J ≤ q0 := by
      intro x hx
      exact hQ.2 (Ideal.mem_map_of_mem φ hx)
    have hq0le_p : q0 ≤ p := by
      rw [← comap_map_prime_eq (L := L) p]
      exact Ideal.comap_mono hQle
    have hpq0 : p ≤ q0 := hp.2 ⟨hq0prime, hJq0⟩ hq0le_p
    have hpQ : p.map φ ≤ Q :=
      Ideal.map_le_iff_le_comap.mpr hpq0
    exact hpQ


private lemma zeroLocus_vanishingIdeal_eq_of_isClosed {K : Type*} [Field K]
    {m : ℕ} {Z : Set (Fin m → K)} (hZ : IsClosedOver K K Z) :
    zeroLocus K (vanishingIdeal K Z) = Z := by
  obtain ⟨I, rfl⟩ := hZ
  apply Set.Subset.antisymm
  · exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus I)
  · exact MvPolynomial.zeroLocus_vanishingIdeal_le (zeroLocus K I)

private lemma prime_zeroLocus_isIrredOver {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) [p.IsPrime] :
    IsIrredOver K K (zeroLocus K p) := by
  classical
  refine ⟨⟨p, rfl⟩, ?_, ?_⟩
  · obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p (‹p.IsPrime›).ne_top
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
    refine ⟨x, ?_⟩
    intro f hf
    rw [hx] at hpM
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hpM hf)) x (by simp)
  · show (vanishingIdeal K (zeroLocus K p)).IsPrime
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) p]
    infer_instance

set_option maxHeartbeats 1000000 in
private lemma components_eq_image_minimalPrimes {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K)) :
    components (zeroLocus K J) =
      (fun P : Ideal (MvPolynomial (Fin m) K) => zeroLocus K P) '' J.minimalPrimes := by
  classical
  ext D
  constructor
  · intro hD
    obtain ⟨DZ, hDirred, hmax⟩ := hD
    let p : Ideal (MvPolynomial (Fin m) K) := vanishingIdeal K D
    have hp_prime : p.IsPrime := hDirred.2.2
    have hJp : J ≤ p := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact (MvPolynomial.mem_zeroLocus_iff.mp (DZ hx)) f hf
    obtain ⟨P, hP, hPp⟩ := Ideal.exists_minimalPrimes_le (I := J) hJp
    let CP : Set (Fin m → K) := zeroLocus K P
    have hPprime : P.IsPrime := hP.isPrime
    have hCPZ : CP ⊆ zeroLocus K J := MvPolynomial.zeroLocus_anti_mono hP.le
    have hCPirred : IsIrredOver K K CP := prime_zeroLocus_isIrredOver P
    have hDCP : D ⊆ CP := by
      have hDeq : D = zeroLocus K p :=
        (zeroLocus_vanishingIdeal_eq_of_isClosed hDirred.1).symm
      rw [hDeq]
      exact MvPolynomial.zeroLocus_anti_mono hPp
    have hCPeq : CP = D := hmax CP hDCP hCPZ hCPirred
    exact ⟨P, hP, hCPeq⟩
  · rintro ⟨P, hP, rfl⟩
    have hPprime : P.IsPrime := hP.isPrime
    let CP : Set (Fin m → K) := zeroLocus K P
    have hCPZ : CP ⊆ zeroLocus K J := MvPolynomial.zeroLocus_anti_mono hP.le
    have hCPirred : IsIrredOver K K CP := prime_zeroLocus_isIrredOver P
    refine ⟨hCPZ, hCPirred, ?_⟩
    intro C' hCPC' hC'Z hC'irred
    let r : Ideal (MvPolynomial (Fin m) K) := vanishingIdeal K C'
    have hrprime : r.IsPrime := hC'irred.2.2
    have hC'eq : C' = zeroLocus K r :=
      (zeroLocus_vanishingIdeal_eq_of_isClosed hC'irred.1).symm
    have hJr : J ≤ r := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact (MvPolynomial.mem_zeroLocus_iff.mp (hC'Z hx)) f hf
    have hrP : r ≤ P := by
      have hsub2 : CP ⊆ zeroLocus K r := by
        rw [← hC'eq]
        exact hCPC'
      have hv := MvPolynomial.vanishingIdeal_anti_mono (k := K) (K := K) hsub2
      have hvanr : vanishingIdeal K (zeroLocus K r) = r :=
        MvPolynomial.IsPrime.vanishingIdeal_zeroLocus r
      have hvanCP : vanishingIdeal K CP = P :=
        MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
      rw [hvanr, hvanCP] at hv
      exact hv
    have hPr : P ≤ r := hP.2 ⟨hrprime, hJr⟩ hrP
    rw [hC'eq]
    exact Set.Subset.antisymm (MvPolynomial.zeroLocus_anti_mono hPr) (by
      rw [← hC'eq]
      exact hCPC')

set_option maxHeartbeats 1000000 in
private lemma deg_eq_finsum_minimalPrimes {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} (J : Ideal (MvPolynomial (Fin m) K)) :
    deg (zeroLocus K J) =
      ∑ᶠ (p : Ideal (MvPolynomial (Fin m) K)) (_ : p ∈ J.minimalPrimes),
        degIrr (zeroLocus K p) := by
  classical
  unfold deg
  rw [components_eq_image_minimalPrimes]
  have hinj : Set.InjOn (fun p : Ideal (MvPolynomial (Fin m) K) => zeroLocus K p)
      J.minimalPrimes := by
    intro p hp q hq heq
    have hp' : p.IsPrime := hp.isPrime
    have hq' : q.IsPrime := hq.isPrime
    have heq' : zeroLocus K p = zeroLocus K q := heq
    have h1 : vanishingIdeal K (zeroLocus K p) = p :=
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus p
    have h2 : vanishingIdeal K (zeroLocus K q) = q :=
      MvPolynomial.IsPrime.vanishingIdeal_zeroLocus q
    calc
      p = vanishingIdeal K (zeroLocus K p) := h1.symm
      _ = vanishingIdeal K (zeroLocus K q) := by rw [heq']
      _ = q := h2
  exact finsum_mem_image (f := degIrr) hinj

set_option maxHeartbeats 1000000 in
private lemma deg_zeroLocus_map_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] [IsAlgClosed L] {m : ℕ}
    (J : Ideal (MvPolynomial (Fin m) K)) :
    deg (zeroLocus K J) =
      deg (zeroLocus L (J.map (MvPolynomial.map (algebraMap K L)))) := by
  classical
  let φ : MvPolynomial (Fin m) K →+* MvPolynomial (Fin m) L :=
    MvPolynomial.map (algebraMap K L)
  rw [deg_eq_finsum_minimalPrimes (K := K) J,
    deg_eq_finsum_minimalPrimes (K := L) (J.map φ)]
  rw [minimalPrimes_map_eq_image (K := K) (L := L) J]
  have hinj : Set.InjOn (fun p : Ideal (MvPolynomial (Fin m) K) => p.map φ)
      J.minimalPrimes := by
    intro p hp q hq heq
    have hp' : p.IsPrime := hp.isPrime
    have hq' : q.IsPrime := hq.isPrime
    have heq' : p.map φ = q.map φ := heq
    have h1 : (p.map φ).comap φ = p := comap_map_prime_eq (L := L) p
    have h2 : (q.map φ).comap φ = q := comap_map_prime_eq (L := L) q
    calc
      p = (p.map φ).comap φ := h1.symm
      _ = (q.map φ).comap φ := by rw [heq']
      _ = q := h2
  rw [finsum_mem_image (f := fun q => degIrr (zeroLocus L q)) hinj]
  exact finsum_mem_congr rfl fun p hp => by
    haveI : p.IsPrime := hp.isPrime
    exact degIrr_zeroLocus_map_eq (K := K) (L := L) p


private lemma multiset_sum_toFinset_le {α : Type*} [DecidableEq α] (s : Multiset α) (g : α → ℕ∞) :
    ∑ a ∈ s.toFinset, g a ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      by_cases ha : a ∈ s
      · have hT : (a ::ₘ s).toFinset = s.toFinset := by
          ext x
          simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          constructor
          · rintro (rfl | hx)
            · exact ha
            · exact hx
          · exact Or.inr
        rw [hT]
        exact ih.trans (le_add_of_nonneg_left (by simp))
      · have hnot : a ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using ha
        have hT : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext x
          simp [Multiset.mem_toFinset, Multiset.mem_cons]
        rw [hT, Finset.sum_insert hnot]
        exact add_le_add_right ih (g a)

private lemma finset_sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (g : α → β) (h : β → ℕ∞) :
    ∑ b ∈ s.image g, h b ≤ ∑ a ∈ s, h (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      by_cases hmem : g a ∈ s.image g
      · have himg : (insert a s).image g = s.image g := by
          ext b
          rw [Finset.mem_image, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_image.mp hmem
            · exact ⟨x, hx', rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, Finset.mem_insert_of_mem hx, rfl⟩
        rw [himg]
        exact ih.trans (le_add_of_nonneg_left (by simp))
      · have himg : (insert a s).image g = insert (g a) (s.image g) := by
          ext b
          simp only [Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨x, rfl | hx, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨x, hx, rfl⟩
          · rintro (rfl | ⟨x, hx, rfl⟩)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨x, Or.inr hx, rfl⟩
        have hnot : g a ∉ s.image g := hmem
        rw [himg, Finset.sum_insert hnot]
        exact add_le_add_right ih (h (g a))

private lemma v1a_sum_cast_eq {α : Type*} (s : Multiset α) (g : α → ℕ) :
    (s.map (fun a => (g a : ℕ∞))).sum = ((s.map g).sum : ℕ∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
      rw [ih]

private lemma v1a_multiset_prod_ne_zero {σ : Type*} (s : Multiset (MvPolynomial σ Ω))
    (hs : ∀ p ∈ s, p ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.prod_cons]
      exact mul_ne_zero (hs a (Multiset.mem_cons_self a s))
        (ih (fun p hp => hs p (Multiset.mem_cons_of_mem hp)))

private lemma v1a_totalDegree_multiset_prod_eq {σ : Type*} (s : Multiset (MvPolynomial σ Ω))
    (hs : ∀ p ∈ s, p ≠ 0) :
    s.prod.totalDegree = (s.map (fun p => p.totalDegree)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      rw [MvPolynomial.totalDegree_mul_of_isDomain (hs a (Multiset.mem_cons_self a s))
        (v1a_multiset_prod_ne_zero s (fun p hp => hs p (Multiset.mem_cons_of_mem hp)))]
      rw [ih (fun p hp => hs p (Multiset.mem_cons_of_mem hp))]

/-- V1a. A hypersurface of degree `D ≥ 1` has degree at most `D`. -/
theorem deg_hypersurface_le (f : MvPolynomial (Fin m) Ω) (hf : f ≠ 0) :
    deg (zeroLocus Ω (Ideal.span {f})) ≤ f.totalDegree := by
  classical
  let ms := UniqueFactorizationMonoid.factors f
  let T : Finset (MvPolynomial (Fin m) Ω) := ms.toFinset
  let φ : MvPolynomial (Fin m) Ω → Set (Fin m → Ω) :=
    fun p => zeroLocus Ω (Ideal.span {p})
  let S : Set (Set (Fin m → Ω)) :=
    {C | ∃ r, Irreducible r ∧ r ∣ f ∧ C = zeroLocus Ω (Ideal.span {r})}
  have hcomp := components_zeroLocus_span_singleton (Ω := Ω) f hf
  have hSfin : S.Finite := by
    rw [show S = components (zeroLocus Ω (Ideal.span {f})) from hcomp.symm]
    exact (components_finite ⟨Ideal.span {f}, rfl⟩).1
  have hSf : (S ∩ Function.support (fun C : Set (Fin m → Ω) => degIrr C)).Finite :=
    hSfin.subset Set.inter_subset_left
  have hcomp_eq : S = φ '' (T : Set (MvPolynomial (Fin m) Ω)) := by
    ext C
    constructor
    · rintro ⟨r, hr, hrf, rfl⟩
      obtain ⟨p, hp, hassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd hf hr hrf
      refine ⟨p, by simpa [T, ms] using hp, ?_⟩
      simp only [φ]
      rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc]
    · rintro ⟨p, hpT, rfl⟩
      have hp : p ∈ ms := by simpa [T] using hpT
      refine ⟨p, UniqueFactorizationMonoid.irreducible_of_factor p hp, ?_, rfl⟩
      exact dvd_trans (Multiset.dvd_prod hp) (UniqueFactorizationMonoid.factors_prod hf).dvd
  have hmem_eq : hSf.toFinset = T.image φ := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support,
      Finset.mem_image]
    constructor
    · intro hC
      have hCS : C ∈ S := hC.1
      rw [hcomp_eq] at hCS
      obtain ⟨p, hpT, rfl⟩ := hCS
      exact ⟨p, hpT, rfl⟩
    · intro hC
      obtain ⟨p, hpT, rfl⟩ := hC
      have hCS : φ p ∈ S := by
        rw [hcomp_eq]
        exact ⟨p, hpT, rfl⟩
      refine ⟨hCS, ?_⟩
      have hp : p ∈ ms := by simpa [T] using hpT
      have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hp
      have hpdeg_ne : p.totalDegree ≠ 0 := by
        intro h0
        have hpC : p = MvPolynomial.C (p.coeff 0) :=
          (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h0
        have ha : p.coeff 0 ≠ 0 := by
          intro ha
          apply hirr.ne_zero
          rw [hpC, ha, map_zero]
        apply hirr.not_isUnit
        rw [hpC]
        exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (p.coeff 0)⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ ha, map_one]⟩
      have hdeg := (degIrr_zeroLocus_irreducible p hirr).2
      intro hzero
      rw [hdeg] at hzero
      exact hpdeg_ne (by exact_mod_cast hzero)
  unfold deg
  calc
    (∑ᶠ C ∈ components (zeroLocus Ω (Ideal.span {f})), degIrr C)
        = ∑ᶠ C ∈ S, degIrr C := by rw [hcomp]
    _ = ∑ C ∈ T.image φ, degIrr C := by
      rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => degIrr C) (hf := hSf),
        hmem_eq]
    _ ≤ ∑ p ∈ T, degIrr (φ p) := finset_sum_image_le T φ (fun C => degIrr C)
    _ = ∑ p ∈ T, (p.totalDegree : ℕ∞) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hp' : p ∈ ms := by simpa [T] using hp
      exact (degIrr_zeroLocus_irreducible p
        (UniqueFactorizationMonoid.irreducible_of_factor p hp')).2
    _ ≤ (ms.map (fun p => (p.totalDegree : ℕ∞))).sum :=
      multiset_sum_toFinset_le ms (fun p => (p.totalDegree : ℕ∞))
    _ = (ms.prod.totalDegree : ℕ∞) := by
      have hnat := v1a_totalDegree_multiset_prod_eq ms fun p hp =>
        (UniqueFactorizationMonoid.irreducible_of_factor p hp).ne_zero
      rw [v1a_sum_cast_eq, hnat]
    _ = (f.totalDegree : ℕ∞) := by
      have hassoc := UniqueFactorizationMonoid.factors_prod (a := f) hf
      have hdvd : ms.prod ∣ f := hassoc.dvd
      have hdvd' : f ∣ ms.prod := hassoc.symm.dvd
      have hne : ms.prod ≠ 0 := by
        intro h0
        rw [h0] at hdvd
        exact hf (zero_dvd_iff.mp hdvd)
      have heq : ms.prod.totalDegree = f.totalDegree := le_antisymm
        (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hf)
        (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd' hne)
      rw [heq]

/-- V1b helper (copy of the `Degree.lean` lemma `totalDegree_aeval_le`): substituting
polynomials of total degree at most `1` does not raise the total degree. -/
private lemma v1b_totalDegree_aeval_le {σ τ : Type*} {R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap R (MvPolynomial τ R) (P.coeff m)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  have hprod : (m.prod fun i e => f i ^ e).totalDegree ≤ m.sum (fun _ e => e) := by
    calc (m.prod fun i e => f i ^ e).totalDegree
        ≤ ∑ i ∈ m.support, (f i ^ m i).totalDegree := by
          rw [Finsupp.prod]
          exact MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i * (f i).totalDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          simpa [mul_comm] using MvPolynomial.totalDegree_pow (f i) (m i)
      _ ≤ ∑ i ∈ m.support, m i * 1 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Nat.mul_le_mul_left _ (hf i)
      _ = m.sum (fun _ e => e) := by simp [Finsupp.sum, mul_one]
  calc (algebraMap R (MvPolynomial τ R) (P.coeff m) * (m.prod fun i e => f i ^ e)).totalDegree
      ≤ (algebraMap R (MvPolynomial τ R) (P.coeff m)).totalDegree +
          (m.prod fun i e => f i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + m.sum (fun _ e => e) := by
        rw [hC]
        simpa using hprod
    _ ≤ P.totalDegree := by
        simpa using MvPolynomial.le_totalDegree (p := P) hm

/-- V1b helper (copy of the `Degree.lean` lemma `finrank_restrictTotalDegree_eq`): the space of
polynomials of total degree at most `H` in `n` variables has dimension `binom(H + n, n)`. -/
private lemma v1b_finrank_restrictTotalDegree (n H : ℕ) :
    Module.finrank Ω (restrictTotalDegree (Fin n) Ω H) = (H + n).choose n := by
  classical
  let S : Set (Fin n →₀ ℕ) := {s | (s.sum fun _ e => e) ≤ H}
  have hdim : Module.finrank Ω (restrictTotalDegree (Fin n) Ω H) = Nat.card S := by
    change Module.finrank Ω (MvPolynomial.restrictSupport Ω S) = Nat.card S
    exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport Ω S)
  rw [hdim]
  have hset : S = ↑((Finset.range (H + 1)).biUnion
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·)) := by
    ext s
    simp [S, Finset.mem_finsuppAntidiag, Finsupp.sum_fintype]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl => hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

/-- V1b helper: an affine form `a + ∑ c_j y_j` has total degree at most one. -/
private lemma v1b_totalDegree_affine_le_one {n : ℕ} (a : Ω) (c : Fin n → Ω) :
    (MvPolynomial.C a + ∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X j :
      MvPolynomial (Fin n) Ω).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- V1b helper: a section of degree at most `1` in each variable. -/
private lemma v1b_totalDegree_sigma_le_one {n : ℕ} (a b : Fin n → Ω) :
    (∑ l : Fin n, MvPolynomial.C (a l) * (MvPolynomial.X l - MvPolynomial.C (b l)) :
      MvPolynomial (Fin n) Ω).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro l _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.X l - MvPolynomial.C (b l) : MvPolynomial (Fin n) Ω).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_X])
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact h1

/-- V1b helper (exact Hilbert function of a pullback). Let `ψ` be a degree nonincreasing algebra
map with kernel `I`, and `s` a degree nonincreasing section (`ψ ∘ s = id`). Then the Hilbert
function of `I` is `binom(H + n, n)`. -/
private lemma v1b_HF_eq {m n : ℕ} (I : Ideal (MvPolynomial (Fin m) Ω))
    (ψ : MvPolynomial (Fin m) Ω →ₐ[Ω] MvPolynomial (Fin n) Ω)
    (s : MvPolynomial (Fin n) Ω →ₐ[Ω] MvPolynomial (Fin m) Ω)
    (hI : ∀ f, f ∈ I ↔ ψ f = 0)
    (hdeg : ∀ f, (ψ f).totalDegree ≤ f.totalDegree)
    (hs : ∀ Q, ψ (s Q) = Q) (hsdeg : ∀ Q, (s Q).totalDegree ≤ Q.totalDegree) (H : ℕ) :
    Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
      (Ideal.Quotient.mkₐ Ω I).toLinearMap) = (H + n).choose n := by
  classical
  let ℓ : MvPolynomial (Fin m) Ω ⧸ I →ₐ[Ω] MvPolynomial (Fin n) Ω :=
    Ideal.Quotient.liftₐ I ψ (fun f hf => (hI f).mp hf)
  have hinj : Function.Injective ℓ.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hfI : f ∈ I := (hI f).mpr hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfI
  have h1 : Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
      (Ideal.Quotient.mkₐ Ω I).toLinearMap) =
      Module.finrank Ω (((restrictTotalDegree (Fin m) Ω H).map
        (Ideal.Quotient.mkₐ Ω I).toLinearMap).map ℓ.toLinearMap) :=
    (Submodule.equivMapOfInjective ℓ.toLinearMap hinj _).finrank_eq
  have h2 : ((restrictTotalDegree (Fin m) Ω H).map
      (Ideal.Quotient.mkₐ Ω I).toLinearMap).map ℓ.toLinearMap ≤
      restrictTotalDegree (Fin n) Ω H := by
    rintro w ⟨z, hz, rfl⟩
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    rw [MvPolynomial.mem_restrictTotalDegree] at hf ⊢
    exact (hdeg f).trans hf
  have h3 : restrictTotalDegree (Fin n) Ω H ≤
      ((restrictTotalDegree (Fin m) Ω H).map
        (Ideal.Quotient.mkₐ Ω I).toLinearMap).map ℓ.toLinearMap := by
    intro Q hQ
    rw [MvPolynomial.mem_restrictTotalDegree] at hQ
    have hsQ : s Q ∈ restrictTotalDegree (Fin m) Ω H :=
      (MvPolynomial.mem_restrictTotalDegree (Fin m) H (s Q)).mpr ((hsdeg Q).trans hQ)
    refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mkₐ Ω I (s Q),
      Submodule.mem_map.mpr ⟨s Q, hsQ, rfl⟩, ?_⟩
    show ψ (s Q) = Q
    exact hs Q
  have heq : ((restrictTotalDegree (Fin m) Ω H).map
      (Ideal.Quotient.mkₐ Ω I).toLinearMap).map ℓ.toLinearMap =
      restrictTotalDegree (Fin n) Ω H := le_antisymm h2 h3
  rw [h1, heq, v1b_finrank_restrictTotalDegree n H]

/-- V1b helper: an affine subspace `E` through `p` is the image of an injective linear map
`y ↦ p + L y`. -/
private lemma v1b_affine_param (E : AffineSubspace Ω (Fin m → Ω)) {p : Fin m → Ω} (hp : p ∈ E) :
    ∃ (k : ℕ) (L : (Fin k → Ω) →ₗ[Ω] (Fin m → Ω)), Function.Injective L ∧
      (E : Set (Fin m → Ω)) = Set.range (fun y : Fin k → Ω => p + L y) := by
  classical
  let W : Submodule Ω (Fin m → Ω) := E.direction
  let b : Module.Basis (Fin (Module.finrank Ω W)) Ω W := Module.finBasis Ω W
  let L : (Fin (Module.finrank Ω W) → Ω) →ₗ[Ω] (Fin m → Ω) :=
    W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨Module.finrank Ω W, L, ?_, ?_⟩
  · intro y y' h
    apply b.equivFun.symm.injective
    apply Subtype.ext
    exact h
  · ext x
    constructor
    · intro hx
      have hxW : x - p ∈ W := by
        have h := (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mpr hx
        simpa [vsub_eq_sub] using h
      obtain ⟨y, hy⟩ := b.equivFun.symm.surjective ⟨x - p, hxW⟩
      refine ⟨y, ?_⟩
      have hyL : L y = x - p := congrArg Subtype.val hy
      show p + L y = x
      rw [hyL]
      abel
    · rintro ⟨y, rfl⟩
      have h : (p + L y) -ᵥ p ∈ E.direction := by
        rw [vsub_eq_sub, add_sub_cancel_left]
        exact (b.equivFun.symm y).2
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp (p + L y)).mp h

/-- V1b helper (copy of `components_of_irred`, which is proved later in this file): the only
component of an irreducible closed set is the set itself. -/
private lemma v1b_components_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    components V = {V} := by
  ext C
  constructor
  · intro hC
    rw [Set.mem_singleton_iff]
    exact (hC.2.2 V hC.1 subset_rfl hV).symm
  · intro hC
    rw [Set.mem_singleton_iff] at hC
    subst C
    refine ⟨subset_rfl, hV, ?_⟩
    intro C' hVC' hC'V hC'irred
    exact Set.Subset.antisymm hC'V hVC'

/-- V1b helper (copy of `deg_of_irred`): the degree of an irreducible set is its `degIrr`. -/
private lemma v1b_deg_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    deg V = degIrr V := by
  unfold deg
  rw [v1b_components_of_irred hV]
  exact finsum_mem_singleton

/-- V1b helper: the image of an injective affine map `y ↦ p + L y` (`L` linear, injective) has
degree one. The coordinate ring is `Ω[y_1..y_k]` via the pullback `φ` along `y ↦ p + L y`, whose
kernel is the vanishing ideal; `HF(H) ≤ binom(H+k,k)` and `k! binom(H+k,k) ≤ (1+ε) H^k` eventually. -/
private lemma v1b_deg_range {k : ℕ} (p : Fin m → Ω) (L : (Fin k → Ω) →ₗ[Ω] (Fin m → Ω))
    (hL : Function.Injective L) :
    deg (Set.range (fun y : Fin k → Ω => p + L y)) = 1 := by
  classical
  set Z : Set (Fin m → Ω) := Set.range (fun y : Fin k → Ω => p + L y) with hZ
  -- a left inverse `g` of `L`
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hL)
  have hgL : ∀ y, g (L y) = y := fun y => by
    have h := LinearMap.congr_fun hg y
    simpa using h
  -- coordinates of `L` and `g`
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin k → Ω,
      ∀ i j, c i j = L (fun t => if j = t then 1 else 0) i :=
    ⟨fun i j => L (fun t => if j = t then 1 else 0) i, fun _ _ => rfl⟩
  have hLcoord : ∀ y i, L y i = ∑ j, c i j * y j := by
    intro y i
    rw [LinearMap.pi_apply_eq_sum_univ L y]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
    ring
  obtain ⟨G, hG⟩ : ∃ G : Fin m → Fin k → Ω,
      ∀ i j, G i j = g (fun t => if i = t then 1 else 0) j :=
    ⟨fun i j => g (fun t => if i = t then 1 else 0) j, fun _ _ => rfl⟩
  have hgcoord : ∀ z j, g z j = ∑ i, z i * G i j := by
    intro z j
    have h := LinearMap.pi_apply_eq_sum_univ ((LinearMap.proj j).comp g) z
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG]
    simp [smul_eq_mul]
  -- the pullback `φ : Ω[x] → Ω[y]` along `y ↦ p + L y`
  let P : Fin m → MvPolynomial (Fin k) Ω := fun i =>
    MvPolynomial.C (p i) + ∑ j, MvPolynomial.C (c i j) * MvPolynomial.X j
  have hP : ∀ i, P i = MvPolynomial.C (p i) + ∑ j, MvPolynomial.C (c i j) * MvPolynomial.X j :=
    fun i => rfl
  have hPev : ∀ (y : Fin k → Ω) i, MvPolynomial.aeval y (P i) = (p + L y) i := by
    intro y i
    simp [hP, hLcoord]
  obtain ⟨φ, hφX, hφC, hφdeg, hφev⟩ : ∃ φ : MvPolynomial (Fin m) Ω →ₐ[Ω] MvPolynomial (Fin k) Ω,
      (∀ i, φ (MvPolynomial.X i) = P i) ∧ (∀ a, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
      (∀ f, (φ f).totalDegree ≤ f.totalDegree) ∧
      (∀ (f : MvPolynomial (Fin m) Ω) (y : Fin k → Ω),
        MvPolynomial.aeval y (φ f) = MvPolynomial.aeval (p + L y) f) := by
    refine ⟨MvPolynomial.aeval P, fun i => MvPolynomial.aeval_X _ _,
      fun a => by rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq], fun f => ?_, fun f y => ?_⟩
    · refine v1b_totalDegree_aeval_le P (fun i => ?_) f
      rw [hP]
      exact v1b_totalDegree_affine_le_one _ _
    · have h := MvPolynomial.comp_aeval_apply (R := Ω) P (MvPolynomial.aeval y) f
      have hfun : (fun i => MvPolynomial.aeval y (P i)) = p + L y := funext fun i => hPev y i
      rw [h, hfun]
  -- the sections `σ_j` of `φ`
  let σ : Fin k → MvPolynomial (Fin m) Ω := fun j =>
    ∑ l, MvPolynomial.C (G l j) * (MvPolynomial.X l - MvPolynomial.C (p l))
  have hσ : ∀ j, σ j = ∑ l, MvPolynomial.C (G l j) * (MvPolynomial.X l - MvPolynomial.C (p l)) :=
    fun j => rfl
  have hσev : ∀ (y : Fin k → Ω) j, MvPolynomial.aeval (p + L y) (σ j) = y j := by
    intro y j
    rw [hσ j, map_sum]
    have h1 : ∀ l, MvPolynomial.aeval (p + L y)
        (MvPolynomial.C (G l j) * (MvPolynomial.X l - MvPolynomial.C (p l))) =
        L y l * G l j := by
      intro l
      simp only [map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, add_sub_cancel_left]
      ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l), ← hgcoord (L y) j, hgL]
  have hσX : ∀ j, φ (σ j) = MvPolynomial.X j := by
    intro j
    apply MvPolynomial.funext
    intro y
    have h1 : MvPolynomial.eval y (φ (σ j)) = MvPolynomial.aeval y (φ (σ j)) := rfl
    have h2 : MvPolynomial.eval y (MvPolynomial.X j) = MvPolynomial.aeval y (MvPolynomial.X j) :=
      rfl
    rw [h1, h2, hφev, hσev, MvPolynomial.aeval_X]
  have hcomp : φ.comp (MvPolynomial.aeval σ) = AlgHom.id Ω (MvPolynomial (Fin k) Ω) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [hσX j]
  have hs : ∀ Q, φ (MvPolynomial.aeval σ Q) = Q := fun Q => by
    have h := DFunLike.congr_fun hcomp Q
    simpa using h
  have hsdeg : ∀ Q, (MvPolynomial.aeval σ Q).totalDegree ≤ Q.totalDegree := fun Q =>
    v1b_totalDegree_aeval_le σ (fun j => by
      rw [hσ j]
      exact v1b_totalDegree_sigma_le_one _ _) Q
  have hsurj : Function.Surjective φ := fun Q => ⟨MvPolynomial.aeval σ Q, hs Q⟩
  have heval : ∀ (y : Fin k → Ω) (q : MvPolynomial (Fin k) Ω),
      MvPolynomial.eval y q = MvPolynomial.aeval y q :=
    fun y q => rfl
  -- the vanishing ideal of `Z` is the kernel of `φ`
  have hker : ∀ f, f ∈ vanishingIdeal Ω Z ↔ φ f = 0 := by
    intro f
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hf
      apply MvPolynomial.funext
      intro y
      rw [heval, hφev, hf (p + L y) ⟨y, rfl⟩, map_zero]
    · intro hf x hx
      obtain ⟨y, rfl⟩ := hx
      rw [← hφev f y, hf, map_zero]
  have hIdeal : vanishingIdeal Ω Z = RingHom.ker φ.toRingHom := by
    ext f
    rw [RingHom.mem_ker]
    exact hker f
  have hprime : (vanishingIdeal Ω Z).IsPrime := by
    rw [hIdeal]
    exact RingHom.ker_isPrime _
  -- `Z` is closed
  have hclosed : IsClosedOver Ω Ω Z := by
    refine ⟨RingHom.ker φ.toRingHom, ?_⟩
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx f hf
      obtain ⟨y, rfl⟩ := hx
      have hf' : φ f = 0 := hf
      rw [← hφev f y, hf', map_zero]
    · intro hx
      obtain ⟨Q, hQ⟩ : ∃ Q : Fin m → MvPolynomial (Fin m) Ω,
          ∀ i, Q i = MvPolynomial.X i - MvPolynomial.C (p i) -
            ∑ j, MvPolynomial.C (c i j) * σ j := ⟨_, fun _ => rfl⟩
      have hQker : ∀ i, Q i ∈ RingHom.ker φ.toRingHom := by
        intro i
        show φ (Q i) = 0
        simp only [hQ i, map_sub, map_sum, map_mul, hφX, hφC, hσX, hP]
        ring
      refine ⟨fun j => MvPolynomial.aeval x (σ j), ?_⟩
      funext i
      have h := hx _ (hQker i)
      rw [hQ i] at h
      simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply] at h
      simp only [Pi.add_apply, hLcoord]
      linear_combination -h
  have hirr : IsIrredOver Ω Ω Z := ⟨hclosed, ⟨p + L 0, 0, rfl⟩, hprime⟩
  -- dimension `k`
  have hdim : dim Z = (k : WithBot ℕ∞) := by
    unfold dim
    rw [hIdeal]
    have e : (MvPolynomial (Fin m) Ω ⧸ RingHom.ker φ.toRingHom) ≃+* MvPolynomial (Fin k) Ω :=
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  -- the exact Hilbert function
  have hHF : ∀ H : ℕ, Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
      (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap) = (H + k).choose k := fun H =>
    v1b_HF_eq (vanishingIdeal Ω Z) φ (MvPolynomial.aeval σ) hker hφdeg hs hsdeg H
  -- the Hilbert function bound and the degree
  have hcond : ∀ ε : ℝ, 0 < ε → ∀ᶠ H in Filter.atTop,
      (Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
        (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap) : ℝ) * (k.factorial : ℝ) ≤
        (((1 : ℕ) : ℝ) + ε) * (H : ℝ) ^ k := by
    intro ε hε
    have h0 : Filter.Tendsto (fun H : ℕ => (k : ℝ) / (H : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)
    have ht : Filter.Tendsto (fun H : ℕ => (1 + (k : ℝ) / (H : ℝ)) ^ k) Filter.atTop
        (nhds 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow k
      simpa using h1
    filter_upwards [ht.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)),
      Filter.eventually_ge_atTop 1] with H hH hH1
    have hHne : (H : ℝ) ≠ 0 := by
      have : H ≠ 0 := by omega
      exact_mod_cast this
    have hHpos : (0 : ℝ) < H := lt_of_le_of_ne (Nat.cast_nonneg H) (Ne.symm hHne)
    have hfin := (hHF H).le
    set N := Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
        (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap) with hN
    have hnat : N * k.factorial ≤ (H + k) ^ k := by
      calc N * k.factorial ≤ (H + k).choose k * k.factorial := Nat.mul_le_mul_right _ hfin
        _ = (H + k).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ (H + k) ^ k := Nat.descFactorial_le_pow _ _
    have hR : (N : ℝ) * (k.factorial : ℝ) ≤ ((H : ℝ) + k) ^ k := by
      exact_mod_cast hnat
    have hsplit : ((H : ℝ) + k) ^ k = (1 + (k : ℝ) / H) ^ k * (H : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hH' : (1 + (k : ℝ) / H) ^ k ≤ 1 + ε := (Set.mem_Iio.mp hH).le
    have hbound : ((H : ℝ) + k) ^ k ≤ (1 + ε) * (H : ℝ) ^ k := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hH' (pow_nonneg hHpos.le k)
    rw [Nat.cast_one]
    exact (hR.trans hbound)
  -- lower bound: a `δ` admissible for `degIrr` satisfies `δ ≥ 1`
  have hlow : (1 : ℕ∞) ≤ degIrr Z := by
    unfold degIrr
    refine le_iInf fun δ => le_iInf fun hδ => ?_
    obtain ⟨e, he, hce⟩ := hδ
    have hek : e = k := by
      have h := he.symm.trans hdim
      exact_mod_cast h
    rw [hek] at hce
    have hδ1 : 1 ≤ δ := by
      by_contra hlt
      have hδ0 : δ = 0 := by omega
      subst hδ0
      obtain ⟨H, hH, hH1⟩ :=
        ((hce (1 / 2) (by norm_num)).and (Filter.eventually_ge_atTop 1)).exists
      rw [hHF H] at hH
      have hlowN : H ^ k ≤ (H + k).choose k * k.factorial := by
        calc H ^ k ≤ (H + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ H) k
          _ = (H + k + 1 - k) ^ k := by rw [show H + k + 1 - k = H + 1 by omega]
          _ ≤ (H + k).descFactorial k := Nat.pow_sub_le_descFactorial (H + k) k
          _ = k.factorial * (H + k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
          _ = (H + k).choose k * k.factorial := mul_comm _ _
      have hlowR : (H : ℝ) ^ k ≤ ((H + k).choose k : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast hlowN
      have hHR : (0 : ℝ) < (H : ℝ) ^ k := pow_pos (by exact_mod_cast hH1) _
      push_cast at hH
      linarith
    exact_mod_cast hδ1
  have hdegIrr : degIrr Z = 1 := by
    apply le_antisymm
    · unfold degIrr
      exact iInf_le_of_le 1 (iInf_le_of_le ⟨k, hdim, hcond⟩ le_rfl)
    · exact hlow
  rw [v1b_deg_of_irred hirr, hdegIrr]

/-- V1b. A nonempty affine subspace has degree one. -/
theorem deg_affineSubspace (E : AffineSubspace Ω (Fin m → Ω)) (hE : (E : Set (Fin m → Ω)).Nonempty) :
    deg (E : Set (Fin m → Ω)) = 1 := by
  obtain ⟨p, hp⟩ := hE
  obtain ⟨k, L, hL, hEq⟩ := v1b_affine_param E hp
  rw [hEq]
  exact v1b_deg_range p L hL

/-- V1c. The degree of an `F`-closed set does not depend on the algebraically closed field. -/
theorem deg_zeroLocus_eq (Ω' : Type*) [Field Ω'] [IsAlgClosed Ω'] [Algebra F Ω'] [Algebra Ω Ω']
    [IsScalarTower F Ω Ω'] (I : Ideal (MvPolynomial (Fin m) F)) :
    deg (zeroLocus Ω I) = deg (zeroLocus Ω' I) := by
  classical
  let φFΩ : MvPolynomial (Fin m) F →+* MvPolynomial (Fin m) Ω :=
    MvPolynomial.map (algebraMap F Ω)
  let φΩΩ' : MvPolynomial (Fin m) Ω →+* MvPolynomial (Fin m) Ω' :=
    MvPolynomial.map (algebraMap Ω Ω')
  let φFΩ' : MvPolynomial (Fin m) F →+* MvPolynomial (Fin m) Ω' :=
    MvPolynomial.map (algebraMap F Ω')
  let J : Ideal (MvPolynomial (Fin m) Ω) := I.map φFΩ
  have hleft : zeroLocus Ω I = zeroLocus Ω J :=
    zeroLocus_map_ideal_eq (K := F) (L := Ω) I
  have hright : zeroLocus Ω' I =
      zeroLocus Ω' (I.map φFΩ') :=
    zeroLocus_map_ideal_eq (K := F) (L := Ω') I
  have hcomp : φΩΩ'.comp φFΩ = φFΩ' := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, φΩΩ', φFΩ, φFΩ']
    rw [MvPolynomial.map_map]
    rw [IsScalarTower.algebraMap_eq F Ω Ω']
  have hmap : J.map φΩΩ' = I.map φFΩ' := by
    dsimp [J]
    rw [Ideal.map_map, hcomp]
  rw [hleft, deg_zeroLocus_map_eq (K := Ω) (L := Ω') J, hmap, ← hright]

private lemma poly_eval_bound (Q : Polynomial ℝ) (d : ℕ) (a : ℝ)
    (hdeg : Q.natDegree ≤ d) (hcoef : Q.coeff d = a) (ha : 0 ≤ a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in Filter.atTop,
      |Q.eval (H : ℝ)| ≤ (a + ε) * (H : ℝ) ^ d := by
  intro ε hε
  by_cases hd0 : d = 0
  · subst d
    filter_upwards with H
    have h0 : Q.natDegree = 0 := by omega
    have hQ : Q = Polynomial.C a := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hcoef]
    rw [hQ]
    simp only [Polynomial.eval_C, pow_zero, mul_one]
    rw [abs_of_nonneg ha]
    linarith
  · have hd1 : 1 ≤ d := by omega
    let C : ℝ := ∑ k ∈ Finset.range d, |Q.coeff k|
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ => abs_nonneg _
    have hExists : ∃ N : ℕ, C ≤ (ε / 2) * (N : ℝ) := by
      by_cases hC0 : C = 0
      · refine ⟨0, ?_⟩; simp [hC0]
      · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
        refine ⟨N, ?_⟩
        have hN' : C < (ε / 2) * (N : ℝ) := by
          have h1 : 2 * C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          nlinarith
        exact le_of_lt hN'
    obtain ⟨N, hN⟩ := hExists
    filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with H hH
    have hH1 : 1 ≤ H := (le_max_left 1 N).trans hH
    have hHN : N ≤ H := (le_max_right 1 N).trans hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hH1)
    have hHnneg : (0 : ℝ) ≤ (H : ℝ) := le_of_lt hHpos
    have hrange : Q.natDegree + 1 ≤ d + 1 := by omega
    have hsum : Q.eval (H : ℝ) =
        (∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k) + a * (H : ℝ) ^ d := by
      rw [Polynomial.eval_eq_sum_range]
      have hsub : Finset.range (Q.natDegree + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono hrange
      rw [Finset.sum_subset hsub (fun x hx hxnot => by
        have hx' : Q.natDegree < x := by
          simp only [Finset.mem_range, not_lt] at hxnot
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx']
        simp)]
      rw [Finset.sum_range_succ, hcoef]
    have hlow : |∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k| ≤ C * (H : ℝ) ^ (d - 1) := by
      calc
        |∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k|
            ≤ ∑ k ∈ Finset.range d, |Q.coeff k * (H : ℝ) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |Q.coeff k| * (H : ℝ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow, abs_of_nonneg hHnneg]
            have hklt : k < d := Finset.mem_range.mp hk
            have hpow : (H : ℝ) ^ k ≤ (H : ℝ) ^ (d - 1) :=
              pow_le_pow_right₀ (by exact_mod_cast hH1) (by omega)
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = C * (H : ℝ) ^ (d - 1) := by
            rw [← Finset.sum_mul]
    have hlow2 : C * (H : ℝ) ^ (d - 1) ≤ (ε / 2) * (H : ℝ) ^ d := by
      have hCH : C ≤ (ε / 2) * (H : ℝ) := hN.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hHN) (by positivity))
      calc C * (H : ℝ) ^ (d - 1) ≤ ((ε / 2) * (H : ℝ)) * (H : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hCH (pow_nonneg hHnneg _)
        _ = (ε / 2) * ((H : ℝ) ^ 1 * (H : ℝ) ^ (d - 1)) := by ring
        _ = (ε / 2) * (H : ℝ) ^ d := by
            congr 1
            rw [← pow_add]
            congr 1
            omega
    rw [hsum]
    have htri : |(∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k) + a * (H : ℝ) ^ d| ≤
        |∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k| + |a * (H : ℝ) ^ d| := abs_add_le _ _
    have hlead : |a * (H : ℝ) ^ d| = a * (H : ℝ) ^ d := by
      rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hHnneg d)]
    calc
      |(∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k) + a * (H : ℝ) ^ d|
          ≤ |∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k| + |a * (H : ℝ) ^ d| := htri
      _ = |∑ k ∈ Finset.range d, Q.coeff k * (H : ℝ) ^ k| + a * (H : ℝ) ^ d := by rw [hlead]
      _ ≤ C * (H : ℝ) ^ (d - 1) + a * (H : ℝ) ^ d := by gcongr
      _ ≤ (ε / 2) * (H : ℝ) ^ d + a * (H : ℝ) ^ d := by gcongr
      _ ≤ (a + ε) * (H : ℝ) ^ d := by
          rw [add_mul]
          have hεle : (ε / 2) * (H : ℝ) ^ d ≤ ε * (H : ℝ) ^ d := by
            exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hHnneg d)
          linarith


private lemma coeff_comp_X_sub_C_eq_zero_of_lt
    (P : Polynomial ℝ) (D : ℝ) (e : ℕ) (hdeg : P.natDegree ≤ e) :
    (P.comp (Polynomial.X - Polynomial.C D)).coeff e = P.coeff e := by
  let r : Polynomial ℝ := Polynomial.X - Polynomial.C D
  have hcomp_sum : P.comp r =
      ∑ i ∈ Finset.range (e + 1), Polynomial.C (P.coeff i) * r ^ i := by
    have hsumP : P = ∑ i ∈ Finset.range (e + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) ?_
      intro i hi hin
      have hgt : P.natDegree < i := by
        simp only [Finset.mem_range, not_lt] at hin
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp
    conv_lhs => rw [hsumP]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [hcomp_sum]
  have hcoeff_sum : (∑ i ∈ Finset.range (e + 1),
      Polynomial.C (P.coeff i) * r ^ i).coeff e =
      ∑ i ∈ Finset.range (e + 1), (Polynomial.C (P.coeff i) * r ^ i).coeff e := by
    simpa only [Polynomial.lcoeff_apply] using
      (map_sum (Polynomial.lcoeff ℝ e)
        (fun i => Polynomial.C (P.coeff i) * r ^ i) (Finset.range (e + 1)))
  rw [hcoeff_sum]
  have hterm : ∀ i ∈ Finset.range (e + 1),
      (Polynomial.C (P.coeff i) * r ^ i).coeff e = (if i = e then P.coeff e else 0) := by
    intro i hi
    rw [Polynomial.coeff_C_mul]
    have hle : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hie : i = e
    · subst i
      rw [if_pos rfl]
      have hmonic : (r ^ e).Monic := (Polynomial.monic_X_sub_C D).pow e
      have hdegpow : (r ^ e).natDegree = e := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hcoef1 : (r ^ e).coeff e = 1 := by
        simpa [hdegpow] using hmonic.coeff_natDegree
      rw [hcoef1, mul_one]
    · rw [if_neg hie]
      have hlt : i < e := lt_of_le_of_ne hle hie
      have hdegpow : (r ^ i).natDegree ≤ i := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hzero : (r ^ i).coeff e = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegpow hlt)
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_ite_eq']
  simp

private lemma coeff_comp_X_sub_C_pred
    (P : Polynomial ℝ) (D : ℝ) (e : ℕ) (he : 1 ≤ e) (hdeg : P.natDegree ≤ e) :
    (P.comp (Polynomial.X - Polynomial.C D)).coeff (e - 1) =
      P.coeff (e - 1) - (e : ℝ) * D * P.coeff e := by
  let r : Polynomial ℝ := Polynomial.X - Polynomial.C D
  have hcomp_sum : P.comp r =
      ∑ i ∈ Finset.range (e + 1), Polynomial.C (P.coeff i) * r ^ i := by
    have hsumP : P = ∑ i ∈ Finset.range (e + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) ?_
      intro i hi hin
      have hgt : P.natDegree < i := by
        simp only [Finset.mem_range, not_lt] at hin
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp
    conv_lhs => rw [hsumP]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [hcomp_sum]
  have hcoeff_sum : (∑ i ∈ Finset.range (e + 1),
      Polynomial.C (P.coeff i) * r ^ i).coeff (e - 1) =
      ∑ i ∈ Finset.range (e + 1), (Polynomial.C (P.coeff i) * r ^ i).coeff (e - 1) := by
    simpa only [Polynomial.lcoeff_apply] using
      (map_sum (Polynomial.lcoeff ℝ (e - 1))
        (fun i => Polynomial.C (P.coeff i) * r ^ i) (Finset.range (e + 1)))
  rw [hcoeff_sum]
  have hterm : ∀ i ∈ Finset.range (e + 1),
      (Polynomial.C (P.coeff i) * r ^ i).coeff (e - 1) =
        (if i = e - 1 then P.coeff (e - 1) else 0) +
        (if i = e then -(P.coeff e * ((e : ℝ) * D)) else 0) := by
    intro i hi
    rw [Polynomial.coeff_C_mul]
    have hle : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i = e - 1
    · subst i
      rw [if_pos rfl, if_neg (by omega), add_zero]
      have hmonic : (r ^ (e - 1)).Monic := (Polynomial.monic_X_sub_C D).pow (e - 1)
      have hdegpow : (r ^ (e - 1)).natDegree = e - 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hcoef1 : (r ^ (e - 1)).coeff (e - 1) = 1 := by
        simpa [hdegpow] using hmonic.coeff_natDegree
      rw [hcoef1, mul_one]
    · by_cases h2 : i = e
      · subst i
        rw [if_neg h1, if_pos rfl, zero_add]
        have hr : r = Polynomial.X + Polynomial.C (-D) := by
          simp [r, sub_eq_add_neg]
        rw [hr, Polynomial.coeff_X_add_C_pow]
        have hchoose : Nat.choose e (e - 1) = e := by
          have h := Nat.choose_symm (show 1 ≤ e from he)
          rw [show e - 1 = e - 1 from rfl] at h
          -- h : e.choose (e - 1) = e.choose 1? Actually choose_symm with k=1
          simpa using h
        have hsub : e - (e - 1) = 1 := by omega
        rw [hsub, pow_one, hchoose]
        ring
      · rw [if_neg h1, if_neg h2, add_zero]
        have hlt : i < e - 1 := by omega
        have hdegpow : (r ^ i).natDegree ≤ i := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hzero : (r ^ i).coeff (e - 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegpow hlt)
        rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsum_split : ∑ i ∈ Finset.range (e + 1),
      ((if i = e - 1 then P.coeff (e - 1) else 0) +
        (if i = e then -(P.coeff e * ((e : ℝ) * D)) else 0)) =
      (∑ i ∈ Finset.range (e + 1), (if i = e - 1 then P.coeff (e - 1) else 0)) +
      (∑ i ∈ Finset.range (e + 1), (if i = e then -(P.coeff e * ((e : ℝ) * D)) else 0)) :=
    Finset.sum_add_distrib
  rw [hsum_split, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hmem1 : e - 1 ∈ Finset.range (e + 1) := by simp only [Finset.mem_range]; omega
  have hmem2 : e ∈ Finset.range (e + 1) := by simp
  rw [if_pos hmem1, if_pos hmem2]
  ring

private lemma poly_sub_eval_bound
    (P : Polynomial ℝ) (D e δ : ℕ) (he : 1 ≤ e)
    (hdeg : P.natDegree ≤ e)
    (hδ : (e.factorial : ℝ) * P.coeff e = (δ : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in Filter.atTop,
      (P.eval (H : ℝ) - P.eval ((H - D : ℕ) : ℝ)) * ((e - 1).factorial : ℝ) ≤
        (((D * δ : ℕ) : ℝ) + ε) * (H : ℝ) ^ (e - 1) := by
  intro ε hε
  let Q : Polynomial ℝ := P - P.comp (Polynomial.X - Polynomial.C (D : ℝ))
  have hPcompdeg : (P.comp (Polynomial.X - Polynomial.C (D : ℝ))).natDegree ≤ e := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact hdeg
  have hQdeg_le : Q.natDegree ≤ e := by
    dsimp [Q]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg hPcompdeg)
  have hQcoeff_e : Q.coeff e = 0 := by
    dsimp [Q]
    rw [coeff_comp_X_sub_C_eq_zero_of_lt P (D : ℝ) e hdeg]
    ring
  have hQdeg : Q.natDegree ≤ e - 1 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hlt : Q.natDegree < e := by
        refine lt_of_le_of_ne hQdeg_le ?_
        intro hEq
        have hcoef1 : Q.coeff e = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hEq]
        have hne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
        exact hne (by rw [← hcoef1, hQcoeff_e])
      omega
  have hQcoeff : Q.coeff (e - 1) = (e : ℝ) * (D : ℝ) * P.coeff e := by
    dsimp [Q]
    rw [coeff_comp_X_sub_C_pred P (D : ℝ) e he hdeg]
    ring
  have hfacpos : (0 : ℝ) < ((e - 1).factorial : ℝ) := by positivity
  have hcoeff_nonneg : 0 ≤ P.coeff e := by
    have hδnonneg : (0 : ℝ) ≤ (δ : ℝ) := by positivity
    have hfacpos_e : (0 : ℝ) < (e.factorial : ℝ) := by positivity
    nlinarith [hδ, hδnonneg, hfacpos_e]
  have hlead_nonneg : 0 ≤ (e : ℝ) * (D : ℝ) * P.coeff e := by positivity
  have hbound := poly_eval_bound Q (e - 1) ((e : ℝ) * (D : ℝ) * P.coeff e)
    hQdeg hQcoeff hlead_nonneg (ε / ((e - 1).factorial : ℝ)) (by positivity)
  filter_upwards [hbound, Filter.eventually_ge_atTop D] with H hHb hHD
  have hQeval' : Q.eval (H : ℝ) = P.eval (H : ℝ) - P.eval ((H - D : ℕ) : ℝ) := by
    dsimp [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    congr 1
    have hcast : (H : ℝ) - (D : ℝ) = ((H - D : ℕ) : ℝ) := (Nat.cast_sub hHD).symm
    rw [hcast]
  have hdiff_le : P.eval (H : ℝ) - P.eval ((H - D : ℕ) : ℝ) ≤ |Q.eval (H : ℝ)| := by
    rw [← hQeval']
    exact le_abs_self _
  have hmul_le : (P.eval (H : ℝ) - P.eval ((H - D : ℕ) : ℝ)) * ((e - 1).factorial : ℝ) ≤
      |Q.eval (H : ℝ)| * ((e - 1).factorial : ℝ) :=
    mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hfacpos)
  have hbound_mul : |Q.eval (H : ℝ)| * ((e - 1).factorial : ℝ) ≤
      ((e : ℝ) * (D : ℝ) * P.coeff e + ε / ((e - 1).factorial : ℝ)) *
        (H : ℝ) ^ (e - 1) * ((e - 1).factorial : ℝ) :=
    mul_le_mul_of_nonneg_right hHb (le_of_lt hfacpos)
  have hfactor : ((e : ℝ) * (D : ℝ) * P.coeff e +
      ε / ((e - 1).factorial : ℝ)) * ((e - 1).factorial : ℝ) =
      ((D * δ : ℕ) : ℝ) + ε := by
    have hfac_e : (e.factorial : ℝ) = (e : ℝ) * ((e - 1).factorial : ℝ) := by
      have hnat : e.factorial = e * (e - 1).factorial := by
        have := Nat.factorial_succ (e - 1)
        rwa [Nat.sub_add_cancel he] at this
      exact_mod_cast hnat
    have hfacne : ((e - 1).factorial : ℝ) ≠ 0 := ne_of_gt hfacpos
    rw [add_mul, div_mul_cancel₀ _ hfacne]
    congr 1
    calc
      (e : ℝ) * (D : ℝ) * P.coeff e * ((e - 1).factorial : ℝ)
          = (D : ℝ) * ((e : ℝ) * ((e - 1).factorial : ℝ) * P.coeff e) := by ring
      _ = (D : ℝ) * ((e.factorial : ℝ) * P.coeff e) := by rw [← hfac_e]
      _ = ((D * δ : ℕ) : ℝ) := by rw [hδ]; push_cast; ring
  calc
    (P.eval (H : ℝ) - P.eval ((H - D : ℕ) : ℝ)) * ((e - 1).factorial : ℝ)
        ≤ |Q.eval (H : ℝ)| * ((e - 1).factorial : ℝ) := hmul_le
    _ ≤ ((e : ℝ) * (D : ℝ) * P.coeff e + ε / ((e - 1).factorial : ℝ)) *
        (H : ℝ) ^ (e - 1) * ((e - 1).factorial : ℝ) := hbound_mul
    _ = (((e : ℝ) * (D : ℝ) * P.coeff e + ε / ((e - 1).factorial : ℝ)) *
        ((e - 1).factorial : ℝ)) * (H : ℝ) ^ (e - 1) := by ring
    _ = (((D * δ : ℕ) : ℝ) + ε) * (H : ℝ) ^ (e - 1) := by rw [hfactor]


private lemma v2_hHF_aux {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {V : Set (Fin m → Ω)}
    (hV : DenisAxSchanuel.Var.IsIrredOver Ω Ω V) (f : MvPolynomial (Fin m) Ω)
    (hf : ∃ x ∈ V, MvPolynomial.eval x f ≠ 0) {e : ℕ}
    (he : DenisAxSchanuel.Var.dim V = e) (he1 : 1 ≤ e)
    (P : Polynomial ℚ) (hPdeg : P.natDegree ≤ e)
    (hPcoeff : (e.factorial : ℚ) * P.coeff e =
      ((DenisAxSchanuel.Var.degIrr V).toNat : ℚ))
    (hPev : ∀ᶠ H in Filter.atTop,
      ((DenisAxSchanuel.Var.HF Ω V H : ℕ) : ℚ) = P.eval (H : ℚ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in Filter.atTop,
      (DenisAxSchanuel.Var.HF Ω (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H : ℝ) *
          ((e - 1).factorial : ℝ) ≤
        (((f.totalDegree * (DenisAxSchanuel.Var.degIrr V).toNat : ℕ) : ℝ) + ε) *
          (H : ℝ) ^ (e - 1) := by
  intro ε hε
  let D : ℕ := f.totalDegree
  let δ : ℕ := (DenisAxSchanuel.Var.degIrr V).toNat
  let Pℝ : Polynomial ℝ := P.map (Rat.castHom ℝ)
  have hPℝdeg : Pℝ.natDegree ≤ e := by
    dsimp [Pℝ]
    rw [Polynomial.natDegree_map_eq_of_injective (by simpa using Rat.cast_injective)]
    exact hPdeg
  have hcoeffR : (e.factorial : ℝ) * Pℝ.coeff e = (δ : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hPcoeff
    dsimp [Pℝ]
    rw [Polynomial.coeff_map]
    dsimp [δ]
    push_cast at h ⊢
    exact h
  have hPevR : ∀ᶠ H : ℕ in Filter.atTop,
      (DenisAxSchanuel.Var.HF Ω V H : ℝ) = Pℝ.eval (H : ℝ) := by
    filter_upwards [hPev] with H hH
    have hmap : Pℝ.eval (H : ℝ) = ((P.eval (H : ℚ) : ℚ) : ℝ) := by
      dsimp [Pℝ]
      have := Polynomial.eval_map_apply (p := P) (f := Rat.castHom ℝ) (x := (H : ℚ))
      simpa using this
    rw [hmap]
    have h := congrArg (fun q : ℚ => (q : ℝ)) hH
    simpa using h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hPevR
  have hpoly := poly_sub_eval_bound Pℝ D e δ he1 hPℝdeg hcoeffR ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hpoly
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop (N + D),
    Filter.eventually_ge_atTop D, Filter.eventually_ge_atTop M] with H hHN hHND hHD hHM
  have hVH : (DenisAxSchanuel.Var.HF Ω V H : ℝ) = Pℝ.eval (H : ℝ) := hN H hHN
  have hVHD : (DenisAxSchanuel.Var.HF Ω V (H - D) : ℝ) = Pℝ.eval ((H - D : ℕ) : ℝ) :=
    hN (H - D) (by omega)
  have hB2 : DenisAxSchanuel.Var.HF Ω
      (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H +
        DenisAxSchanuel.Var.HF Ω V (H - D) ≤ DenisAxSchanuel.Var.HF Ω V H := by
    have hHD' : f.totalDegree ≤ H := by dsimp [D] at hHD; exact hHD
    simpa [D] using (DenisAxSchanuel.Var.HF_inter_hypersurface_le
      (m := m) hV f hf H hHD')
  have hB2R : (DenisAxSchanuel.Var.HF Ω
      (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H : ℝ) +
        (DenisAxSchanuel.Var.HF Ω V (H - D) : ℝ) ≤
          (DenisAxSchanuel.Var.HF Ω V H : ℝ) := by
    exact_mod_cast hB2
  have hleVals : (DenisAxSchanuel.Var.HF Ω
      (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H : ℝ) ≤
        Pℝ.eval (H : ℝ) - Pℝ.eval ((H - D : ℕ) : ℝ) := by
    linarith
  have hbound := hM H hHM
  have htarget : (DenisAxSchanuel.Var.HF Ω
      (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H : ℝ) *
        ((e - 1).factorial : ℝ) ≤
      (((f.totalDegree * (DenisAxSchanuel.Var.degIrr V).toNat : ℕ) : ℝ) + ε) *
        (H : ℝ) ^ (e - 1) := by
    have hfac_nonneg : (0 : ℝ) ≤ ((e - 1).factorial : ℝ) := by positivity
    calc
      (DenisAxSchanuel.Var.HF Ω
          (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) H : ℝ) *
            ((e - 1).factorial : ℝ)
          ≤ (Pℝ.eval (H : ℝ) - Pℝ.eval ((H - D : ℕ) : ℝ)) *
            ((e - 1).factorial : ℝ) :=
              mul_le_mul_of_nonneg_right hleVals hfac_nonneg
      _ ≤ (((D * δ : ℕ) : ℝ) + ε) * (H : ℝ) ^ (e - 1) := hbound
      _ = (((f.totalDegree * (DenisAxSchanuel.Var.degIrr V).toNat : ℕ) : ℝ) + ε) *
            (H : ℝ) ^ (e - 1) := by rfl
  exact htarget


private lemma v2_dim_eq_nat_of_isIrred {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {V : Set (Fin m → Ω)} (hV : DenisAxSchanuel.Var.IsIrredOver Ω Ω V) :
    ∃ e : ℕ, DenisAxSchanuel.Var.dim V = e := by
  haveI : (MvPolynomial.vanishingIdeal Ω V).IsPrime := hV.2.2
  let A := MvPolynomial (Fin m) Ω ⧸ MvPolynomial.vanishingIdeal Ω V
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  let e : ℕ := (Algebra.trdeg Ω A).toNat
  have hcard : Algebra.trdeg Ω A = (e : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 e hfin).mp rfl
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e]
  exact hcard

private theorem v2_components_inter_hypersurface_proof {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {V : Set (Fin m → Ω)} (hV : DenisAxSchanuel.Var.IsIrredOver Ω Ω V)
    (f : MvPolynomial (Fin m) Ω) (hf : ∃ x ∈ V, MvPolynomial.eval x f ≠ 0) {e : ℕ}
    (he : DenisAxSchanuel.Var.dim V = e) :
    (∀ C ∈ DenisAxSchanuel.Var.components
      (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})),
      DenisAxSchanuel.Var.dim C + 1 = (e : WithBot ℕ∞)) ∧
      (∑ᶠ (C : Set (Fin m → Ω))
        (_ : C ∈ DenisAxSchanuel.Var.components (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f}))),
        DenisAxSchanuel.Var.degIrr C) ≤ f.totalDegree * DenisAxSchanuel.Var.degIrr V := by
  classical
  let W : Set (Fin m → Ω) := V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})
  have hB1 : ∀ C ∈ DenisAxSchanuel.Var.components W,
      DenisAxSchanuel.Var.dim C + 1 = (e : WithBot ℕ∞) :=
    DenisAxSchanuel.Var.dim_components_inter_hypersurface hV f hf he
  refine ⟨hB1, ?_⟩
  by_cases he0 : e = 0
  · subst e
    have hEmpty : DenisAxSchanuel.Var.components W = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨k, hk⟩ := v2_dim_eq_nat_of_isIrred hC.2.1
      have h := hB1 C hC
      rw [hk] at h
      have hk1 : k + 1 = 0 := by exact_mod_cast h
      omega
    have hEmpty' : DenisAxSchanuel.Var.components
        (V ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) = ∅ := by
      simpa [W] using hEmpty
    simp [hEmpty']
  · have he1 : 1 ≤ e := by omega
    obtain ⟨hdegIrr_ne, P, hPdeg, hPcoeff, hPev⟩ :=
      DenisAxSchanuel.Var.exists_affine_hilbertPoly hV he
    have hZ : DenisAxSchanuel.Var.IsClosedOver Ω Ω W := by
      obtain ⟨I, hVI⟩ := hV.1
      refine ⟨I ⊔ Ideal.span {f}, ?_⟩
      have hWeq : W = MvPolynomial.zeroLocus Ω I ∩
          MvPolynomial.zeroLocus Ω (Ideal.span {f}) := by
        dsimp [W]
        rw [hVI]
      rw [hWeq]
      ext x
      rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
        MvPolynomial.mem_zeroLocus_iff]
      constructor
      · rintro ⟨h1, h2⟩ p hp
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
        rw [map_add, h1 a ha, h2 b hb, add_zero]
      · intro h
        exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
          fun b hb => h b (Ideal.mem_sup_right hb)⟩
    have hdimAll : ∀ C ∈ DenisAxSchanuel.Var.components W,
        DenisAxSchanuel.Var.dim C = ((e - 1 : ℕ) : WithBot ℕ∞) := by
      intro C hC
      obtain ⟨k, hk⟩ := v2_dim_eq_nat_of_isIrred hC.2.1
      have h := hB1 C hC
      rw [hk] at h
      have hk1 : k + 1 = e := by exact_mod_cast h
      have hkeq : k = e - 1 := by omega
      rw [hk, hkeq]
    have hHF := v2_hHF_aux hV f hf he he1 P hPdeg hPcoeff hPev
    have hsum := DenisAxSchanuel.Var.sum_degIrr_le_of_HF hZ hdimAll hHF
    refine hsum.trans_eq ?_
    rw [ENat.coe_mul, ENat.coe_toNat hdegIrr_ne]


private lemma v2_zeroLocus_radical_eq {Ω : Type*} [Field Ω] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) Ω)) :
    MvPolynomial.zeroLocus Ω I.radical = MvPolynomial.zeroLocus Ω I := by
  apply Set.Subset.antisymm
  · exact MvPolynomial.zeroLocus_anti_mono (k := Ω) (Ideal.le_radical)
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    rw [Ideal.mem_radical_iff] at hp
    obtain ⟨n, hn⟩ := hp
    have hxn : (MvPolynomial.aeval x p) ^ n = 0 := by
      rw [← map_pow]
      exact hx _ hn
    exact eq_zero_of_pow_eq_zero hxn

private lemma v2_closed_eq_zeroLocus_vanishing {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    (A : Set (Fin m → Ω)) (hA : DenisAxSchanuel.Var.IsClosedOver Ω Ω A) :
    A = MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω A) := by
  obtain ⟨J, rfl⟩ := hA
  have hrad : MvPolynomial.vanishingIdeal Ω (MvPolynomial.zeroLocus Ω J) = J.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
  rw [hrad]
  exact (v2_zeroLocus_radical_eq J).symm

private lemma v2_components_of_irred {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {V : Set (Fin m → Ω)} (hV : DenisAxSchanuel.Var.IsIrredOver Ω Ω V) :
    DenisAxSchanuel.Var.components V = {V} := by
  ext C
  constructor
  · intro hC
    rw [Set.mem_singleton_iff]
    exact (hC.2.2 V hC.1 subset_rfl hV).symm
  · intro hC
    rw [Set.mem_singleton_iff] at hC
    subst C
    refine ⟨subset_rfl, hV, ?_⟩
    intro C' hVC' hC'V hC'irred
    exact Set.Subset.antisymm hC'V hVC'

private lemma v2_exists_component_ge {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {Y C : Set (Fin m → Ω)}
    (hY : DenisAxSchanuel.Var.IsClosedOver Ω Ω Y)
    (hC : DenisAxSchanuel.Var.IsIrredOver Ω Ω C) (hCY : C ⊆ Y) :
    ∃ C0 ∈ DenisAxSchanuel.Var.components Y, C ⊆ C0 := by
  classical
  by_contra h
  push_neg at h
  have hcomp := (DenisAxSchanuel.Var.components_finite hY).1
  let T : Finset (Set (Fin m → Ω)) := hcomp.toFinset
  have hnotle : ∀ C0 ∈ T, ¬ MvPolynomial.vanishingIdeal Ω C0 ≤
      MvPolynomial.vanishingIdeal Ω C := by
    intro C0 hC0 hle
    have hC0comp : C0 ∈ DenisAxSchanuel.Var.components Y := by
      simpa [T] using hC0
    have hCeq := v2_closed_eq_zeroLocus_vanishing C hC.1
    have hC0eq := v2_closed_eq_zeroLocus_vanishing C0 hC0comp.2.1.1
    apply h C0 hC0comp
    rw [hCeq, hC0eq]
    exact MvPolynomial.zeroLocus_anti_mono (k := Ω) hle
  have hex : ∀ C0 : Set (Fin m → Ω),
      ∃ f : MvPolynomial (Fin m) Ω, C0 ∈ T →
        f ∈ MvPolynomial.vanishingIdeal Ω C0 ∧
        f ∉ MvPolynomial.vanishingIdeal Ω C := by
    intro C0
    by_cases hC0 : C0 ∈ T
    · obtain ⟨f, hf1, hf2⟩ := Set.not_subset.mp (hnotle C0 hC0)
      exact ⟨f, fun _ => ⟨hf1, hf2⟩⟩
    · exact ⟨0, fun hh => absurd hh hC0⟩
  choose g hg using hex
  let P : MvPolynomial (Fin m) Ω := ∏ C0 ∈ T, g C0
  have hPY : P ∈ MvPolynomial.vanishingIdeal Ω Y := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [show P = ∏ C0 ∈ T, g C0 from rfl]
    have hx' := (DenisAxSchanuel.Var.components_finite hY).2 ▸ hx
    rcases Set.mem_sUnion.mp hx' with ⟨C0, hC0comp, hxC0⟩
    have hC0T : C0 ∈ T := by
      simpa [T] using hcomp.mem_toFinset.mpr hC0comp
    have hvg : MvPolynomial.aeval x (g C0) = 0 :=
      (MvPolynomial.mem_vanishingIdeal_iff.mp (hg C0 hC0T).1) x hxC0
    calc MvPolynomial.aeval x P = ∏ C0 ∈ T, MvPolynomial.aeval x (g C0) := by
          rw [map_prod]
      _ = 0 := Finset.prod_eq_zero hC0T hvg
  have hPC : P ∈ MvPolynomial.vanishingIdeal Ω C :=
    (MvPolynomial.vanishingIdeal_anti_mono (k := Ω) hCY) hPY
  have hprime : (MvPolynomial.vanishingIdeal Ω C).IsPrime := hC.2.2
  obtain ⟨C0, hC0T, hgC⟩ := (hprime.prod_mem_iff (s := T) (x := g)
    (p := MvPolynomial.vanishingIdeal Ω C)).mp hPC
  exact (hg C0 hC0T).2 hgC

private lemma v2_finsum_mem_eq_finset_sum {α M : Type*} [AddCommMonoid M] {S : Set α}
    (hS : S.Finite) (f : α → M) :
    (∑ᶠ a ∈ S, f a) = ∑ a ∈ hS.toFinset, f a := by
  classical
  have hf : (S ∩ Function.support f).Finite := hS.subset Set.inter_subset_left
  rw [finsum_mem_eq_sum f (hf := hf)]
  apply Finset.sum_subset
  · intro x hx
    have hx1 : x ∈ S ∩ Function.support f := (Set.Finite.mem_toFinset hf).mp hx
    exact (Set.Finite.mem_toFinset hS).mpr hx1.1
  · intro x hxS hxnot
    have hxS' : x ∈ S := (Set.Finite.mem_toFinset hS).mp hxS
    have hxnot' : x ∉ S ∩ Function.support f := by
      intro h
      exact hxnot ((Set.Finite.mem_toFinset hf).mpr h)
    have hnotsupp : x ∉ Function.support f := fun hs => hxnot' ⟨hxS', hs⟩
    exact Function.notMem_support.mp hnotsupp

private lemma v2_components_finsum_eq_sum {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {Y : Set (Fin m → Ω)} (hY : DenisAxSchanuel.Var.IsClosedOver Ω Ω Y) :
    (∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ DenisAxSchanuel.Var.components Y),
      DenisAxSchanuel.Var.degIrr C) =
    ∑ C ∈ (DenisAxSchanuel.Var.components_finite hY).1.toFinset,
      DenisAxSchanuel.Var.degIrr C :=
  v2_finsum_mem_eq_finset_sum (DenisAxSchanuel.Var.components_finite hY).1
    (fun C => DenisAxSchanuel.Var.degIrr C)

private lemma v2_isClosedOver_inter {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {C : Set (Fin m → Ω)} (hC : DenisAxSchanuel.Var.IsClosedOver Ω Ω C)
    (f : MvPolynomial (Fin m) Ω) :
    DenisAxSchanuel.Var.IsClosedOver Ω Ω
      (C ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) := by
  obtain ⟨I, rfl⟩ := hC
  refine ⟨I ⊔ Ideal.span {f}, ?_⟩
  ext x
  rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩

private theorem v2_deg_inter_hyperplane_le {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {Z : Set (Fin m → Ω)} (hZ : DenisAxSchanuel.Var.IsClosedOver Ω Ω Z)
    {f : MvPolynomial (Fin m) Ω} (hfdeg : f.totalDegree ≤ 1) :
    DenisAxSchanuel.Var.deg (Z ∩ MvPolynomial.zeroLocus Ω (Ideal.span {f})) ≤
      DenisAxSchanuel.Var.deg Z := by
  classical
  let Zf : Set (Fin m → Ω) := MvPolynomial.zeroLocus Ω (Ideal.span {f})
  let W : Set (Fin m → Ω) := Z ∩ Zf
  have hW : DenisAxSchanuel.Var.IsClosedOver Ω Ω W := v2_isClosedOver_inter hZ f
  let T : Finset (Set (Fin m → Ω)) :=
    (DenisAxSchanuel.Var.components_finite hZ).1.toFinset
  let S : Finset (Set (Fin m → Ω)) :=
    (DenisAxSchanuel.Var.components_finite hW).1.toFinset
  have hdegW := v2_components_finsum_eq_sum hW
  have hdegZ := v2_components_finsum_eq_sum hZ
  have hex : ∀ E : Set (Fin m → Ω), ∃ C : Set (Fin m → Ω),
      E ∈ S → C ∈ DenisAxSchanuel.Var.components Z ∧ E ⊆ C := by
    intro E
    by_cases hE : E ∈ S
    · have hEcomp : E ∈ DenisAxSchanuel.Var.components W := by simpa [S] using hE
      have hEZ : E ⊆ Z := hEcomp.1.trans Set.inter_subset_left
      obtain ⟨C, hC, hsub⟩ := v2_exists_component_ge hZ hEcomp.2.1 hEZ
      exact ⟨C, fun _ => ⟨hC, hsub⟩⟩
    · exact ⟨E, fun h => absurd h hE⟩
  choose c hc using hex
  have hcT : ∀ E ∈ S, c E ∈ T := by
    intro E hE
    have hcomp := (hc E hE).1
    simpa [T] using
      ((DenisAxSchanuel.Var.components_finite hZ).1.mem_toFinset).mpr hcomp
  have hEc : ∀ E ∈ S, E ∈ DenisAxSchanuel.Var.components (c E ∩ Zf) := by
    intro E hE
    have hEcomp : E ∈ DenisAxSchanuel.Var.components W := by simpa [S] using hE
    have hcE := hc E hE
    refine ⟨?_, hEcomp.2.1, ?_⟩
    · intro x hx
      exact ⟨hcE.2 hx, hEcomp.1 hx |>.2⟩
    · intro F hEF hFsub hFirr
      have hFZ : F ⊆ Z := hFsub.trans fun x hx => (hcE.1).1 hx.1
      have hFW : F ⊆ W := fun x hx => ⟨hFZ hx, hFsub hx |>.2⟩
      exact hEcomp.2.2 F hEF hFW hFirr
  have hfib_le : ∀ C ∈ T,
      ∑ E ∈ S.filter (fun E => c E = C), DenisAxSchanuel.Var.degIrr E ≤
        DenisAxSchanuel.Var.degIrr C := by
    intro C hC
    have hCcomp : C ∈ DenisAxSchanuel.Var.components Z := by simpa [T] using hC
    have hYint : DenisAxSchanuel.Var.IsClosedOver Ω Ω (C ∩ Zf) :=
      v2_isClosedOver_inter hCcomp.2.1.1 f
    let TC : Finset (Set (Fin m → Ω)) :=
      (DenisAxSchanuel.Var.components_finite hYint).1.toFinset
    have hsub : S.filter (fun E => c E = C) ⊆ TC := by
      intro E hE
      rw [Finset.mem_filter] at hE
      have hEcE : E ∈ DenisAxSchanuel.Var.components (c E ∩ Zf) := hEc E hE.1
      rw [hE.2] at hEcE
      simpa [TC] using
        ((DenisAxSchanuel.Var.components_finite hYint).1.mem_toFinset).mpr hEcE
    have hle1 : ∑ E ∈ S.filter (fun E => c E = C),
        DenisAxSchanuel.Var.degIrr E ≤
        ∑ F ∈ TC, DenisAxSchanuel.Var.degIrr F :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => zero_le)
    have hbound : ∑ F ∈ TC, DenisAxSchanuel.Var.degIrr F ≤
        DenisAxSchanuel.Var.degIrr C := by
      by_cases hvan : ∀ x ∈ C, MvPolynomial.eval x f = 0
      · have hCe : C ∩ Zf = C := by
          apply Set.Subset.antisymm Set.inter_subset_left
          intro x hx
          refine ⟨hx, ?_⟩
          change x ∈ MvPolynomial.zeroLocus Ω (Ideal.span {f})
          rw [MvPolynomial.zeroLocus_span]
          intro p hp
          rw [Set.mem_singleton_iff] at hp
          subst p
          exact hvan x hx
        have hTCeq : TC = {C} := by
          ext D
          simp only [TC, Set.Finite.mem_toFinset]
          rw [hCe, v2_components_of_irred hCcomp.2.1]
          simp
        rw [hTCeq]
        simp
      · push_neg at hvan
        have hvan' : ∃ x ∈ C, MvPolynomial.eval x f ≠ 0 := hvan
        obtain ⟨eC, heC⟩ := v2_dim_eq_nat_of_isIrred hCcomp.2.1
        obtain ⟨-, hsumC⟩ := v2_components_inter_hypersurface_proof hCcomp.2.1 f hvan' heC
        calc
          ∑ F ∈ TC, DenisAxSchanuel.Var.degIrr F =
              ∑ᶠ (F : Set (Fin m → Ω))
                (_ : F ∈ DenisAxSchanuel.Var.components (C ∩ Zf)),
                DenisAxSchanuel.Var.degIrr F :=
            (v2_components_finsum_eq_sum hYint).symm
          _ ≤ f.totalDegree * DenisAxSchanuel.Var.degIrr C := hsumC
          _ ≤ 1 * DenisAxSchanuel.Var.degIrr C := by
              gcongr
              exact_mod_cast hfdeg
          _ = DenisAxSchanuel.Var.degIrr C := one_mul _
    exact hle1.trans hbound
  unfold DenisAxSchanuel.Var.deg
  change (∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ DenisAxSchanuel.Var.components W),
      DenisAxSchanuel.Var.degIrr C) ≤
    (∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ DenisAxSchanuel.Var.components Z),
      DenisAxSchanuel.Var.degIrr C)
  rw [hdegW, hdegZ]
  have hmap := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := c) hcT
    (fun E => DenisAxSchanuel.Var.degIrr E)
  rw [← hmap]
  exact Finset.sum_le_sum hfib_le


private noncomputable def v2_affineCoeff {Ω : Type*} [Field Ω] {m : ℕ}
    (ℓ : (Fin m → Ω) →ₗ[Ω] Ω) (c : Ω) : MvPolynomial (Fin m) Ω :=
  (∑ i : Fin m, MvPolynomial.C (ℓ (Pi.single i 1)) * MvPolynomial.X i) -
    MvPolynomial.C c

private lemma v2_affineCoeff_totalDegree_le_one {Ω : Type*} [Field Ω] {m : ℕ}
    (ℓ : (Fin m → Ω) →ₗ[Ω] Ω) (c : Ω) :
    (v2_affineCoeff ℓ c).totalDegree ≤ 1 := by
  unfold v2_affineCoeff
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (ℓ (Pi.single i 1)) :
        MvPolynomial (Fin m) Ω).totalDegree = 0 :=
      MvPolynomial.totalDegree_C (σ := Fin m) _
    have h2 : (MvPolynomial.X i : MvPolynomial (Fin m) Ω).totalDegree = 1 :=
      MvPolynomial.totalDegree_X (σ := Fin m) i
    rw [h1, h2]
  · simp [MvPolynomial.totalDegree_C (σ := Fin m)]

private lemma v2_affineCoeff_eval {Ω : Type*} [Field Ω] {m : ℕ}
    (ℓ : (Fin m → Ω) →ₗ[Ω] Ω) (c : Ω) (x : Fin m → Ω) :
    MvPolynomial.eval x (v2_affineCoeff ℓ c) = ℓ x - c := by
  unfold v2_affineCoeff
  rw [map_sub, MvPolynomial.eval_C, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hlin : ℓ x = ∑ i : Fin m, ℓ (Pi.single i (1 : Ω)) * x i := by
    have hxsum : x = ∑ i : Fin m, x i • Pi.single i (1 : Ω) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [hlin]

private lemma v2_affineSubspace_isClosedOver {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    (E : AffineSubspace Ω (Fin m → Ω)) :
    DenisAxSchanuel.Var.IsClosedOver Ω Ω (E : Set (Fin m → Ω)) := by
  classical
  by_cases hEne : (E : Set (Fin m → Ω)) = ∅
  · refine ⟨⊤, ?_⟩
    rw [hEne, MvPolynomial.zeroLocus_top]
    rfl
  · have hne : (E : Set (Fin m → Ω)).Nonempty := Set.nonempty_iff_ne_empty.mpr hEne
    obtain ⟨p, hp⟩ := hne
    let W : Submodule Ω (Fin m → Ω) := E.direction
    let Q := (Fin m → Ω) ⧸ W
    letI : Module.Free Ω Q := Module.Free.of_divisionRing Ω Q
    let b := Module.finBasis Ω Q
    let lam : Fin (Module.finrank Ω Q) → (Fin m → Ω) →ₗ[Ω] Ω :=
      fun j => (b.coord j).comp W.mkQ
    let f : Fin (Module.finrank Ω Q) → MvPolynomial (Fin m) Ω :=
      fun j => v2_affineCoeff (lam j) (lam j p)
    refine ⟨Ideal.span (Set.range f), ?_⟩
    ext x
    rw [MvPolynomial.zeroLocus_span]
    change x ∈ (E : Set (Fin m → Ω)) ↔ ∀ q ∈ Set.range f, MvPolynomial.aeval x q = 0
    constructor
    · intro hx q hq
      obtain ⟨j, rfl⟩ := hq
      rw [MvPolynomial.aeval_eq_eval, v2_affineCoeff_eval]
      have hdir : x -ᵥ p ∈ W :=
        (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mpr hx
      have hdir' : x - p ∈ W := by simpa [W, vsub_eq_sub] using hdir
      have hlam : lam j (x - p) = 0 := by
        dsimp [lam]
        change (b.coord j) (W.mkQ (x - p)) = 0
        have hmk : Submodule.Quotient.mk (x - p) = (0 : Q) :=
          (Submodule.Quotient.mk_eq_zero W).mpr hdir'
        rw [Submodule.mkQ_apply, hmk, map_zero]
      rw [LinearMap.map_sub] at hlam
      exact hlam
    · intro hx
      apply (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mp
      change x -ᵥ p ∈ W
      have hyW : x - p ∈ W := by
        have hzero : ∀ j : Fin (Module.finrank Ω Q),
            (b.repr (W.mkQ (x - p))) j = 0 := by
          intro j
          have hfj := hx (f j) ⟨j, rfl⟩
          rw [MvPolynomial.aeval_eq_eval, v2_affineCoeff_eval] at hfj
          have hlam : lam j (x - p) = 0 := by
            rw [LinearMap.map_sub]
            exact hfj
          change (b.coord j) (W.mkQ (x - p)) = 0
          rw [Module.Basis.coord_apply]
          exact hlam
        have hy0 : W.mkQ (x - p) = 0 :=
          b.ext_elem fun j => by simpa using hzero j
        have hmem : x - p ∈ W.mkQ.ker := LinearMap.mem_ker.mpr hy0
        rwa [Submodule.ker_mkQ] at hmem
      simpa [W, vsub_eq_sub] using hyW


private lemma v2_deg_empty {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ} :
    DenisAxSchanuel.Var.deg (∅ : Set (Fin m → Ω)) = 0 := by
  classical
  unfold DenisAxSchanuel.Var.deg
  have hcomp : DenisAxSchanuel.Var.components (∅ : Set (Fin m → Ω)) = ∅ := by
    ext C
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hC
    have hsub : C ⊆ ∅ := hC.1
    have hne : C.Nonempty := hC.2.1.2.1
    obtain ⟨x, hx⟩ := hne
    exact hsub hx
  rw [hcomp]
  simp

private lemma v2_isClosedOver_inter_closed {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {A B : Set (Fin m → Ω)} (hA : DenisAxSchanuel.Var.IsClosedOver Ω Ω A)
    (hB : DenisAxSchanuel.Var.IsClosedOver Ω Ω B) :
    DenisAxSchanuel.Var.IsClosedOver Ω Ω (A ∩ B) := by
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  refine ⟨I ⊔ J, ?_⟩
  ext x
  rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩

private theorem v2_deg_inter_affineSubspace_proof {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {Z : Set (Fin m → Ω)} (hZ : DenisAxSchanuel.Var.IsClosedOver Ω Ω Z)
    (E : AffineSubspace Ω (Fin m → Ω)) :
    DenisAxSchanuel.Var.deg (Z ∩ (E : Set (Fin m → Ω))) ≤
      DenisAxSchanuel.Var.deg Z := by
  classical
  have hmain : ∀ c : ℕ, ∀ (Z : Set (Fin m → Ω)),
      DenisAxSchanuel.Var.IsClosedOver Ω Ω Z → ∀ (E : AffineSubspace Ω (Fin m → Ω)),
      m - Module.finrank Ω E.direction = c →
      DenisAxSchanuel.Var.deg (Z ∩ (E : Set (Fin m → Ω))) ≤
        DenisAxSchanuel.Var.deg Z := by
    intro c
    refine Nat.strong_induction_on c (fun c ih => ?_)
    intro Z hZ E hn
    by_cases hEempty : (E : Set (Fin m → Ω)) = ∅
    · rw [hEempty, Set.inter_empty]
      rw [v2_deg_empty]
      exact zero_le
    · have hne : (E : Set (Fin m → Ω)).Nonempty := Set.nonempty_iff_ne_empty.mpr hEempty
      obtain ⟨p, hp⟩ := hne
      by_cases hkm : Module.finrank Ω E.direction = m
      · have htop : E.direction = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [Module.finrank_fin_fun]
          exact hkm
        have hEuniv : (E : Set (Fin m → Ω)) = Set.univ := by
          rw [Set.eq_univ_iff_forall]
          intro x
          have hmem : x -ᵥ p ∈ E.direction := by
            rw [htop]
            trivial
          exact (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).mp hmem
        rw [hEuniv, Set.inter_univ]
      · have hkm_lt : Module.finrank Ω E.direction < m := by
          have hle : Module.finrank Ω E.direction ≤ m := by
            simpa using (Submodule.finrank_le (R := Ω) E.direction :
              Module.finrank Ω E.direction ≤ Module.finrank Ω (Fin m → Ω))
          omega
        have hWne_top : E.direction ≠ ⊤ := by
          intro htop
          rw [htop] at hkm_lt
          simp [Module.finrank_fin_fun] at hkm_lt
        have hWlt : E.direction < ⊤ := lt_of_le_of_ne le_top hWne_top
        obtain ⟨ℓ, hℓne, hWℓ⟩ := Submodule.exists_le_ker_of_lt_top E.direction hWlt
        have hvex : ∃ v : Fin m → Ω, ℓ v ≠ 0 := by
          by_contra h
          push_neg at h
          apply hℓne
          apply LinearMap.ext
          intro x
          simpa using h x
        obtain ⟨v, hv⟩ := hvex
        let W' : Submodule Ω (Fin m → Ω) := E.direction ⊔ Submodule.span Ω {v}
        let E'' : AffineSubspace Ω (Fin m → Ω) := AffineSubspace.mk' p W'
        let H : AffineSubspace Ω (Fin m → Ω) :=
          AffineSubspace.mk' p (LinearMap.ker ℓ)
        let f : MvPolynomial (Fin m) Ω := v2_affineCoeff ℓ (ℓ p)
        have hv_notin : v ∉ E.direction := by
          intro hmem
          apply hv
          exact LinearMap.mem_ker.mp (hWℓ hmem)
        have hv_mem_W' : v ∈ W' :=
          Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
        have hWltW' : E.direction < W' := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          apply hv_notin
          rw [heq]
          exact hv_mem_W'
        have hfrlt : Module.finrank Ω E.direction < Module.finrank Ω W' :=
          Submodule.finrank_lt_finrank_of_lt hWltW'
        have hfrle : Module.finrank Ω W' ≤ m := by
          simpa using (Submodule.finrank_le (R := Ω) W' :
            Module.finrank Ω W' ≤ Module.finrank Ω (Fin m → Ω))
        have hdec : m - Module.finrank Ω W' < c := by
          omega
        have hH_eq : (H : Set (Fin m → Ω)) =
            MvPolynomial.zeroLocus Ω (Ideal.span {f}) := by
          ext x
          rw [MvPolynomial.zeroLocus_span]
          change x ∈ AffineSubspace.mk' p (LinearMap.ker ℓ) ↔
            ∀ q ∈ ({f} : Set (MvPolynomial (Fin m) Ω)),
              MvPolynomial.aeval (R := Ω) x q = 0
          rw [AffineSubspace.mem_mk']
          simp only [Set.mem_singleton_iff, forall_eq]
          rw [LinearMap.mem_ker, MvPolynomial.aeval_eq_eval, v2_affineCoeff_eval]
          rw [vsub_eq_sub, LinearMap.map_sub]
        have hE_eq : (E : Set (Fin m → Ω)) =
            (E'' : Set (Fin m → Ω)) ∩ (H : Set (Fin m → Ω)) := by
          ext x
          rw [show x ∈ (E : Set (Fin m → Ω)) ↔ x -ᵥ p ∈ E.direction from
            (AffineSubspace.vsub_right_mem_direction_iff_mem hp x).symm]
          change x -ᵥ p ∈ E.direction ↔
            (x ∈ AffineSubspace.mk' p W' ∧
             x ∈ AffineSubspace.mk' p (LinearMap.ker ℓ))
          rw [AffineSubspace.mem_mk', AffineSubspace.mem_mk']
          change x -ᵥ p ∈ E.direction ↔
            (x -ᵥ p ∈ W' ∧ x -ᵥ p ∈ LinearMap.ker ℓ)
          constructor
          · intro hx
            refine ⟨Submodule.mem_sup_left hx, ?_⟩
            rw [LinearMap.mem_ker]
            exact LinearMap.mem_ker.mp (hWℓ hx)
          · rintro ⟨hW', hker⟩
            have hℓy : ℓ (x -ᵥ p) = 0 := LinearMap.mem_ker.mp hker
            obtain ⟨w, hw, z, hz, hsum⟩ := Submodule.mem_sup.mp hW'
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
            rw [← ha] at hsum
            have hℓw : ℓ w = 0 := LinearMap.mem_ker.mp (hWℓ hw)
            rw [← hsum] at hℓy
            rw [map_add, hℓw, zero_add, map_smul] at hℓy
            have ha0 : a = 0 := by
              rw [smul_eq_mul] at hℓy
              exact (mul_eq_zero.mp hℓy).resolve_right hv
            rw [ha0, zero_smul, add_zero] at hsum
            exact hsum.symm ▸ hw
        have hE''dir : E''.direction = W' := AffineSubspace.direction_mk' p W'
        have hE''closed : DenisAxSchanuel.Var.IsClosedOver Ω Ω (E'' : Set (Fin m → Ω)) :=
          v2_affineSubspace_isClosedOver E''
        have hZ''closed : DenisAxSchanuel.Var.IsClosedOver Ω Ω
            (Z ∩ (E'' : Set (Fin m → Ω))) :=
          v2_isClosedOver_inter_closed hZ hE''closed
        have hstep := v2_deg_inter_hyperplane_le (Z := Z ∩ (E'' : Set (Fin m → Ω)))
          hZ''closed (v2_affineCoeff_totalDegree_le_one ℓ (ℓ p))
        have hih := ih (m - Module.finrank Ω E''.direction)
          (by rw [hE''dir]; exact hdec) Z hZ E'' rfl
        have hZinter : Z ∩ (E : Set (Fin m → Ω)) =
            (Z ∩ (E'' : Set (Fin m → Ω))) ∩ (H : Set (Fin m → Ω)) := by
          rw [hE_eq, ← Set.inter_assoc]
        rw [hZinter, hH_eq]
        exact hstep.trans hih
  exact hmain (m - Module.finrank Ω E.direction) Z hZ E rfl


/-- V2a (refined hypersurface Bezout; used in `lem:degree`(a)). For irreducible `V` and `f` not
vanishing on `V`, every component of `V ∩ Z(f)` has dimension `dim V - 1`, and their degrees sum
to at most `deg f · deg V`. -/
theorem components_inter_hypersurface {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (f : MvPolynomial (Fin m) Ω) (hf : ∃ x ∈ V, eval x f ≠ 0) {e : ℕ} (he : dim V = e) :
    (∀ C ∈ components (V ∩ zeroLocus Ω (Ideal.span {f})), dim C + 1 = (e : WithBot ℕ∞)) ∧
      ∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ components (V ∩ zeroLocus Ω (Ideal.span {f}))), degIrr C ≤
        f.totalDegree * degIrr V := by
  exact v2_components_inter_hypersurface_proof hV f hf he

/-- V2b (linear sections). `deg (Z ∩ E) ≤ deg Z` for a closed `Z` and an affine subspace `E`. -/
theorem deg_inter_affineSubspace_le {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z)
    (E : AffineSubspace Ω (Fin m → Ω)) : deg (Z ∩ (E : Set (Fin m → Ω))) ≤ deg Z := by
  exact v2_deg_inter_affineSubspace_proof hZ E

private noncomputable def v3_affineCoord {m k : ℕ}
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) (j : Fin k) : MvPolynomial (Fin m) Ω :=
  (∑ i : Fin m, MvPolynomial.C (A.linear (Pi.single i 1) j) * MvPolynomial.X i) +
    MvPolynomial.C (A 0 j)

private lemma v3_totalDegree_affineCoord_le_one {m k : ℕ}
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) (j : Fin k) :
    (v3_affineCoord A j).totalDegree ≤ 1 := by
  unfold v3_affineCoord
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (A.linear (Pi.single i 1) j) :
        MvPolynomial (Fin m) Ω).totalDegree = 0 :=
      MvPolynomial.totalDegree_C (σ := Fin m) _
    have h2 : (MvPolynomial.X i : MvPolynomial (Fin m) Ω).totalDegree = 1 :=
      MvPolynomial.totalDegree_X (σ := Fin m) i
    rw [h1, h2]
  · simp [MvPolynomial.totalDegree_C (σ := Fin m)]

private lemma v3_eval_affineCoord {m k : ℕ}
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) (x : Fin m → Ω) (j : Fin k) :
    MvPolynomial.eval x (v3_affineCoord A j) = A x j := by
  unfold v3_affineCoord
  rw [map_add, MvPolynomial.eval_C, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hA : A x = A.linear x + A 0 := by
    simpa using A.map_vadd (0 : Fin m → Ω) x
  have hlin : A.linear x j = ∑ i : Fin m, A.linear (Pi.single i (1 : Ω)) j * x i := by
    have hxsum : x = ∑ i : Fin m, x i • Pi.single i (1 : Ω) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxsum]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i hi => mul_comm _ _
  rw [hA, Pi.add_apply, hlin]

private noncomputable def v3_affinePullback {m k : ℕ}
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    MvPolynomial (Fin k) Ω →ₐ[Ω] MvPolynomial (Fin m) Ω :=
  MvPolynomial.aeval (v3_affineCoord A)

private lemma v3_aeval_affinePullback {m k : ℕ}
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) (x : Fin m → Ω)
    (P : MvPolynomial (Fin k) Ω) :
    MvPolynomial.aeval (R := Ω) x (v3_affinePullback A P) =
      MvPolynomial.aeval (R := Ω) (A x) P := by
  have h := MvPolynomial.comp_aeval_apply (f := v3_affineCoord A)
    (φ := (MvPolynomial.aeval (R := Ω) x)) P
  have hfun : (fun j => MvPolynomial.eval x (v3_affineCoord A j)) = A x := by
    funext j
    exact v3_eval_affineCoord A x j
  simpa [v3_affinePullback, hfun, MvPolynomial.aeval_eq_eval] using h

private noncomputable def v3_affineScalarPoly {m : ℕ}
    (ℓ : (Fin m → Ω) →ᵃ[Ω] Ω) (c : Ω) : MvPolynomial (Fin m) Ω :=
  (∑ i : Fin m, MvPolynomial.C (ℓ.linear (Pi.single i 1)) * MvPolynomial.X i) +
    MvPolynomial.C (ℓ 0 - c)

private lemma v3_eval_affineScalarPoly {m : ℕ}
    (ℓ : (Fin m → Ω) →ᵃ[Ω] Ω) (c : Ω) (x : Fin m → Ω) :
    MvPolynomial.eval x (v3_affineScalarPoly ℓ c) = ℓ x - c := by
  unfold v3_affineScalarPoly
  rw [map_add, MvPolynomial.eval_C, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hℓ : ℓ x = ℓ.linear x + ℓ 0 := by
    simpa using ℓ.map_vadd (0 : Fin m → Ω) x
  have hlin : ℓ.linear x = ∑ i : Fin m, ℓ.linear (Pi.single i (1 : Ω)) * x i := by
    have hxsum : x = ∑ i : Fin m, x i • Pi.single i (1 : Ω) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxsum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i hi => mul_comm _ _
  rw [hℓ, hlin]
  ring

private lemma v3_totalDegree_affineScalarPoly_le_one {m : ℕ}
    (ℓ : (Fin m → Ω) →ᵃ[Ω] Ω) (c : Ω) :
    (v3_affineScalarPoly ℓ c).totalDegree ≤ 1 := by
  unfold v3_affineScalarPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (ℓ.linear (Pi.single i 1)) :
        MvPolynomial (Fin m) Ω).totalDegree = 0 :=
      MvPolynomial.totalDegree_C (σ := Fin m) _
    have h2 : (MvPolynomial.X i : MvPolynomial (Fin m) Ω).totalDegree = 1 :=
      MvPolynomial.totalDegree_X (σ := Fin m) i
    rw [h1, h2]
  · rw [MvPolynomial.totalDegree_C (σ := Fin m)]
    norm_num

private lemma v3_vanishingIdeal_image_eq_ker {m k : ℕ}
    {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    vanishingIdeal Ω (A '' V) =
      RingHom.ker ((Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω V)).comp
        (v3_affinePullback A)).toRingHom := by
  ext P
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro hP
    change (Ideal.Quotient.mk (vanishingIdeal Ω V) (v3_affinePullback A P)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hz := hP (A x) ⟨x, hx, rfl⟩
    simpa [v3_aeval_affinePullback A x P] using hz
  · intro hP z hz
    obtain ⟨x, hx, rfl⟩ := hz
    change (Ideal.Quotient.mk (vanishingIdeal Ω V) (v3_affinePullback A P)) = 0 at hP
    have hmem : v3_affinePullback A P ∈ vanishingIdeal Ω V :=
      Ideal.Quotient.eq_zero_iff_mem.mp hP
    have hxvan := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hx
    simpa [v3_aeval_affinePullback A x P] using hxvan

private lemma v3_closure_irred {m k : ℕ} {V : Set (Fin m → Ω)}
    (hV : IsIrredOver Ω Ω V)
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    IsIrredOver Ω Ω (zeroLocus Ω (vanishingIdeal Ω (A '' V))) := by
  classical
  let I : Ideal (MvPolynomial (Fin m) Ω) := vanishingIdeal Ω V
  haveI : I.IsPrime := hV.2.2
  let φ : MvPolynomial (Fin k) Ω →ₐ[Ω] (MvPolynomial (Fin m) Ω ⧸ I) :=
    (Ideal.Quotient.mkₐ Ω I).comp (v3_affinePullback A)
  have hker : RingHom.ker φ.toRingHom = vanishingIdeal Ω (A '' V) :=
    (v3_vanishingIdeal_image_eq_ker hV A).symm
  haveI hIWprime : (vanishingIdeal Ω (A '' V)).IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime φ.toRingHom
  refine ⟨⟨vanishingIdeal Ω (A '' V), rfl⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨A x, by
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) (A x) ⟨x, hx, rfl⟩⟩
  · rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (vanishingIdeal Ω (A '' V))]
    exact hIWprime

private lemma v3_dim_le {m k : ℕ} {V : Set (Fin m → Ω)}
    (hV : IsIrredOver Ω Ω V)
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    dim (zeroLocus Ω (vanishingIdeal Ω (A '' V))) ≤ dim V := by
  classical
  let R := MvPolynomial (Fin m) Ω
  let B := MvPolynomial (Fin k) Ω
  let I : Ideal R := vanishingIdeal Ω V
  let IW : Ideal B := vanishingIdeal Ω (A '' V)
  haveI : I.IsPrime := hV.2.2
  let φ : B →ₐ[Ω] (R ⧸ I) := (Ideal.Quotient.mkₐ Ω I).comp (v3_affinePullback A)
  have hker : RingHom.ker φ.toRingHom = IW :=
    (v3_vanishingIdeal_image_eq_ker hV A).symm
  have hIWprime : IW.IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime φ.toRingHom
  haveI : IW.IsPrime := hIWprime
  let ψ : (B ⧸ IW) →ₐ[Ω] (R ⧸ I) :=
    Ideal.Quotient.liftₐ IW φ (fun a ha => by
      have hmem : a ∈ RingHom.ker φ.toRingHom := by
        rw [hker]; exact ha
      exact hmem)
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomp := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp IW φ (fun a ha => by
      have hmem : a ∈ RingHom.ker φ.toRingHom := by
        rw [hker]; exact ha
      exact hmem)) f
    have hcompg := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp IW φ (fun a ha => by
      have hmem : a ∈ RingHom.ker φ.toRingHom := by
        rw [hker]; exact ha
      exact hmem)) g
    have h1 : ψ (Ideal.Quotient.mk IW f) = φ f := by
      simpa [ψ, Ideal.Quotient.mkₐ_eq_mk] using hcomp
    have h2 : ψ (Ideal.Quotient.mk IW g) = φ g := by
      simpa [ψ, Ideal.Quotient.mkₐ_eq_mk] using hcompg
    have hfg : φ (f - g) = 0 := by
      rw [h1, h2] at hxy
      rw [map_sub, hxy, sub_self]
    have hmem : f - g ∈ IW := by
      rw [← hker]
      exact hfg
    have hzero : (Ideal.Quotient.mk IW (f - g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hWvan : vanishingIdeal Ω (zeroLocus Ω IW) = IW :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus IW
  have hdimW : dim (zeroLocus Ω IW) = ringKrullDim (B ⧸ IW) := by
    unfold dim
    rw [hWvan]
  have hdimV : dim V = ringKrullDim (R ⧸ I) := rfl
  rw [hdimW, hdimV]
  have htrB : Algebra.trdeg Ω (B ⧸ IW) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  have htrR : Algebra.trdeg Ω (R ⧸ I) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨nb, hnb⟩ := Cardinal.lt_aleph0.mp htrB
  obtain ⟨nr, hnr⟩ := Cardinal.lt_aleph0.mp htrR
  have hdimB : ringKrullDim (B ⧸ IW) = nb :=
    (ringKrullDim_eq_trdeg_of_fg (F := Ω) nb).mpr hnb
  have hdimR : ringKrullDim (R ⧸ I) = nr :=
    (ringKrullDim_eq_trdeg_of_fg (F := Ω) nr).mpr hnr
  rw [hdimB, hdimR]
  have hle_tr : Algebra.trdeg Ω (B ⧸ IW) ≤ Algebra.trdeg Ω (R ⧸ I) :=
    trdeg_le_of_injective (R := Ω) ψ hψinj
  rw [hnb, hnr] at hle_tr
  have hle : nb ≤ nr := by simpa using hle_tr
  exact_mod_cast hle

private lemma v3_dim_nat {m : ℕ} {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    ∃ e : ℕ, dim V = e := by
  classical
  let A := MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω V
  haveI : (vanishingIdeal Ω V).IsPrime := hV.2.2
  haveI : IsDomain A := Ideal.Quotient.isDomain _
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [ringKrullDim_eq_trdeg_of_fg (F := Ω) e]
  exact he

private lemma v3_finsum_mem_eq_finset_sum {α M : Type*} [AddCommMonoid M] {S : Set α}
    (hS : S.Finite) (f : α → M) :
    (∑ᶠ a ∈ S, f a) = ∑ a ∈ hS.toFinset, f a := by
  classical
  have hf : (S ∩ Function.support f).Finite := hS.subset Set.inter_subset_left
  rw [finsum_mem_eq_sum f (hf := hf)]
  apply Finset.sum_subset
  · intro x hx
    have hx1 : x ∈ S ∩ Function.support f := (Set.Finite.mem_toFinset hf).mp hx
    exact (Set.Finite.mem_toFinset hS).mpr hx1.1
  · intro x hxS hxnot
    have hxS' : x ∈ S := (Set.Finite.mem_toFinset hS).mp hxS
    have hxnot' : x ∉ S ∩ Function.support f := by
      intro h
      exact hxnot ((Set.Finite.mem_toFinset hf).mpr h)
    have hnotsupp : x ∉ Function.support f := fun hs => hxnot' ⟨hxS', hs⟩
    exact Function.notMem_support.mp hnotsupp

private lemma v3_irred_le {m k : ℕ} :
    ∀ e : ℕ, ∀ {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V),
      dim V = e → ∀ (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)),
      degIrr (zeroLocus Ω (vanishingIdeal Ω (A '' V))) ≤ degIrr V := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro V hV he A
    classical
    let W : Set (Fin k → Ω) := zeroLocus Ω (vanishingIdeal Ω (A '' V))
    by_cases hdimW : dim W = dim V
    · exact degIrr_closure_image_le_of_dim_eq hV A hdimW
    · have hle := v3_dim_le hV A
      have hlt : dim W < dim V := lt_of_le_of_ne hle hdimW
      obtain ⟨ℓ, c, hnotconst, hvan_eq⟩ := exists_hyperplane_dominant hV A hlt
      let f := v3_affineScalarPoly ℓ c
      let V' : Set (Fin m → Ω) := V ∩ {x | ℓ x = c}
      have hvan' : vanishingIdeal Ω (A '' V') = vanishingIdeal Ω (A '' V) := hvan_eq
      have hW_eq : W = zeroLocus Ω (vanishingIdeal Ω (A '' V')) := by
        dsimp [W]
        rw [hvan']
      have hV'eq : V' = V ∩ zeroLocus Ω (Ideal.span {f}) := by
        ext x
        constructor
        · rintro ⟨hxV, hxH⟩
          refine ⟨hxV, ?_⟩
          rw [MvPolynomial.mem_zeroLocus_iff]
          intro p hp
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
          have hfe : MvPolynomial.aeval (R := Ω) x f = ℓ x - c := by
            simpa [MvPolynomial.aeval_eq_eval, f] using v3_eval_affineScalarPoly ℓ c x
          rw [map_mul, hfe, show ℓ x - c = 0 from sub_eq_zero.mpr hxH, zero_mul]
        · rintro ⟨hxV, hxZ⟩
          refine ⟨hxV, ?_⟩
          have hzero : MvPolynomial.eval x f = 0 := by
            rw [MvPolynomial.mem_zeroLocus_iff] at hxZ
            exact hxZ f (Ideal.subset_span (Set.mem_singleton f))
          have h1 := v3_eval_affineScalarPoly ℓ c x
          rw [hzero] at h1
          exact sub_eq_zero.mp h1.symm
      have hfex : ∃ x ∈ V, MvPolynomial.eval x f ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hnotconst
        intro x hxV
        have h0 : MvPolynomial.eval x f = 0 := hcon x hxV
        have h1 := v3_eval_affineScalarPoly ℓ c x
        rw [h0] at h1
        exact sub_eq_zero.mp h1.symm
      obtain ⟨hdimcomp, hdegsum⟩ := components_inter_hypersurface hV f hfex he
      have hV'cl : IsClosedOver Ω Ω V' := by
        obtain ⟨I, hIeq⟩ := hV.1
        refine ⟨I ⊔ Ideal.span {f}, ?_⟩
        rw [hV'eq, hIeq]
        ext x
        constructor
        · intro hx
          rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff,
            MvPolynomial.mem_zeroLocus_iff] at hx
          rw [MvPolynomial.mem_zeroLocus_iff]
          intro p hp
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
          rw [map_add]
          have ha0 : MvPolynomial.aeval x a = 0 := hx.1 a ha
          have hb0 : MvPolynomial.aeval x b = 0 := hx.2 b hb
          rw [ha0, hb0, add_zero]
        · intro hx
          rw [MvPolynomial.mem_zeroLocus_iff] at hx
          constructor
          · rw [MvPolynomial.mem_zeroLocus_iff]
            intro p hp
            exact hx p (Ideal.mem_sup_left hp)
          · rw [MvPolynomial.mem_zeroLocus_iff]
            intro p hp
            exact hx p (Ideal.mem_sup_right hp)
      have hV'fin : (components V').Finite := (components_finite hV'cl).1
      let T : Finset (Set (Fin m → Ω)) := hV'fin.toFinset
      have hmemT : ∀ C, C ∈ T ↔ C ∈ components V' := fun C => Set.Finite.mem_toFinset hV'fin
      have hV'union : V' = ⋃₀ (components V') := (components_finite hV'cl).2
      have hWC_sub : ∀ C ∈ T, zeroLocus Ω (vanishingIdeal Ω (A '' C)) ⊆ W := by
        intro C hC
        have hCsub : C ⊆ V' := ((hmemT C).mp hC).1
        have hCV : C ⊆ V := fun x hx => (hCsub hx).1
        have hsubimg : A '' C ⊆ A '' V := by
          rintro z ⟨x, hx, rfl⟩
          exact ⟨x, hCV hx, rfl⟩
        have hanti : vanishingIdeal Ω (A '' V) ≤ vanishingIdeal Ω (A '' C) :=
          MvPolynomial.vanishingIdeal_anti_mono hsubimg
        exact MvPolynomial.zeroLocus_anti_mono hanti
      have hprod_mem : ∀ (g : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω),
          (∀ C ∈ T, g C ∈ vanishingIdeal Ω (A '' C)) →
          (∏ C ∈ T, g C) ∈ vanishingIdeal Ω (A '' V') := by
        intro g hg
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        rintro z ⟨x, hxV', rfl⟩
        have hxcomp : x ∈ ⋃₀ (components V') := by rw [← hV'union]; exact hxV'
        obtain ⟨C, hCcomp, hxC⟩ := Set.mem_sUnion.mp hxcomp
        have hCT : C ∈ T := (hmemT C).mpr hCcomp
        have hgC : MvPolynomial.aeval (A x) (g C) = 0 :=
          (MvPolynomial.mem_vanishingIdeal_iff.mp (hg C hCT)) (A x) ⟨x, hxC, rfl⟩
        have hprod : (∏ C ∈ T, g C) = g C * ∏ C' ∈ T.erase C, g C' :=
          (Finset.mul_prod_erase T g hCT).symm
        rw [hprod, map_mul, hgC, zero_mul]
      have hW_cover : W ⊆ ⋃ C ∈ T, zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
        intro y hyW
        by_contra hy
        have hnot' : ∀ C ∈ T, ∃ p, p ∈ vanishingIdeal Ω (A '' C) ∧
            MvPolynomial.aeval y p ≠ 0 := by
          intro C hC
          have hyC : y ∉ zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
            intro hmem
            exact hy (Set.mem_biUnion hC hmem)
          rw [MvPolynomial.mem_zeroLocus_iff] at hyC
          push_neg at hyC
          exact hyC
        let g : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω := fun C =>
          if hC : C ∈ T then Classical.choose (hnot' C hC) else 0
        have hg_mem : ∀ C ∈ T, g C ∈ vanishingIdeal Ω (A '' C) := by
          intro C hC
          simp only [g, dif_pos hC]
          exact (Classical.choose_spec (hnot' C hC)).1
        have hg_eval : ∀ C ∈ T, MvPolynomial.aeval y (g C) ≠ 0 := by
          intro C hC
          simp only [g, dif_pos hC]
          exact (Classical.choose_spec (hnot' C hC)).2
        have hp_mem := hprod_mem g hg_mem
        have hyW' : y ∈ zeroLocus Ω (vanishingIdeal Ω (A '' V')) := by
          rw [← hW_eq]; exact hyW
        have hp_y0 : MvPolynomial.aeval y (∏ C ∈ T, g C) = 0 := by
          rw [MvPolynomial.mem_zeroLocus_iff] at hyW'
          exact hyW' _ hp_mem
        have hp_yne : MvPolynomial.aeval y (∏ C ∈ T, g C) ≠ 0 := by
          rw [map_prod]
          exact Finset.prod_ne_zero_iff.mpr hg_eval
        exact hp_yne hp_y0
      have hD_image : ∀ D ∈ components W,
          ∃ C ∈ components V', D = zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
        intro D hD
        have hDW : D ⊆ W := hD.1
        by_contra hcon
        push_neg at hcon
        have hDsub : ∀ C ∈ T, ¬ D ⊆ zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
          intro C hC hsub
          have hCcomp : C ∈ components V' := (hmemT C).mp hC
          have hWC_irr := v3_closure_irred hCcomp.2.1 A
          have hWC_W := hWC_sub C hC
          have hEq : zeroLocus Ω (vanishingIdeal Ω (A '' C)) = D :=
            hD.2.2 _ hsub hWC_W hWC_irr
          exact hcon C hCcomp hEq.symm
        have hsep : ∀ C ∈ T, ∃ q, q ∈ vanishingIdeal Ω (A '' C) ∧
            q ∉ vanishingIdeal Ω D := by
          intro C hC
          by_contra hno
          push_neg at hno
          apply hDsub C hC
          intro d hdD
          rw [MvPolynomial.mem_zeroLocus_iff]
          intro q hqI
          exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hno q hqI)) d hdD
        let h : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω := fun C =>
          if hC : C ∈ T then Classical.choose (hsep C hC) else 0
        have hh_mem : ∀ C ∈ T, h C ∈ vanishingIdeal Ω (A '' C) := by
          intro C hC
          simp only [h, dif_pos hC]
          exact (Classical.choose_spec (hsep C hC)).1
        have hh_not : ∀ C ∈ T, h C ∉ vanishingIdeal Ω D := by
          intro C hC
          simp only [h, dif_pos hC]
          exact (Classical.choose_spec (hsep C hC)).2
        have hq_mem' := hprod_mem h hh_mem
        have hq_mem : (∏ C ∈ T, h C) ∈ vanishingIdeal Ω (A '' V) := hvan' ▸ hq_mem'
        have hq_PD : (∏ C ∈ T, h C) ∈ vanishingIdeal Ω D := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro d hdD
          have hdW : d ∈ W := hDW hdD
          rw [MvPolynomial.mem_zeroLocus_iff] at hdW
          exact hdW _ hq_mem
        have hq_not : (∏ C ∈ T, h C) ∉ vanishingIdeal Ω D := by
          intro hmem
          obtain ⟨C, hC, hCmem⟩ := (hD.2.1.2.2.prod_mem_iff).mp hmem
          exact hh_not C hC hCmem
        exact hq_not hq_PD
      have hWirr : IsIrredOver Ω Ω W := by
        dsimp [W]
        exact v3_closure_irred hV A
      have hWfin : (components W).Finite := (components_finite hWirr.1).1
      let ch : Set (Fin k → Ω) → Set (Fin m → Ω) := fun D =>
        if hD : D ∈ components W then Classical.choose (hD_image D hD) else ∅
      have hch_spec : ∀ D ∈ components W,
          ch D ∈ components V' ∧ D = zeroLocus Ω (vanishingIdeal Ω (A '' ch D)) := by
        intro D hD
        simp only [ch, dif_pos hD]
        exact Classical.choose_spec (hD_image D hD)
      have hdegD_le : ∀ D ∈ components W, degIrr D ≤ degIrr (ch D) := by
        intro D hD
        have hspec := hch_spec D hD
        have hCcomp : ch D ∈ components V' := hspec.1
        have hDeq : D = zeroLocus Ω (vanishingIdeal Ω (A '' ch D)) := hspec.2
        obtain ⟨eC, heC⟩ := v3_dim_nat hCcomp.2.1
        have hCcomp' : ch D ∈ components (V ∩ zeroLocus Ω (Ideal.span {f})) := by
          rwa [← hV'eq]
        have hdimEq : dim (ch D) + 1 = (e : WithBot ℕ∞) := hdimcomp (ch D) hCcomp'
        have hnat : eC + 1 = e := by
          rw [heC] at hdimEq
          exact_mod_cast hdimEq
        have hltC : eC < e := by omega
        have hih := ih eC hltC hCcomp.2.1 heC A
        rw [← hDeq] at hih
        exact hih
      have hch_inj : Set.InjOn ch (components W) := by
        intro D1 hD1 D2 hD2 hEq
        have h1 := (hch_spec D1 hD1).2
        have h2 := (hch_spec D2 hD2).2
        rw [hEq] at h1
        exact h1.trans h2.symm
      have hdegsum' : (∑ᶠ C ∈ components V', degIrr C) ≤ f.totalDegree * degIrr V := by
        rwa [← hV'eq] at hdegsum
      have hWsum_le : (∑ᶠ D ∈ components W, degIrr D) ≤ degIrr V := by
        rw [v3_finsum_mem_eq_finset_sum hWfin]
        calc
          (∑ D ∈ hWfin.toFinset, degIrr D)
              ≤ ∑ D ∈ hWfin.toFinset, degIrr (ch D) := by
                refine Finset.sum_le_sum ?_
                intro D hD
                exact hdegD_le D ((Set.Finite.mem_toFinset hWfin).mp hD)
          _ = ∑ C ∈ hWfin.toFinset.image ch, degIrr C := by
                rw [Finset.sum_image]
                intro D1 hD1 D2 hD2 hEq
                exact hch_inj ((Set.Finite.mem_toFinset hWfin).mp hD1)
                  ((Set.Finite.mem_toFinset hWfin).mp hD2) hEq
          _ ≤ ∑ C ∈ T, degIrr C := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro C hC
                  rw [Finset.mem_image] at hC
                  obtain ⟨D, hD, rfl⟩ := hC
                  have hDmem := (Set.Finite.mem_toFinset hWfin).mp hD
                  exact (hmemT (ch D)).mpr (hch_spec D hDmem).1
                · intro C hC hnot
                  exact zero_le
          _ = (∑ᶠ C ∈ components V', degIrr C) :=
                (v3_finsum_mem_eq_finset_sum hV'fin (fun C => degIrr C)).symm
          _ ≤ f.totalDegree * degIrr V := hdegsum'
          _ ≤ 1 * degIrr V := by
                exact mul_le_mul_left
                  (by exact_mod_cast v3_totalDegree_affineScalarPoly_le_one ℓ c) _
          _ = degIrr V := one_mul _
      -- convert the sum over components (all just `W`) to `degIrr W`
      have hWmem : W ∈ components W := by
        refine ⟨subset_rfl, hWirr, ?_⟩
        intro C' hWC' hC'W hC'irr
        exact le_antisymm hC'W hWC'
      have hcompW : components W = {W} := by
        ext C
        constructor
        · intro hC
          rw [Set.mem_singleton_iff]
          exact (hC.2.2 W hC.1 subset_rfl hWirr).symm
        · intro hC
          rw [Set.mem_singleton_iff] at hC
          subst C
          exact hWmem
      have hsingle : (∑ᶠ D ∈ components W, degIrr D) = degIrr W := by
        rw [hcompW]
        exact finsum_mem_singleton
      exact hsingle ▸ hWsum_le

/-- V3. The Zariski closure of the image under an affine map has degree at most `deg Z`
(Heintz 1983, Lemma 2). -/
theorem deg_closure_image_le {k : ℕ} {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z)
    (A : (Fin m → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    deg (zeroLocus Ω (vanishingIdeal Ω (A '' Z))) ≤ deg Z := by
  classical
  let W : Set (Fin k → Ω) := zeroLocus Ω (vanishingIdeal Ω (A '' Z))
  have hWcl : IsClosedOver Ω Ω W := ⟨vanishingIdeal Ω (A '' Z), rfl⟩
  have hZfin : (components Z).Finite := (components_finite hZ).1
  have hWfin : (components W).Finite := (components_finite hWcl).1
  let T : Finset (Set (Fin m → Ω)) := hZfin.toFinset
  let U : Finset (Set (Fin k → Ω)) := hWfin.toFinset
  have hmemT : ∀ C, C ∈ T ↔ C ∈ components Z := fun C => Set.Finite.mem_toFinset hZfin
  have hmemU : ∀ D, D ∈ U ↔ D ∈ components W := fun D => Set.Finite.mem_toFinset hWfin
  have hZunion : Z = ⋃₀ (components Z) := (components_finite hZ).2
  have hWC_sub : ∀ C ∈ T, zeroLocus Ω (vanishingIdeal Ω (A '' C)) ⊆ W := by
    intro C hC
    have hCV : C ⊆ Z := ((hmemT C).mp hC).1
    have hsubimg : A '' C ⊆ A '' Z := by
      rintro z ⟨x, hx, rfl⟩
      exact ⟨x, hCV hx, rfl⟩
    have hanti : vanishingIdeal Ω (A '' Z) ≤ vanishingIdeal Ω (A '' C) :=
      MvPolynomial.vanishingIdeal_anti_mono hsubimg
    exact MvPolynomial.zeroLocus_anti_mono hanti
  have hWC_irr : ∀ C ∈ T, IsIrredOver Ω Ω (zeroLocus Ω (vanishingIdeal Ω (A '' C))) := by
    intro C hC
    exact v3_closure_irred ((hmemT C).mp hC).2.1 A
  have hdegC_le : ∀ C ∈ T,
      degIrr (zeroLocus Ω (vanishingIdeal Ω (A '' C))) ≤ degIrr C := by
    intro C hC
    have hCcomp : C ∈ components Z := (hmemT C).mp hC
    obtain ⟨e, he⟩ := v3_dim_nat hCcomp.2.1
    exact v3_irred_le e hCcomp.2.1 he A
  have hprod_mem : ∀ (g : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω),
      (∀ C ∈ T, g C ∈ vanishingIdeal Ω (A '' C)) →
      (∏ C ∈ T, g C) ∈ vanishingIdeal Ω (A '' Z) := by
    intro g hg
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨x, hxZ, rfl⟩
    have hxcomp : x ∈ ⋃₀ (components Z) := by rw [← hZunion]; exact hxZ
    obtain ⟨C, hCcomp, hxC⟩ := Set.mem_sUnion.mp hxcomp
    have hCT : C ∈ T := (hmemT C).mpr hCcomp
    have hgC : MvPolynomial.aeval (A x) (g C) = 0 :=
      (MvPolynomial.mem_vanishingIdeal_iff.mp (hg C hCT)) (A x) ⟨x, hxC, rfl⟩
    have hprod : (∏ C ∈ T, g C) = g C * ∏ C' ∈ T.erase C, g C' :=
      (Finset.mul_prod_erase T g hCT).symm
    rw [hprod, map_mul, hgC, zero_mul]
  have hW_cover : W ⊆ ⋃ C ∈ T, zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
    intro y hyW
    by_contra hy
    have hnot' : ∀ C ∈ T, ∃ p, p ∈ vanishingIdeal Ω (A '' C) ∧
        MvPolynomial.aeval y p ≠ 0 := by
      intro C hC
      have hyC : y ∉ zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
        intro hmem
        exact hy (Set.mem_biUnion hC hmem)
      rw [MvPolynomial.mem_zeroLocus_iff] at hyC
      push_neg at hyC
      exact hyC
    let g : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω := fun C =>
      if hC : C ∈ T then Classical.choose (hnot' C hC) else 0
    have hg_mem : ∀ C ∈ T, g C ∈ vanishingIdeal Ω (A '' C) := by
      intro C hC
      simp only [g, dif_pos hC]
      exact (Classical.choose_spec (hnot' C hC)).1
    have hg_eval : ∀ C ∈ T, MvPolynomial.aeval y (g C) ≠ 0 := by
      intro C hC
      simp only [g, dif_pos hC]
      exact (Classical.choose_spec (hnot' C hC)).2
    have hp_mem := hprod_mem g hg_mem
    have hp_y0 : MvPolynomial.aeval y (∏ C ∈ T, g C) = 0 := by
      have hyW' : y ∈ zeroLocus Ω (vanishingIdeal Ω (A '' Z)) := hyW
      rw [MvPolynomial.mem_zeroLocus_iff] at hyW'
      exact hyW' _ hp_mem
    have hp_yne : MvPolynomial.aeval y (∏ C ∈ T, g C) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr hg_eval
    exact hp_yne hp_y0
  have hD_image : ∀ D ∈ components W,
      ∃ C ∈ components Z, D = zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
    intro D hD
    have hDW : D ⊆ W := hD.1
    by_contra hcon
    push_neg at hcon
    have hDsub : ∀ C ∈ T, ¬ D ⊆ zeroLocus Ω (vanishingIdeal Ω (A '' C)) := by
      intro C hC hsub
      have hCcomp : C ∈ components Z := (hmemT C).mp hC
      have hEq : zeroLocus Ω (vanishingIdeal Ω (A '' C)) = D :=
        hD.2.2 _ hsub (hWC_sub C hC) (hWC_irr C hC)
      exact hcon C hCcomp hEq.symm
    have hsep : ∀ C ∈ T, ∃ q, q ∈ vanishingIdeal Ω (A '' C) ∧
        q ∉ vanishingIdeal Ω D := by
      intro C hC
      by_contra hno
      push_neg at hno
      apply hDsub C hC
      intro d hdD
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro q hqI
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hno q hqI)) d hdD
    let h : Set (Fin m → Ω) → MvPolynomial (Fin k) Ω := fun C =>
      if hC : C ∈ T then Classical.choose (hsep C hC) else 0
    have hh_mem : ∀ C ∈ T, h C ∈ vanishingIdeal Ω (A '' C) := by
      intro C hC
      simp only [h, dif_pos hC]
      exact (Classical.choose_spec (hsep C hC)).1
    have hh_not : ∀ C ∈ T, h C ∉ vanishingIdeal Ω D := by
      intro C hC
      simp only [h, dif_pos hC]
      exact (Classical.choose_spec (hsep C hC)).2
    have hq_PD : (∏ C ∈ T, h C) ∈ vanishingIdeal Ω D := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro d hdD
      have hdW : d ∈ W := hDW hdD
      rw [MvPolynomial.mem_zeroLocus_iff] at hdW
      exact hdW _ (hprod_mem h hh_mem)
    have hq_not : (∏ C ∈ T, h C) ∉ vanishingIdeal Ω D := by
      intro hmem
      obtain ⟨C, hC, hCmem⟩ := (hD.2.1.2.2.prod_mem_iff).mp hmem
      exact hh_not C hC hCmem
    exact hq_not hq_PD
  let ch : Set (Fin k → Ω) → Set (Fin m → Ω) := fun D =>
    if hD : D ∈ components W then Classical.choose (hD_image D hD) else ∅
  have hch_spec : ∀ D ∈ components W,
      ch D ∈ components Z ∧ D = zeroLocus Ω (vanishingIdeal Ω (A '' ch D)) := by
    intro D hD
    simp only [ch, dif_pos hD]
    exact Classical.choose_spec (hD_image D hD)
  have hdegD_le : ∀ D ∈ components W, degIrr D ≤ degIrr (ch D) := by
    intro D hD
    have hspec := hch_spec D hD
    have hCmem : ch D ∈ T := (hmemT (ch D)).mpr hspec.1
    have hih := hdegC_le (ch D) hCmem
    rw [← hspec.2] at hih
    exact hih
  have hch_inj : Set.InjOn ch (components W) := by
    intro D1 hD1 D2 hD2 hEq
    have h1 := (hch_spec D1 hD1).2
    have h2 := (hch_spec D2 hD2).2
    rw [hEq] at h1
    exact h1.trans h2.symm
  have hdegW : deg W = ∑ D ∈ U, degIrr D := by
    unfold deg
    exact v3_finsum_mem_eq_finset_sum hWfin (fun D => degIrr D)
  have hdegZ : deg Z = ∑ C ∈ T, degIrr C := by
    unfold deg
    exact v3_finsum_mem_eq_finset_sum hZfin (fun C => degIrr C)
  rw [hdegW, hdegZ]
  calc
    (∑ D ∈ U, degIrr D)
        ≤ ∑ D ∈ U, degIrr (ch D) := by
          refine Finset.sum_le_sum ?_
          intro D hD
          exact hdegD_le D ((hmemU D).mp hD)
    _ = ∑ C ∈ U.image ch, degIrr C := by
          rw [Finset.sum_image]
          intro D1 hD1 D2 hD2 hEq
          exact hch_inj ((hmemU D1).mp hD1) ((hmemU D2).mp hD2) hEq
    _ ≤ ∑ C ∈ T, degIrr C := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro C hC
            rw [Finset.mem_image] at hC
            obtain ⟨D, hD, rfl⟩ := hC
            have hDmem := (hmemU D).mp hD
            exact (hmemT (ch D)).mpr (hch_spec D hDmem).1
          · intro C hC hnot
            exact zero_le

private lemma v4_totalDegree_aeval_le {σ τ : Type*} {R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial]
  have hC : (algebraMap R (MvPolynomial τ R) (P.coeff m)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  have hprod : (m.prod fun i e => f i ^ e).totalDegree ≤ m.sum (fun _ e => e) := by
    calc (m.prod fun i e => f i ^ e).totalDegree
        ≤ ∑ i ∈ m.support, (f i ^ m i).totalDegree := by
          rw [Finsupp.prod]
          exact MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ m.support, m i * (f i).totalDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          simpa [mul_comm] using MvPolynomial.totalDegree_pow (f i) (m i)
      _ ≤ ∑ i ∈ m.support, m i * 1 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Nat.mul_le_mul_left _ (hf i)
      _ = m.sum (fun _ e => e) := by simp [Finsupp.sum, mul_one]
  calc (algebraMap R (MvPolynomial τ R) (P.coeff m) * (m.prod fun i e => f i ^ e)).totalDegree
      ≤ (algebraMap R (MvPolynomial τ R) (P.coeff m)).totalDegree +
          (m.prod fun i e => f i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + m.sum (fun _ e => e) := by
        rw [hC]
        simpa using hprod
    _ ≤ P.totalDegree := by
        simpa using MvPolynomial.le_totalDegree (p := P) hm

/-- V4 helper: degree of a product is at most the sum of the degrees. -/
private lemma v4_totalDegree_prod_le {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin m) Ω) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- V4 helper: the dimension of an irreducible closed set is a natural number. -/
private lemma v4_dim_nat {C : Set (Fin m → Ω)} (hC : IsIrredOver Ω Ω C) :
    ∃ e : ℕ, dim C = e := by
  classical
  haveI : (vanishingIdeal Ω C).IsPrime := hC.2.2
  let A := MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω C
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  let e : ℕ := (Algebra.trdeg Ω A).toNat
  have hcard : Algebra.trdeg Ω A = (e : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 e hfin).mp rfl
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e]
  exact hcard

/-- V4 helper (sorried, geometric input): hypersurface step. -/
private lemma v4_hyper {n : ℕ} {W : Set (Fin n → Ω)} (hW : IsIrredOver Ω Ω W)
    (hdim : dim W + 1 = (n : WithBot ℕ∞)) {y : Fin n → Ω} (hy : y ∉ W) :
    ∃ f : MvPolynomial (Fin n) Ω, (∀ z ∈ W, eval z f = 0) ∧ eval y f ≠ 0 ∧
      (f.totalDegree : ℕ∞) ≤ degIrr W := by
  classical
  let R := MvPolynomial (Fin n) Ω
  let p : Ideal R := vanishingIdeal Ω W
  have hp : p.IsPrime := hW.2.2
  have hWeq : W = zeroLocus Ω p := by
    apply Set.Subset.antisymm
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le (k := Ω) W
    · obtain ⟨J, hJ⟩ := hW.1
      rw [hJ]
      apply MvPolynomial.zeroLocus_anti_mono
      dsimp [p]
      rw [hJ]
      exact MvPolynomial.le_vanishingIdeal_zeroLocus J
  obtain ⟨e, he⟩ := v4_dim_nat hW
  have he_eq : e + 1 = n := by
    have h := hdim
    rw [he] at h
    exact_mod_cast h
  have hdimW : ringKrullDim (R ⧸ p) = (e : WithBot ℕ∞) := he
  have hdimR : ringKrullDim R = (n : WithBot ℕ∞) := by
    dsimp [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := Ω) (ι := Fin n),
      ringKrullDim_eq_zero_of_field Ω]
    simp
  have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := Ω) (A := R) p
  rw [hdimW, hdimR] at hcat
  have hntop : ((n : ℕ∞) : WithBot ℕ∞) ≠ ⊤ := by
    intro h
    have h' : (n : ℕ∞) = ⊤ := WithBot.coe_injective (by simpa using h)
    exact ENat.coe_ne_top n h'
  have htopne : p.height ≠ ⊤ := by
    intro htop
    rw [htop] at hcat
    exact hntop hcat.symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htopne
  rw [← hk] at hcat
  have hnat : k + e = n := by exact_mod_cast hcat
  have hk1 : k = 1 := by omega
  have hph : p.height = 1 := by
    rw [← hk, hk1]
    rfl
  obtain ⟨f, hfp⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (R := R) hph
  have hpne : p ≠ ⊥ := by
    intro hpbot
    apply hy
    rw [hWeq, hpbot, MvPolynomial.zeroLocus_bot]
    trivial
  have hf0 : f ≠ 0 := by
    intro hfzero
    apply hpne
    rw [hfp, hfzero]
    simp
  have hfprime_ideal : (Ideal.span {f}).IsPrime := by
    convert hp using 1
    exact hfp.symm
  have hfprime : Prime f := (Ideal.span_singleton_prime hf0).mp hfprime_ideal
  have hfirr : Irreducible f := hfprime.irreducible
  have hWeq2 : W = zeroLocus Ω (Ideal.span {f}) := by
    rw [hWeq, hfp]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ zeroLocus Ω (Ideal.span {f}) := by rwa [← hWeq2]
    rw [MvPolynomial.zeroLocus_span] at hz'
    have h := hz' f (Set.mem_singleton f)
    simpa [MvPolynomial.coe_aeval_eq_eval] using h
  · intro hfy
    apply hy
    have hy' : y ∈ zeroLocus Ω (Ideal.span {f}) := by
      rw [MvPolynomial.zeroLocus_span]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst q
      simpa [MvPolynomial.coe_aeval_eq_eval] using hfy
    rwa [hWeq2]
  · have hdeg : degIrr (zeroLocus Ω (Ideal.span {f})) = (f.totalDegree : ℕ∞) :=
      (degIrr_zeroLocus_irreducible f hfirr).2
    rw [hWeq2, hdeg]

private lemma v4p_zeroLocus_vanishingIdeal_of_isClosed {Z : Set (Fin m → Ω)}
    (hZ : IsClosedOver Ω Ω Z) :
    zeroLocus Ω (vanishingIdeal Ω Z) = Z := by
  obtain ⟨K, hK⟩ := hZ
  rw [hK]
  apply Set.Subset.antisymm
  · exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus K)
  · exact MvPolynomial.zeroLocus_vanishingIdeal_le (k := Ω) _

private lemma v4p_exists_linearForm_ne_zero_on_finset {m : ℕ} [Infinite Ω]
    (S : Finset (Fin m → Ω)) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ l : Fin m → Ω, ∀ w ∈ S, ∑ j, l j * w j ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S hw ih =>
      have hSne : ∀ u ∈ S, u ≠ 0 := fun u hu => hS u (Finset.mem_insert_of_mem hu)
      have hwne : w ≠ 0 := hS w (Finset.mem_insert_self w S)
      obtain ⟨l, hl⟩ := ih hSne
      by_cases hdot : ∑ j, l j * w j ≠ 0
      · refine ⟨l, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hdot
        · exact hl u huS
      · push Not at hdot
        have hcoord : ∃ j, w j ≠ 0 := by
          by_contra h
          push Not at h
          apply hwne
          funext j
          exact h j
        obtain ⟨j0, hj0⟩ := hcoord
        let l1 : Fin m → Ω := fun j => if j = j0 then 1 else 0
        have hl1_w : ∑ j, l1 j * w j = w j0 := by
          simp only [l1]
          rw [Finset.sum_eq_single j0]
          · simp
          · intro b _ hb; simp [hb]
          · intro hnot; exact absurd (Finset.mem_univ j0) hnot
        have hl1_ne : ∑ j, l1 j * w j ≠ 0 := by simpa [hl1_w] using hj0
        let bad : Finset Ω :=
          insert (0 : Ω)
            (S.attach.image fun u =>
              if h : ∑ j, l1 j * u.1 j ≠ 0 then
                - (∑ j, l j * u.1 j) / (∑ j, l1 j * u.1 j)
              else 0)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (α := Ω) bad
        have ht0 : t ≠ 0 := by
          intro h0
          exact ht (by simp [bad, h0])
        refine ⟨fun j => l j + t * l1 j, ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with huw | huS
        · rw [huw]
          have hsum : ∑ j, (l j + t * l1 j) * w j =
              (∑ j, l j * w j) + t * (∑ j, l1 j * w j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hsum, hdot, zero_add]
          exact mul_ne_zero ht0 hl1_ne
        · have hlu := hl u huS
          have hsum : ∑ j, (l j + t * l1 j) * u j =
              (∑ j, l j * u j) + t * (∑ j, l1 j * u j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hsum]
          by_cases h1 : ∑ j, l1 j * u j = 0
          · rw [h1, mul_zero, add_zero]; exact hlu
          · intro hzero
            have htbad : t = - (∑ j, l j * u j) / (∑ j, l1 j * u j) := by
              field_simp [h1]
              linear_combination hzero
            apply ht
            simp only [bad, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
            right
            refine ⟨⟨u, huS⟩, ?_⟩
            simp [h1, htbad]

/-- V4 helper (sorried, geometric input): generic linear projection to `Ω^{e+1}`. -/
private lemma v4_proj {C : Set (Fin m → Ω)} (hC : IsIrredOver Ω Ω C) {e : ℕ} (he : dim C = e)
    (hem : e + 1 < m) (x : Fin m → Ω) (hx : x ∉ C) :
    ∃ π : (Fin m → Ω) →ₗ[Ω] (Fin (e + 1) → Ω),
      IsIrredOver Ω Ω (zeroLocus Ω (vanishingIdeal Ω (π '' C))) ∧
      dim (zeroLocus Ω (vanishingIdeal Ω (π '' C))) = e ∧
      π x ∉ zeroLocus Ω (vanishingIdeal Ω (π '' C)) := by
  let V : Set (Fin m → Ω) := C
  have hV : IsIrredOver Ω Ω V := hC
  classical
  let R := MvPolynomial (Fin m) Ω
  let I : Ideal R := vanishingIdeal Ω V
  haveI : I.IsPrime := hV.2.2
  let A := R ⧸ I
  haveI : IsDomain A := Ideal.Quotient.isDomain I
  let qm : R →ₐ[Ω] A := Ideal.Quotient.mkₐ Ω I
  let Xc : Fin m → A := fun i => qm (MvPolynomial.X i)
  have hspan : Algebra.adjoin Ω (Set.range Xc) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have hqae : MvPolynomial.aeval Xc = qm := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [Xc]
    rw [hqae]
    refine (AlgHom.range_eq_top qm).mpr ?_
    intro a
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I) a
    exact ⟨r, by
      change qm r = a
      rw [show qm r = (Ideal.Quotient.mk I) r from
        congrFun (Ideal.Quotient.mkₐ_eq_mk Ω I) r]
      exact hr⟩
  obtain ⟨d, hd, C, hy_ind, hy_fin, hdim⟩ :=
    TauCeti.exists_linear_normalization (k := Ω) (A := A) Xc hspan
  have hdimA : ringKrullDim A = (e : WithBot ℕ∞) := by
    simpa [dim, A, I, R] using he
  have hde : d = e := by
    have h : (d : WithBot ℕ∞) = (e : WithBot ℕ∞) := hdim.symm.trans hdimA
    exact_mod_cast h
  subst d
  let y : Fin e → A := fun i => ∑ j, C i j • Xc j
  have hyfin' : (MvPolynomial.aeval (R := Ω) y).Finite := by
    simpa [y] using hy_fin
  let Ypoly : Fin e → R := fun i => ∑ j, MvPolynomial.C (C i j) * MvPolynomial.X j
  have hy_eq : ∀ i, y i = qm (Ypoly i) := by
    intro i
    dsimp [y, Ypoly, Xc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmk : qm (MvPolynomial.X j) =
        (Submodule.Quotient.mk (p := (I : Submodule R R)) (MvPolynomial.X j) : A) := rfl
    rw [hmk]
    let c : Ω := C i j
    rw [← Submodule.Quotient.mk_smul (p := (I : Submodule R R)) c (MvPolynomial.X j)]
    rw [MvPolynomial.smul_eq_C_mul]
    rfl
  let B0 := MvPolynomial (Fin e) Ω
  let f : B0 →ₐ[Ω] A := MvPolynomial.aeval y
  letI : Algebra B0 A := f.toRingHom.toAlgebra
  letI : Module B0 A := Algebra.toModule
  haveI : Module.Finite B0 A := hyfin'
  haveI : Algebra.IsIntegral B0 A := Algebra.IsIntegral.of_finite B0 A
  haveI : Algebra.QuasiFinite B0 A := inferInstance
  let t_x : Fin e → Ω := fun i => MvPolynomial.eval x (Ypoly i)
  let evx : B0 →+* Ω := MvPolynomial.eval₂Hom (RingHom.id Ω) t_x
  let mx : Ideal B0 := RingHom.ker evx
  have hmxmax : mx.IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective evx ?_
    intro a
    refine ⟨MvPolynomial.C a, ?_⟩
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  haveI : mx.IsMaximal := hmxmax
  have hfinprimes : (Ideal.primesOver mx A).Finite :=
    Algebra.QuasiFinite.finite_primesOver mx
  haveI : Fintype ↥(Ideal.primesOver mx A) := hfinprimes.fintype
  have hVeq : V = zeroLocus Ω I := (v4p_zeroLocus_vanishingIdeal_of_isClosed hV.1).symm
  have hpt_exists : ∀ q : ↥(Ideal.primesOver mx A), ∃ v : Fin m → Ω,
      v ∈ V ∧ (∀ i, MvPolynomial.eval v (Ypoly i) = t_x i) ∧
        (q.1.comap (Ideal.Quotient.mk I)) = vanishingIdeal Ω ({v} : Set (Fin m → Ω)) := by
    intro q
    have hqprime : q.1.IsPrime := q.2.1
    haveI : q.1.IsPrime := hqprime
    have hlies : q.1.LiesOver mx := q.2.2
    haveI : q.1.LiesOver mx := hlies
    have hunder : (Ideal.under B0 q.1) = mx := by
      have h := (Ideal.LiesOver.over (P := q.1) (p := mx))
      exact h.symm
    have hqmax : q.1.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B0) (S := A) q.1 ?_
      rw [hunder]
      exact hmxmax
    haveI : q.1.IsMaximal := hqmax
    let Jq : Ideal R := q.1.comap (Ideal.Quotient.mk I)
    have hJmax : Jq.IsMaximal := by
      dsimp [Jq]
      exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective
    haveI : Jq.IsMaximal := hJmax
    obtain ⟨v, hvJ⟩ :=
      MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (k := Ω) (K := Ω) (I := Jq) ‹_›
    have hIJ : I ≤ Jq := by
      intro a ha
      change Ideal.Quotient.mk I a ∈ q.1
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact q.1.zero_mem
    have hvV : v ∈ V := by
      rw [hVeq]
      intro f hf
      have hfJ : f ∈ Jq := hIJ hf
      rw [hvJ] at hfJ
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hfJ) v (by simp)
    have hyt : ∀ i, MvPolynomial.eval v (Ypoly i) = t_x i := by
      intro i
      let g0 : B0 := MvPolynomial.X i - MvPolynomial.C (t_x i)
      have hg0mx : g0 ∈ mx := by
        change evx g0 = 0
        dsimp [g0]
        rw [map_sub]
        have hX : evx (MvPolynomial.X i) = t_x i := by
          exact MvPolynomial.eval₂Hom_X' (RingHom.id Ω) t_x i
        have hC : evx (MvPolynomial.C (t_x i)) = t_x i := by
          exact MvPolynomial.eval₂Hom_C (RingHom.id Ω) t_x (t_x i)
        rw [hX, hC, sub_self]
      have hg0A : f g0 ∈ q.1 := by
        change algebraMap B0 A g0 ∈ q.1
        exact (Ideal.mem_of_liesOver (P := q.1) (p := mx) g0).mp hg0mx
      have hg0J : (Ypoly i - MvPolynomial.C (t_x i) : R) ∈ Jq := by
        change Ideal.Quotient.mk I (Ypoly i - MvPolynomial.C (t_x i)) ∈ q.1
        have hCeq : qm (MvPolynomial.C (t_x i)) = algebraMap Ω A (t_x i) :=
          qm.commutes (t_x i)
        have hYeq : qm (Ypoly i) = y i := (hy_eq i).symm
        have hfsub : f g0 = y i - algebraMap Ω A (t_x i) := by
          dsimp [f, g0]
          rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        have hfeq : f g0 = qm (Ypoly i) - qm (MvPolynomial.C (t_x i)) := by
          rw [hfsub, hYeq, hCeq]
        have hmk : (Ideal.Quotient.mk I) (Ypoly i - MvPolynomial.C (t_x i)) =
            qm (Ypoly i) - qm (MvPolynomial.C (t_x i)) := by
          rw [map_sub]
          rfl
        rw [hmk, ← hfeq]
        exact hg0A
      rw [hvJ, MvPolynomial.mem_vanishingIdeal_iff] at hg0J
      have hzero := hg0J v (by simp)
      rw [MvPolynomial.aeval_eq_eval, map_sub] at hzero
      simp only [MvPolynomial.eval_X, MvPolynomial.eval_C] at hzero
      exact sub_eq_zero.mp hzero
    refine ⟨v, hvV, hyt, ?_⟩
    simpa [Jq] using hvJ
  let vq : ↥(Ideal.primesOver mx A) → (Fin m → Ω) := fun q => Classical.choose (hpt_exists q)
  have hvq : ∀ q, vq q ∈ V ∧ (∀ i, MvPolynomial.eval (vq q) (Ypoly i) = t_x i) ∧
      (q.1.comap (Ideal.Quotient.mk I)) = vanishingIdeal Ω ({vq q} : Set (Fin m → Ω)) :=
    fun q => Classical.choose_spec (hpt_exists q)
  let W : Finset (Fin m → Ω) :=
    Finset.univ.image (fun q : ↥(Ideal.primesOver mx A) => vq q - x)
  have hW : ∀ w ∈ W, w ≠ 0 := by
    intro w hw hzero
    rw [Finset.mem_image] at hw
    obtain ⟨q, -, rfl⟩ := hw
    have hvx : vq q = x := sub_eq_zero.mp hzero
    have hvV : vq q ∈ V := (hvq q).1
    rw [hvx] at hvV
    exact hx hvV
  obtain ⟨l, hl⟩ := v4p_exists_linearForm_ne_zero_on_finset W hW
  let row : Fin (e + 1) → Fin m → Ω := fun i j =>
    if hi : i.1 < e then C ⟨i.1, hi⟩ j else l j
  let π : (Fin m → Ω) →ₗ[Ω] (Fin (e + 1) → Ω) :=
    { toFun := fun v i => ∑ j, row i j * v j
      map_add' := by
        intro v w
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change row i j * (a * v j) = a * (row i j * v j)
        ring }
  have hYpoly_eval : ∀ (v : Fin m → Ω) (i : Fin e),
      MvPolynomial.eval v (Ypoly i) = ∑ j, C i j * v j := by
    intro v i
    dsimp [Ypoly]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hZpoly_eq : ∀ v : Fin m → Ω,
      MvPolynomial.eval v (∑ j, MvPolynomial.C (l j) * MvPolynomial.X j) =
        ∑ j, l j * v j := by
    intro v
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hpi_first : ∀ (v : Fin m → Ω) (i : Fin e),
      (π v) (Fin.castAdd 1 i) = ∑ j, C i j * v j := by
    intro v i
    change ∑ j, row (Fin.castAdd 1 i) j * v j = ∑ j, C i j * v j
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrow : row (Fin.castAdd 1 i) j = C i j := by
      simp [row]
    rw [hrow]
  have hpi_last : ∀ v : Fin m → Ω,
      (π v) (Fin.last e) = ∑ j, l j * v j := by
    intro v
    change ∑ j, row (Fin.last e) j * v j = ∑ j, l j * v j
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrow : row (Fin.last e) j = l j := by
      simp [row]
    rw [hrow]
  have hpi_x_first : ∀ i : Fin e, (π x) (Fin.castAdd 1 i) = t_x i := by
    intro i
    rw [hpi_first, ← hYpoly_eval x i]
  have hpi_x_last : (π x) (Fin.last e) = ∑ j, l j * x j := hpi_last x
  let Zpoly : R := ∑ j, MvPolynomial.C (l j) * MvPolynomial.X j
  have hZpoly_eval : ∀ v : Fin m → Ω, MvPolynomial.eval v Zpoly = ∑ j, l j * v j :=
    hZpoly_eq
  let z : A := qm Zpoly
  let B := MvPolynomial (Fin (e + 1)) Ω
  let yz : Fin (e + 1) → A := Fin.append y (fun _ : Fin 1 => z)
  let ψ : B →ₐ[Ω] A := MvPolynomial.aeval yz
  let ιB : B0 →ₐ[Ω] B := MvPolynomial.rename (fun i : Fin e => Fin.castAdd 1 i)
  have hιB_X : ∀ i : Fin e, ιB (MvPolynomial.X i) = MvPolynomial.X (Fin.castAdd 1 i) := by
    intro i
    change MvPolynomial.rename (fun i : Fin e => Fin.castAdd 1 i)
      (MvPolynomial.X i) = MvPolynomial.X (Fin.castAdd 1 i)
    rw [MvPolynomial.rename_X]
  have hιB_C : ∀ c : Ω, ιB (MvPolynomial.C c) = MvPolynomial.C c := by
    intro c
    change MvPolynomial.rename (fun i : Fin e => Fin.castAdd 1 i)
      (MvPolynomial.C c) = MvPolynomial.C c
    rw [MvPolynomial.rename_C]
  have hψ_first : ∀ i : Fin e, ψ (MvPolynomial.X (Fin.castAdd 1 i)) = y i := by
    intro i
    change MvPolynomial.aeval yz (MvPolynomial.X (Fin.castAdd 1 i)) = y i
    rw [MvPolynomial.aeval_X]
    change Fin.append y (fun _ : Fin 1 => z) (Fin.castAdd 1 i) = y i
    exact Fin.append_left y (fun _ : Fin 1 => z) i
  have hψ_last : ψ (MvPolynomial.X (Fin.last e)) = z := by
    have hlast : Fin.last e = Fin.natAdd e (0 : Fin 1) := by ext; simp
    have h := MvPolynomial.aeval_X (R := Ω) (S₁ := A) yz (Fin.last e)
    rw [h]
    dsimp [yz]
    rw [hlast, Fin.append_right]
  have hcomp : ψ.comp ιB = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    rw [hιB_X, hψ_first]
    simp [f]
  letI : Algebra B A := ψ.toRingHom.toAlgebra
  have hIntB : Algebra.IsIntegral B A := by
    refine ⟨fun a => ?_⟩
    have ha0 : f.toRingHom.IsIntegralElem a :=
      (inferInstance : Algebra.IsIntegral B0 A).isIntegral a
    have hcomp_rh : ψ.toRingHom.comp ιB.toRingHom = f.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change ψ (ιB (MvPolynomial.C c)) = f (MvPolynomial.C c)
        rw [hιB_C]
        rw [show ψ (MvPolynomial.C c) = algebraMap Ω A c from ψ.commutes c,
          show f (MvPolynomial.C c) = algebraMap Ω A c from f.commutes c]
      · intro i
        change ψ (ιB (MvPolynomial.X i)) = f (MvPolynomial.X i)
        rw [hιB_X, hψ_first]
        exact (MvPolynomial.aeval_X (R := Ω) (S₁ := A) y i).symm
    have ha0' : (ψ.toRingHom.comp ιB.toRingHom).IsIntegralElem a := by
      rw [hcomp_rh]; exact ha0
    have h := RingHom.IsIntegralElem.of_comp (f := ιB.toRingHom)
      (g := ψ.toRingHom) ha0'
    change ψ.toRingHom.IsIntegralElem a
    exact h
  haveI : Algebra.IsIntegral B A := hIntB
  let px : Fin (e + 1) → Ω := π x
  let evp : B →+* Ω := MvPolynomial.eval₂Hom (RingHom.id Ω) px
  let mp : Ideal B := RingHom.ker evp
  have hmpmax : mp.IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective evp ?_
    intro a
    refine ⟨MvPolynomial.C a, ?_⟩
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  haveI : mp.IsMaximal := hmpmax
  have hmp_prime : mp.IsPrime := hmpmax.isPrime
  have hker_not_le : ¬ (RingHom.ker ψ.toRingHom) ≤ mp := by
    intro hle
    have hbot : Ideal.under B (⊥ : Ideal A) = RingHom.ker ψ.toRingHom := by
      rw [Ideal.under_def]
      ext x
      change (algebraMap B A x = 0) ↔ (ψ.toRingHom x = 0)
      rfl
    have hle' : Ideal.under B (⊥ : Ideal A) ≤ mp := by
      rw [hbot]; exact hle
    haveI : mp.IsPrime := hmp_prime
    obtain ⟨Q, -, hQprime, hQunder⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := B) (S := A) mp ⊥ hle'
    haveI : Q.IsPrime := hQprime
    have hQmax : Q.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B) (S := A) Q ?_
      rw [hQunder]
      exact hmpmax
    have hQlies_B : Q.LiesOver mp := ⟨hQunder.symm⟩
    haveI : Q.LiesOver mp := hQlies_B
    have hQlies_B0 : Q.LiesOver mx := by
      refine ⟨?_⟩
      have hcomp2 : f.toRingHom = ψ.toRingHom.comp ιB.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change f (MvPolynomial.C c) = ψ (ιB (MvPolynomial.C c))
          rw [hιB_C]
          rw [show ψ (MvPolynomial.C c) = algebraMap Ω A c from ψ.commutes c,
            show f (MvPolynomial.C c) = algebraMap Ω A c from f.commutes c]
        · intro i
          change f (MvPolynomial.X i) = ψ (ιB (MvPolynomial.X i))
          rw [hιB_X, hψ_first]
          exact (MvPolynomial.aeval_X (R := Ω) (S₁ := A) y i)
      change mx = Q.comap f.toRingHom
      rw [hcomp2]
      change mx = (Q.comap ψ.toRingHom).comap ιB.toRingHom
      rw [show Q.comap ψ.toRingHom = mp from hQunder]
      have hev_comp : evp.comp ιB.toRingHom = evx := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change evp (ιB (MvPolynomial.C a)) = evx (MvPolynomial.C a)
          rw [hιB_C]
          exact MvPolynomial.eval₂Hom_C (RingHom.id Ω) px a
            |>.trans (MvPolynomial.eval₂Hom_C (RingHom.id Ω) t_x a).symm
        · intro i
          change evp (ιB (MvPolynomial.X i)) = evx (MvPolynomial.X i)
          rw [hιB_X]
          have hE : evp (MvPolynomial.X (Fin.castAdd 1 i)) = (π x) (Fin.castAdd 1 i) :=
            MvPolynomial.eval₂Hom_X' (RingHom.id Ω) px (Fin.castAdd 1 i)
          have hV : evx (MvPolynomial.X i) = t_x i :=
            MvPolynomial.eval₂Hom_X' (RingHom.id Ω) t_x i
          rw [hE, hV, hpi_x_first]
      have hmxcomap : mx = mp.comap ιB.toRingHom := by
        dsimp [mx, mp]
        rw [← hev_comp]
        ext x
        simp [RingHom.mem_ker]
      exact hmxcomap
    haveI : Q.LiesOver mx := hQlies_B0
    let qQ : ↥(Ideal.primesOver mx A) := ⟨Q, hQprime, hQlies_B0⟩
    have hvQ := hvq qQ
    let glast : B := MvPolynomial.X (Fin.last e) - MvPolynomial.C ((π x) (Fin.last e))
    have hglast_mp : glast ∈ mp := by
      change evp glast = 0
      dsimp [glast]
      rw [map_sub]
      have hX : evp (MvPolynomial.X (Fin.last e)) = px (Fin.last e) :=
        MvPolynomial.eval₂Hom_X' (RingHom.id Ω) px (Fin.last e)
      have hC : evp (MvPolynomial.C ((π x) (Fin.last e))) = px (Fin.last e) := by
        rw [MvPolynomial.eval₂Hom_C]; rfl
      rw [hX, hC, sub_self]
    have hglast_Q : ψ glast ∈ Q := by
      change algebraMap B A glast ∈ Q
      exact (Ideal.mem_of_liesOver (P := Q) (p := mp) glast).mp hglast_mp
    have hglast_eq : ψ glast = z - algebraMap Ω A ((π x) (Fin.last e)) := by
      dsimp [glast]
      rw [map_sub, hψ_last]
      congr 1
      exact ψ.commutes ((π x) (Fin.last e))
    have hZJ : (Zpoly - MvPolynomial.C ((π x) (Fin.last e)) : R) ∈
        Q.comap (Ideal.Quotient.mk I) := by
      change (Ideal.Quotient.mk I) (Zpoly - MvPolynomial.C ((π x) (Fin.last e))) ∈ Q
      have hmk : (Ideal.Quotient.mk I) (Zpoly - MvPolynomial.C ((π x) (Fin.last e))) =
          z - algebraMap Ω A ((π x) (Fin.last e)) := by
        rw [map_sub]
        have hZ : (Ideal.Quotient.mk I) Zpoly = z := by
          exact (congrFun (Ideal.Quotient.mkₐ_eq_mk Ω I) Zpoly).symm
        have hC : (Ideal.Quotient.mk I) (MvPolynomial.C ((π x) (Fin.last e))) =
            algebraMap Ω A ((π x) (Fin.last e)) := by
          calc
            (Ideal.Quotient.mk I) (MvPolynomial.C ((π x) (Fin.last e)))
                = qm (MvPolynomial.C ((π x) (Fin.last e))) :=
                  (congrFun (Ideal.Quotient.mkₐ_eq_mk Ω I) _).symm
            _ = algebraMap Ω A ((π x) (Fin.last e)) :=
                  qm.commutes ((π x) (Fin.last e))
        rw [hZ, hC]
      rw [hmk, ← hglast_eq]
      exact hglast_Q
    have hvanQ := hvQ.2.2
    rw [hvanQ, MvPolynomial.mem_vanishingIdeal_iff] at hZJ
    have hZeval := hZJ (vq qQ) (by simp)
    rw [MvPolynomial.aeval_eq_eval, map_sub] at hZeval
    simp only [MvPolynomial.eval_X, MvPolynomial.eval_C] at hZeval
    have hZval : MvPolynomial.eval (vq qQ) Zpoly = (π x) (Fin.last e) :=
      sub_eq_zero.mp hZeval
    have hsum_eq : ∑ j, l j * vq qQ j = ∑ j, l j * x j := by
      rw [← hZpoly_eval (vq qQ), hZval, hpi_x_last]
    have hwW : vq qQ - x ∈ W :=
      Finset.mem_image.mpr ⟨qQ, Finset.mem_univ _, rfl⟩
    have hsep := hl (vq qQ - x) hwW
    have hsumdiff : ∑ j, l j * (vq qQ - x) j =
        (∑ j, l j * vq qQ j) - (∑ j, l j * x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.sub_apply, mul_sub]
    rw [hsumdiff, hsum_eq, sub_self] at hsep
    exact hsep rfl
  have hpex : ∃ P : B, P ∈ RingHom.ker ψ.toRingHom ∧ P ∉ mp := by
    by_contra h
    push Not at h
    exact hker_not_le h
  obtain ⟨P, hPker, hPnotmp⟩ := hpex
  have hPker0 : ψ P = 0 := RingHom.mem_ker.mp hPker
  let linPoly : Fin (e + 1) → R := Fin.append Ypoly (fun _ : Fin 1 => Zpoly)
  let sub : B →ₐ[Ω] R := MvPolynomial.aeval linPoly
  have hqmsub : qm.comp sub = ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hlin : linPoly j.castSucc = Ypoly j := by
        change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.castAdd 1 j) = Ypoly j
        exact Fin.append_left Ypoly (fun _ : Fin 1 => Zpoly) j
      have hA : MvPolynomial.aeval (R := Ω) linPoly (MvPolynomial.X j.castSucc) = Ypoly j := by
        rw [MvPolynomial.aeval_X]
        exact hlin
      have hB : ψ (MvPolynomial.X j.castSucc) = y j := by
        have hcast : j.castSucc = Fin.castAdd 1 j := rfl
        rw [hcast, hψ_first]
      change qm (sub (MvPolynomial.X j.castSucc)) = ψ (MvPolynomial.X j.castSucc)
      change qm (MvPolynomial.aeval (R := Ω) linPoly (MvPolynomial.X j.castSucc)) = _
      rw [hA, hB]
      exact (hy_eq j).symm
    · have hlin : linPoly (Fin.last e) = Zpoly := by
        change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.last e) = Zpoly
        have hlast : Fin.last e = Fin.natAdd e (0 : Fin 1) := by ext; simp
        rw [hlast, Fin.append_right]
      have hA : MvPolynomial.aeval (R := Ω) linPoly (MvPolynomial.X (Fin.last e)) = Zpoly := by
        rw [MvPolynomial.aeval_X]
        exact hlin
      have hB : ψ (MvPolynomial.X (Fin.last e)) = z := hψ_last
      change qm (sub (MvPolynomial.X (Fin.last e))) = ψ (MvPolynomial.X (Fin.last e))
      change qm (MvPolynomial.aeval (R := Ω) linPoly (MvPolynomial.X (Fin.last e))) = _
      rw [hA, hB]
  have hsubP_I : sub P ∈ I := by
    have hq0 : qm (sub P) = 0 := by
      change (qm.comp sub) P = 0
      rw [hqmsub]
      exact hPker0
    have hq0mk : (Ideal.Quotient.mk I) (sub P) = 0 := by
      rw [show (Ideal.Quotient.mk I) (sub P) = qm (sub P) from
        (congrFun (Ideal.Quotient.mkₐ_eq_mk Ω I) (sub P)).symm]
      exact hq0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0mk
  have heval_sub : ∀ v : Fin m → Ω,
      MvPolynomial.eval (π v) P = MvPolynomial.eval v (sub P) := by
    intro v
    have hlin_eval : ∀ i, MvPolynomial.eval v (linPoly i) = (π v) i := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hlin : linPoly j.castSucc = Ypoly j := by
          change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.castAdd 1 j) = Ypoly j
          exact Fin.append_left Ypoly (fun _ : Fin 1 => Zpoly) j
        rw [hlin, hYpoly_eval v j]
        have hcast : j.castSucc = Fin.castAdd 1 j := rfl
        rw [hcast, hpi_first v j]
      · have hlin : linPoly (Fin.last e) = Zpoly := by
          change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.last e) = Zpoly
          have hlast : Fin.last e = Fin.natAdd e (0 : Fin 1) := by ext; simp
          rw [hlast, Fin.append_right]
        rw [hlin, hZpoly_eval v, hpi_last v]
    have hcomp_eval : MvPolynomial.aeval (R := Ω) (π v) =
        (MvPolynomial.aeval (R := Ω) v).comp sub := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      simp only [MvPolynomial.aeval_X, sub]
      rw [MvPolynomial.aeval_eq_eval]
      exact (hlin_eval i).symm
    have hmap' := congrArg (fun f : B →ₐ[Ω] Ω => f P) hcomp_eval
    rw [MvPolynomial.aeval_eq_eval] at hmap'
    simpa [sub] using hmap' 
  have hPmem : P ∈ vanishingIdeal Ω (π '' V) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨v, hvV, rfl⟩
    rw [MvPolynomial.aeval_eq_eval]
    rw [heval_sub v]
    have hsubzero : MvPolynomial.eval v (sub P) = 0 := by
      have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hsubP_I) v hvV
      rwa [MvPolynomial.aeval_eq_eval] at h
    exact hsubzero
  have hPval : MvPolynomial.eval (π x) P ≠ 0 := by
    intro h0
    apply hPnotmp
    change P ∈ RingHom.ker evp
    refine RingHom.mem_ker.mpr ?_
    change MvPolynomial.eval₂Hom (RingHom.id Ω) px P = 0
    change MvPolynomial.eval₂Hom (RingHom.id Ω) (π x) P = 0
    simpa using h0

  have hsep : π x ∉ zeroLocus Ω (vanishingIdeal Ω (π '' V)) := by
    intro hmem
    have hzero := hmem P hPmem
    rw [MvPolynomial.aeval_eq_eval] at hzero
    exact hPval hzero
  have hπ_eval : ∀ (Q : B) (v : Fin m → Ω),
      MvPolynomial.aeval (R := Ω) (π v) Q =
        MvPolynomial.aeval (R := Ω) v (sub Q) := by
    intro Q v
    have hlin_eval : ∀ i, MvPolynomial.eval v (linPoly i) = (π v) i := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hlin : linPoly j.castSucc = Ypoly j := by
          change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.castAdd 1 j) = Ypoly j
          exact Fin.append_left Ypoly (fun _ : Fin 1 => Zpoly) j
        rw [hlin, hYpoly_eval v j]
        have hcast : j.castSucc = Fin.castAdd 1 j := rfl
        rw [hcast, hpi_first v j]
      · have hlin : linPoly (Fin.last e) = Zpoly := by
          change Fin.append Ypoly (fun _ : Fin 1 => Zpoly) (Fin.last e) = Zpoly
          have hlast : Fin.last e = Fin.natAdd e (0 : Fin 1) := by ext; simp
          rw [hlast, Fin.append_right]
        rw [hlin, hZpoly_eval v, hpi_last v]
    have hcomp_eval : MvPolynomial.aeval (R := Ω) (π v) =
        (MvPolynomial.aeval (R := Ω) v).comp sub := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      simp only [MvPolynomial.aeval_X, sub]
      rw [MvPolynomial.aeval_eq_eval]
      exact (hlin_eval i).symm
    have hmap' := congrArg (fun f : B →ₐ[Ω] Ω => f Q) hcomp_eval
    rw [MvPolynomial.aeval_eq_eval] at hmap'
    simpa [sub] using hmap'
  have hkerψ : RingHom.ker ψ.toRingHom = vanishingIdeal Ω (π '' V) := by
    ext Q
    change ψ Q = 0 ↔ Q ∈ vanishingIdeal Ω (π '' V)
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hQ z hz
      obtain ⟨v, hvV, rfl⟩ := hz
      have hq0 : qm (sub Q) = ψ Q := by
        change (qm.comp sub) Q = ψ Q
        rw [hqmsub]
      have hmemI : sub Q ∈ I := by
        have hq0mk : (Ideal.Quotient.mk I) (sub Q) = 0 := by
          change qm (sub Q) = 0
          rw [hq0]
          exact hQ
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq0mk
      have hsubzero : MvPolynomial.aeval (R := Ω) v (sub Q) = 0 :=
        (MvPolynomial.mem_vanishingIdeal_iff.mp hmemI) v hvV
      rw [hπ_eval Q v]
      exact hsubzero
    · intro hQ
      have hq0 : qm (sub Q) = ψ Q := by
        change (qm.comp sub) Q = ψ Q
        rw [hqmsub]
      have hmemI : sub Q ∈ I := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro v hvV
        have h := hQ (π v) ⟨v, hvV, rfl⟩
        rw [hπ_eval Q v] at h
        exact h
      have hqm0 : qm (sub Q) = 0 := by
        change (Ideal.Quotient.mk I) (sub Q) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemI
      change ψ Q = 0
      rw [← hq0]
      exact hqm0
  have hIWprime : (vanishingIdeal Ω (π '' V)).IsPrime := by
    rw [← hkerψ]
    exact RingHom.ker_isPrime ψ.toRingHom
  haveI : (vanishingIdeal Ω (π '' V)).IsPrime := hIWprime
  have hWirr : IsIrredOver Ω Ω (zeroLocus Ω (vanishingIdeal Ω (π '' V))) := by
    refine ⟨⟨vanishingIdeal Ω (π '' V), rfl⟩, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hV.2.1
      refine ⟨π v, ?_⟩
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) (π v) ⟨v, hv, rfl⟩
    · rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (vanishingIdeal Ω (π '' V))]
      exact hIWprime
  -- Dimension control: `B/IW` embeds in `A = O(V)` and contains `B0 = Ω[y]`.
  let IW : Ideal B := vanishingIdeal Ω (π '' V)
  have hψzero : ∀ a ∈ IW, ψ a = 0 := fun a ha => by
    have hmem : a ∈ RingHom.ker ψ.toRingHom := by
      rw [hkerψ]; exact ha
    exact hmem
  let χ : (B ⧸ IW) →ₐ[Ω] A := Ideal.Quotient.liftₐ IW ψ hψzero
  have hlift : ∀ p : B, χ (Ideal.Quotient.mk IW p) = ψ p := by
    intro p
    have hc := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp IW ψ hψzero) p
    simpa [χ, Ideal.Quotient.mkₐ_eq_mk] using hc
  have hχinj : Function.Injective χ := by
    intro q1 q2 hq
    obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective q1
    obtain ⟨p2, rfl⟩ := Ideal.Quotient.mk_surjective q2
    have hq' : ψ p1 = ψ p2 := by
      rw [hlift p1, hlift p2] at hq
      exact hq
    have hψp : ψ (p1 - p2) = 0 := by
      rw [map_sub, hq', sub_self]
    have hmem : p1 - p2 ∈ IW := by
      have hker : p1 - p2 ∈ RingHom.ker ψ.toRingHom := RingHom.mem_ker.mpr hψp
      rwa [hkerψ] at hker
    have hsub : (Ideal.Quotient.mk IW p1 : B ⧸ IW) -
        Ideal.Quotient.mk IW p2 = 0 := by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact sub_eq_zero.mp hsub
  let κ : B0 →ₐ[Ω] (B ⧸ IW) := (Ideal.Quotient.mkₐ Ω IW).comp ιB
  have hκinj : Function.Injective κ := by
    intro p q hpq
    have hsub : p - q = 0 := by
      have hκsub : κ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hmk : (Ideal.Quotient.mk IW (ιB (p - q))) = 0 := by
        simpa [κ, Ideal.Quotient.mkₐ_eq_mk] using hκsub
      have hmem : ιB (p - q) ∈ IW := Ideal.Quotient.eq_zero_iff_mem.mp hmk
      have hker : ιB (p - q) ∈ RingHom.ker ψ.toRingHom := by
        rw [hkerψ]; exact hmem
      have hψ0 : ψ (ιB (p - q)) = 0 := hker
      have hf0 : f (p - q) = 0 := by
        have hc := DFunLike.congr_fun hcomp (p - q)
        change ψ (ιB (p - q)) = f (p - q) at hc
        rw [hc] at hψ0
        exact hψ0
      have hfinj : Function.Injective f :=
        algebraicIndependent_iff_injective_aeval.mp hy_ind
      exact hfinj (by simpa using hf0)
    exact sub_eq_zero.mp hsub
  have htrA : Algebra.trdeg Ω A = (e : Cardinal) := by
    have h := (ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e).mp hdimA
    simpa using h
  have htrB0 : Algebra.trdeg Ω B0 = (e : Cardinal) := by
    have h := MvPolynomial.trdeg_of_isDomain (S := Ω) (ι := Fin e)
    simpa [B0] using h
  have htrQ_le : Algebra.trdeg Ω (B ⧸ IW) ≤ (e : Cardinal) := by
    refine (trdeg_le_of_injective (R := Ω) χ hχinj).trans_eq ?_
    exact htrA
  have htrQ_ge : (e : Cardinal) ≤ Algebra.trdeg Ω (B ⧸ IW) := by
    have h := trdeg_le_of_injective (R := Ω) κ hκinj
    rwa [htrB0] at h
  have htrQ : Algebra.trdeg Ω (B ⧸ IW) = (e : Cardinal) :=
    le_antisymm htrQ_le htrQ_ge
  have hdimQ : ringKrullDim (B ⧸ IW) = (e : WithBot ℕ∞) :=
    (ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := B ⧸ IW) e).mpr htrQ
  have hdimW : dim (zeroLocus Ω (vanishingIdeal Ω (π '' V))) = e := by
    unfold dim
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus IW]
    exact hdimQ
  refine ⟨π, ?_, ?_, ?_⟩
  · simpa [V] using hWirr
  · simpa [V] using hdimW
  · simpa [V] using hsep


/-- V4 helper (sorried, dimension fact): dimension `m` forces the whole space. -/
private lemma v4_full {C : Set (Fin m → Ω)} (hC : IsIrredOver Ω Ω C)
    (hdim : (m : WithBot ℕ∞) ≤ dim C) (y : Fin m → Ω) : y ∈ C := by
  classical
  let R := MvPolynomial (Fin m) Ω
  let p : Ideal R := vanishingIdeal Ω C
  have hp : p.IsPrime := hC.2.2
  have hCeq : C = zeroLocus Ω p := by
    apply Set.Subset.antisymm
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le (k := Ω) C
    · obtain ⟨J, hJ⟩ := hC.1
      rw [hJ]
      apply MvPolynomial.zeroLocus_anti_mono
      dsimp [p]
      rw [hJ]
      exact MvPolynomial.le_vanishingIdeal_zeroLocus J
  by_contra hyC
  have hpne : p ≠ ⊥ := by
    intro hpbot
    apply hyC
    rw [hCeq, hpbot, MvPolynomial.zeroLocus_bot]
    trivial
  have hheight_ne : p.height ≠ 0 := by
    intro h0
    exact hpne ((Ideal.height_eq_zero_iff_eq_bot).mp h0)
  have hheight_ge : (1 : ℕ∞) ≤ p.height := ENat.one_le_iff_ne_zero.mpr hheight_ne
  have hdimC : dim C = ringKrullDim (R ⧸ p) := rfl
  have hdimR : ringKrullDim R = (m : WithBot ℕ∞) := by
    dsimp [R]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := Ω) (ι := Fin m),
      ringKrullDim_eq_zero_of_field Ω]
    simp
  have hdim_le : ringKrullDim (R ⧸ p) ≤ (m : WithBot ℕ∞) := by
    calc ringKrullDim (R ⧸ p) ≤ ringKrullDim R := ringKrullDim_quotient_le p
      _ = (m : WithBot ℕ∞) := hdimR
  have hdim_eq : ringKrullDim (R ⧸ p) = (m : WithBot ℕ∞) := by
    apply le_antisymm hdim_le
    simpa [hdimC] using hdim
  have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := Ω) (A := R) p
  rw [hdim_eq, hdimR] at hcat
  have hle : (1 : WithBot ℕ∞) + (m : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := by
    calc (1 : WithBot ℕ∞) + (m : WithBot ℕ∞)
        ≤ (p.height : WithBot ℕ∞) + (m : WithBot ℕ∞) := by
          gcongr
          exact_mod_cast hheight_ge
      _ = (m : WithBot ℕ∞) := hcat
  have hnorm : (1 : WithBot ℕ∞) + (m : WithBot ℕ∞) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    norm_num [Nat.cast_add, add_comm]
  rw [hnorm] at hle
  have hlt : ((m : ℕ) : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self m
  exact not_lt_of_ge hle hlt

/-- V4 helper: pull a polynomial back along a linear map, without increasing total degree. -/
private lemma v4_pullback {k : ℕ} (π : (Fin m → Ω) →ₗ[Ω] (Fin k → Ω))
    (f : MvPolynomial (Fin k) Ω) :
    ∃ g : MvPolynomial (Fin m) Ω, (∀ y : Fin m → Ω, eval y g = eval (π y) f) ∧
      g.totalDegree ≤ f.totalDegree := by
  classical
  let L : Fin k → MvPolynomial (Fin m) Ω := fun j =>
    ∑ i, C (π (fun t => if i = t then 1 else 0) j) * X i
  have hL : ∀ y : Fin m → Ω, ∀ j, eval y (L j) = π y j := by
    intro y j
    simp [L, LinearMap.pi_apply_eq_sum_univ π y, Finset.sum_apply, mul_comm]
  have hLdeg : ∀ j, (L j).totalDegree ≤ 1 := by
    intro j
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]
  refine ⟨aeval L f, ?_, v4_totalDegree_aeval_le L hLdeg f⟩
  intro y
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; rw [hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, hp, hL, eval_X]

/-- V4 helper: the component step. -/
private lemma v4_component {C : Set (Fin m → Ω)} (hC : IsIrredOver Ω Ω C) {x : Fin m → Ω}
    (hx : x ∉ C) :
    ∃ g : MvPolynomial (Fin m) Ω, (∀ y ∈ C, eval y g = 0) ∧ eval x g ≠ 0 ∧
      (g.totalDegree : ℕ∞) ≤ degIrr C := by
  classical
  obtain ⟨e, he⟩ := v4_dim_nat hC
  rcases lt_trichotomy (e + 1) m with h | h | h
  · obtain ⟨π, hWirr, hWdim, hpx⟩ := v4_proj hC he h x hx
    have hdeg : degIrr (zeroLocus Ω (vanishingIdeal Ω (π '' C))) ≤ degIrr C := by
      have hdimeq : dim (zeroLocus Ω (vanishingIdeal Ω ((π.toAffineMap) '' C))) = dim C := by
        rw [LinearMap.coe_toAffineMap, hWdim, he]
      have := degIrr_closure_image_le_of_dim_eq hC π.toAffineMap hdimeq
      rw [LinearMap.coe_toAffineMap] at this
      exact this
    obtain ⟨f, hfW, hfx, hfdeg⟩ := v4_hyper hWirr (n := e + 1) (by rw [hWdim]; norm_cast) hpx
    obtain ⟨g, hg_eval, hgdeg⟩ := v4_pullback π f
    refine ⟨g, ?_, ?_, ?_⟩
    · intro y hy
      rw [hg_eval]
      exact hfW _ ((zeroLocus_vanishingIdeal_le (π '' C)) (Set.mem_image_of_mem π hy))
    · rw [hg_eval]
      exact hfx
    · calc (g.totalDegree : ℕ∞) ≤ (f.totalDegree : ℕ∞) := by exact_mod_cast hgdeg
        _ ≤ degIrr (zeroLocus Ω (vanishingIdeal Ω (π '' C))) := hfdeg
        _ ≤ degIrr C := hdeg
  · obtain ⟨f, hfC, hfx, hfdeg⟩ := v4_hyper hC (n := m) (by rw [he]; exact_mod_cast h) hx
    exact ⟨f, fun y hy => hfC y hy, hfx, hfdeg⟩
  · exact absurd (v4_full hC (by rw [he]; exact_mod_cast (show m ≤ e by omega)) x) hx

/-- V4 helper: copy of `deg_eq_sum_toFinset`. -/
private lemma v4_deg_eq {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) :
    deg Z = ∑ C ∈ ((components_finite hZ).1.toFinset), degIrr C := by
  classical
  have hcomp := (components_finite hZ).1
  have hf : (components Z ∩ Function.support (fun C : Set (Fin m → Ω) => degIrr C)).Finite :=
    hcomp.subset Set.inter_subset_left
  unfold deg
  rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => degIrr C) (hf := hf)]
  have hfinset_eq : hf.toFinset = hcomp.toFinset := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support]
    constructor
    · intro h; exact h.1
    · intro h
      exact ⟨h, by
        have hpos := (one_le_degIrr (h.2.1)).1
        exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) hpos)⟩
  rw [hfinset_eq]

/-- V4 helper: separation of a point from a closed set by a polynomial of degree at most
`deg Z`. -/
private lemma v4_sep {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) {x : Fin m → Ω}
    (hx : x ∉ Z) :
    ∃ f ∈ vanishingIdeal Ω Z, (f.totalDegree : ℕ∞) ≤ deg Z ∧ eval x f ≠ 0 := by
  classical
  have hcomp := (components_finite hZ).1
  have hcov := (components_finite hZ).2
  choose! g hg using fun C (hC : C ∈ components Z) =>
    v4_component hC.2.1 (fun hxC => hx (hC.1 hxC))
  refine ⟨∏ C ∈ hcomp.toFinset, g C, ?_, ?_, ?_⟩
  · rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [map_prod]
    rw [hcov] at hy
    obtain ⟨C, hCc, hyC⟩ := Set.mem_sUnion.mp hy
    exact Finset.prod_eq_zero ((hcomp.mem_toFinset).mpr hCc) ((hg C hCc).1 y hyC)
  · rw [v4_deg_eq hZ]
    calc ((∏ C ∈ hcomp.toFinset, g C).totalDegree : ℕ∞)
        ≤ ((∑ C ∈ hcomp.toFinset, (g C).totalDegree : ℕ) : ℕ∞) := by
          exact_mod_cast v4_totalDegree_prod_le hcomp.toFinset g
      _ = ∑ C ∈ hcomp.toFinset, (((g C).totalDegree : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ∑ C ∈ hcomp.toFinset, degIrr C := Finset.sum_le_sum fun C hC =>
          (hg C ((hcomp.mem_toFinset).mp hC)).2.2
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun C hC => (hg C ((hcomp.mem_toFinset).mp hC)).2.1

/-- V4. `Z` is cut out by polynomials of degree at most `deg Z` (Heintz 1983, Prop. 3). -/
theorem eq_zeroLocus_deg_le {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) (hfin : deg Z ≠ ⊤) :
    Z = zeroLocus Ω (Ideal.span {f ∈ vanishingIdeal Ω Z | (f.totalDegree : ℕ∞) ≤ deg Z}) := by
  classical
  apply Set.Subset.antisymm
  · intro y hy
    rw [mem_zeroLocus_iff]
    intro p hp
    have hle : Ideal.span {f ∈ vanishingIdeal Ω Z | (f.totalDegree : ℕ∞) ≤ deg Z} ≤
        vanishingIdeal Ω Z :=
      Ideal.span_le.mpr fun f hf => hf.1
    have := (mem_vanishingIdeal_iff.mp (hle hp)) y hy
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  · intro y hy
    by_contra hyZ
    obtain ⟨f, hfI, hfdeg, hfy⟩ := v4_sep hZ hyZ
    apply hfy
    have := (mem_zeroLocus_iff.mp hy) f (Ideal.subset_span ⟨hfI, hfdeg⟩)
    simpa [MvPolynomial.coe_aeval_eq_eval] using this


/-! ### V5, V8. Lemma `lem:degree` -/

private lemma v5a_zeroLocus_radical_eq (I : Ideal (MvPolynomial (Fin m) Ω)) :
    zeroLocus Ω I.radical = zeroLocus Ω I := by
  apply Set.Subset.antisymm
  · exact zeroLocus_anti_mono (k := Ω) (Ideal.le_radical)
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    rw [Ideal.mem_radical_iff] at hp
    obtain ⟨n, hn⟩ := hp
    have hxn : (MvPolynomial.aeval x p) ^ n = 0 := by
      rw [← map_pow]
      exact hx _ hn
    exact eq_zero_of_pow_eq_zero hxn

private lemma v5a_closed_eq_zeroLocus_vanishing (A : Set (Fin m → Ω))
    (hA : IsClosedOver Ω Ω A) : A = zeroLocus Ω (vanishingIdeal Ω A) := by
  obtain ⟨J, rfl⟩ := hA
  have hrad : vanishingIdeal Ω (zeroLocus Ω J) = J.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
  rw [hrad]
  exact (v5a_zeroLocus_radical_eq J).symm

private lemma v5a_components_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    components V = {V} := by
  ext C
  constructor
  · intro hC
    rw [Set.mem_singleton_iff]
    exact (hC.2.2 V hC.1 subset_rfl hV).symm
  · intro hC
    rw [Set.mem_singleton_iff] at hC
    subst C
    refine ⟨subset_rfl, hV, ?_⟩
    intro C' hVC' hC'V hC'irred
    exact Set.Subset.antisymm hC'V hVC'

private lemma v5a_deg_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    deg V = degIrr V := by
  unfold deg
  rw [v5a_components_of_irred hV]
  exact finsum_mem_singleton

private lemma v5a_exists_component_ge {Y C : Set (Fin m → Ω)}
    (hY : IsClosedOver Ω Ω Y) (hC : IsIrredOver Ω Ω C) (hCY : C ⊆ Y) :
    ∃ C0 ∈ components Y, C ⊆ C0 := by
  classical
  by_contra h
  push_neg at h
  have hcomp := (components_finite hY).1
  let T : Finset (Set (Fin m → Ω)) := hcomp.toFinset
  have hnotle : ∀ C0 ∈ T, ¬ vanishingIdeal Ω C0 ≤ vanishingIdeal Ω C := by
    intro C0 hC0 hle
    have hC0comp : C0 ∈ components Y := by
      simpa [T] using hC0
    have hCeq := v5a_closed_eq_zeroLocus_vanishing C hC.1
    have hC0eq := v5a_closed_eq_zeroLocus_vanishing C0 hC0comp.2.1.1
    apply h C0 hC0comp
    rw [hCeq, hC0eq]
    exact zeroLocus_anti_mono (k := Ω) hle
  have hex : ∀ C0 : Set (Fin m → Ω),
      ∃ f : MvPolynomial (Fin m) Ω, C0 ∈ T →
        f ∈ vanishingIdeal Ω C0 ∧ f ∉ vanishingIdeal Ω C := by
    intro C0
    by_cases hC0 : C0 ∈ T
    · obtain ⟨f, hf1, hf2⟩ := Set.not_subset.mp (hnotle C0 hC0)
      exact ⟨f, fun _ => ⟨hf1, hf2⟩⟩
    · exact ⟨0, fun hh => absurd hh hC0⟩
  choose g hg using hex
  let P : MvPolynomial (Fin m) Ω := ∏ C0 ∈ T, g C0
  have hPY : P ∈ vanishingIdeal Ω Y := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [show P = ∏ C0 ∈ T, g C0 from rfl]
    have hx' := (components_finite hY).2 ▸ hx
    rcases Set.mem_sUnion.mp hx' with ⟨C0, hC0comp, hxC0⟩
    have hC0T : C0 ∈ T := by
      simpa [T] using hcomp.mem_toFinset.mpr hC0comp
    have hvg : MvPolynomial.aeval x (g C0) = 0 :=
      (MvPolynomial.mem_vanishingIdeal_iff.mp (hg C0 hC0T).1) x hxC0
    calc MvPolynomial.aeval x P = ∏ C0 ∈ T, MvPolynomial.aeval x (g C0) := by
          rw [map_prod]
      _ = 0 := Finset.prod_eq_zero hC0T hvg
  have hPC : P ∈ vanishingIdeal Ω C := (vanishingIdeal_anti_mono (k := Ω) hCY) hPY
  have hprime : (vanishingIdeal Ω C).IsPrime := hC.2.2
  obtain ⟨C0, hC0T, hgC⟩ := (hprime.prod_mem_iff (s := T) (x := g)
    (p := vanishingIdeal Ω C)).mp hPC
  exact (hg C0 hC0T).2 hgC

private noncomputable def v5aWeight (D : ℕ) (C : Set (Fin m → Ω)) : ℕ∞ :=
  (D : ℕ∞) ^ ENat.toNat (WithBot.unbotD (0 : ℕ∞) (dim C))

private noncomputable def v5aDelta (D : ℕ) (Y : Set (Fin m → Ω)) : ℕ∞ :=
  ∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ components Y), v5aWeight D C * degIrr C

private lemma v5a_dim_eq_nat_of_isIrred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    ∃ e : ℕ, dim V = e := by
  haveI : (vanishingIdeal Ω V).IsPrime := hV.2.2
  let A := MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω V
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  let e : ℕ := (Algebra.trdeg Ω A).toNat
  have hcard : Algebra.trdeg Ω A = (e : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 e hfin).mp rfl
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e]
  exact hcard

private lemma v5a_weight_of_dim {D e : ℕ} {C : Set (Fin m → Ω)}
    (h : dim C = (e : WithBot ℕ∞)) :
    v5aWeight D C = (D : ℕ∞) ^ e := by
  unfold v5aWeight
  rw [h]
  simp

private lemma v5a_term_ne_zero {D : ℕ} (hD : 1 ≤ D) {Y : Set (Fin m → Ω)}
    {C : Set (Fin m → Ω)} (hC : C ∈ components Y) :
    v5aWeight D C * degIrr C ≠ 0 := by
  have hdeg : degIrr C ≠ 0 := by
    have h := (one_le_degIrr hC.2.1).1
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) h)
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hpow : (D : ℕ∞) ^ ENat.toNat (WithBot.unbotD (0 : ℕ∞) (dim C)) ≠ 0 := by
    have hnat : 0 < D ^ ENat.toNat (WithBot.unbotD (0 : ℕ∞) (dim C)) := pow_pos hDpos _
    rw [show (D : ℕ∞) ^ ENat.toNat (WithBot.unbotD (0 : ℕ∞) (dim C)) =
        ((D ^ ENat.toNat (WithBot.unbotD (0 : ℕ∞) (dim C)) : ℕ) : ℕ∞) by simp]
    exact_mod_cast Nat.ne_of_gt hnat
  exact mul_ne_zero hpow hdeg

private lemma v5a_delta_eq_sum_toFinset (D : ℕ) (hD : 1 ≤ D) {Y : Set (Fin m → Ω)}
    (hY : IsClosedOver Ω Ω Y) :
    v5aDelta D Y = ∑ C ∈ (components_finite hY).1.toFinset, v5aWeight D C * degIrr C := by
  unfold v5aDelta
  have hcomp := (components_finite hY).1
  have hf : (components Y ∩ Function.support (fun C : Set (Fin m → Ω) => v5aWeight D C * degIrr C)).Finite :=
    hcomp.subset Set.inter_subset_left
  rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => v5aWeight D C * degIrr C) (hf := hf)]
  have hfinset_eq : hf.toFinset = hcomp.toFinset := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support]
    constructor
    · intro h; exact h.1
    · intro h
      exact ⟨h, v5a_term_ne_zero hD h⟩
  rw [hfinset_eq]

private lemma v5a_isClosedOver_inter {C : Set (Fin m → Ω)} (hC : IsClosedOver Ω Ω C)
    (f : MvPolynomial (Fin m) Ω) :
    IsClosedOver Ω Ω (C ∩ zeroLocus Ω (Ideal.span {f})) := by
  obtain ⟨I, rfl⟩ := hC
  refine ⟨I ⊔ Ideal.span {f}, ?_⟩
  ext x
  rw [Set.mem_inter_iff, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun a ha => h a (Ideal.mem_sup_left ha),
      fun b hb => h b (Ideal.mem_sup_right hb)⟩

private lemma v5a_sum_degIrr_toFinset {Y : Set (Fin m → Ω)} (hY : IsClosedOver Ω Ω Y) :
    ∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ components Y), degIrr C =
      ∑ C ∈ (components_finite hY).1.toFinset, degIrr C := by
  classical
  have hcomp := (components_finite hY).1
  have hf : (components Y ∩ Function.support (fun C : Set (Fin m → Ω) => degIrr C)).Finite :=
    hcomp.subset Set.inter_subset_left
  rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => degIrr C) (hf := hf)]
  have hfinset_eq : hf.toFinset = hcomp.toFinset := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support]
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, ?_⟩
      have hpos := (one_le_degIrr h.2.1).1
      exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) hpos)
  rw [hfinset_eq]

private lemma v5a_delta_irred_step {D : ℕ} (hD : 1 ≤ D) {C : Set (Fin m → Ω)}
    (hC : IsIrredOver Ω Ω C) {f : MvPolynomial (Fin m) Ω} (hfdeg : f.totalDegree ≤ D) :
    v5aDelta D (C ∩ zeroLocus Ω (Ideal.span {f})) ≤ v5aWeight D C * degIrr C := by
  classical
  let Zf : Set (Fin m → Ω) := zeroLocus Ω (Ideal.span {f})
  by_cases hvan : ∀ x ∈ C, MvPolynomial.eval x f = 0
  · have hCe : C ∩ Zf = C := by
      apply Set.Subset.antisymm Set.inter_subset_left
      intro x hx
      refine ⟨hx, ?_⟩
      change x ∈ zeroLocus Ω (Ideal.span {f})
      rw [MvPolynomial.zeroLocus_span]
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      exact hvan x hx
    rw [show C ∩ Zf = C from hCe]
    unfold v5aDelta
    rw [v5a_components_of_irred hC]
    simp
  · push_neg at hvan
    obtain ⟨e, he⟩ := v5a_dim_eq_nat_of_isIrred hC
    obtain ⟨hdimE, hsum⟩ := components_inter_hypersurface hC f hvan he
    let Y := C ∩ Zf
    have hY : IsClosedOver Ω Ω Y := v5a_isClosedOver_inter hC.1 f
    let T := (components_finite hY).1.toFinset
    have hdelta : v5aDelta D Y = ∑ E ∈ T, v5aWeight D E * degIrr E :=
      v5a_delta_eq_sum_toFinset D hD hY
    rw [hdelta]
    by_cases hT : T.Nonempty
    · obtain ⟨E0, hE0T⟩ := hT
      have hE0comp : E0 ∈ components Y := by simpa [T] using hE0T
      have hdimE0 := hdimE E0 hE0comp
      obtain ⟨k0, hk0⟩ := v5a_dim_eq_nat_of_isIrred hE0comp.2.1
      have hk0eq : k0 + 1 = e := by
        have h := hdimE0
        rw [hk0] at h
        exact_mod_cast h
      have he1 : 1 ≤ e := by omega
      have hdimAll : ∀ E ∈ T, v5aWeight D E = (D : ℕ∞) ^ (e - 1) := by
        intro E hET
        have hEcomp : E ∈ components Y := by simpa [T] using hET
        obtain ⟨k, hk⟩ := v5a_dim_eq_nat_of_isIrred hEcomp.2.1
        have hk1 : k + 1 = e := by
          have h := hdimE E hEcomp
          rw [hk] at h
          exact_mod_cast h
        have hkeq : k = e - 1 := by omega
        rw [v5a_weight_of_dim hk, hkeq]
      calc ∑ E ∈ T, v5aWeight D E * degIrr E
          = ∑ E ∈ T, (D : ℕ∞) ^ (e - 1) * degIrr E := by
            refine Finset.sum_congr rfl fun E hE => ?_
            rw [hdimAll E hE]
        _ = (D : ℕ∞) ^ (e - 1) * ∑ E ∈ T, degIrr E := by
            rw [Finset.mul_sum]
        _ = (D : ℕ∞) ^ (e - 1) *
              ∑ᶠ (E : Set (Fin m → Ω)) (_ : E ∈ components Y), degIrr E := by
            rw [v5a_sum_degIrr_toFinset hY]
        _ ≤ (D : ℕ∞) ^ (e - 1) * ((f.totalDegree : ℕ∞) * degIrr C) := by
            gcongr
        _ ≤ (D : ℕ∞) ^ (e - 1) * ((D : ℕ∞) * degIrr C) := by
            gcongr
        _ = v5aWeight D C * degIrr C := by
            rw [v5a_weight_of_dim he]
            have hpow : (e - 1) + 1 = e := by omega
            rw [← mul_assoc, ← pow_succ, hpow]
    · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      rw [hTempty, Finset.sum_empty]
      simp
private lemma v5a_delta_step {D : ℕ} (hD : 1 ≤ D) {Y : Set (Fin m → Ω)}
    (hY : IsClosedOver Ω Ω Y) {f : MvPolynomial (Fin m) Ω} (hfdeg : f.totalDegree ≤ D) :
    v5aDelta D (Y ∩ zeroLocus Ω (Ideal.span {f})) ≤ v5aDelta D Y := by
  classical
  let Zf : Set (Fin m → Ω) := zeroLocus Ω (Ideal.span {f})
  let Z : Set (Fin m → Ω) := Y ∩ Zf
  have hZ : IsClosedOver Ω Ω Z := v5a_isClosedOver_inter hY f
  let T : Finset (Set (Fin m → Ω)) := (components_finite hY).1.toFinset
  let S : Finset (Set (Fin m → Ω)) := (components_finite hZ).1.toFinset
  have hdeltaZ := v5a_delta_eq_sum_toFinset D hD hZ
  have hdeltaY := v5a_delta_eq_sum_toFinset D hD hY
  have hex : ∀ E : Set (Fin m → Ω), ∃ C : Set (Fin m → Ω),
      E ∈ S → C ∈ components Y ∧ E ⊆ C := by
    intro E
    by_cases hE : E ∈ S
    · have hEcomp : E ∈ components Z := by simpa [S] using hE
      have hEZ : E ⊆ Y := hEcomp.1.trans Set.inter_subset_left
      obtain ⟨C, hC, hsub⟩ := v5a_exists_component_ge hY hEcomp.2.1 hEZ
      exact ⟨C, fun _ => ⟨hC, hsub⟩⟩
    · exact ⟨E, fun h => absurd h hE⟩
  choose c hc using hex
  have hcT : ∀ E ∈ S, c E ∈ T := by
    intro E hE
    have hcomp := (hc E hE).1
    simpa [T] using ((components_finite hY).1.mem_toFinset).mpr hcomp
  have hEc : ∀ E ∈ S, E ∈ components (c E ∩ Zf) := by
    intro E hE
    have hEcomp : E ∈ components Z := by simpa [S] using hE
    have hcE := hc E hE
    refine ⟨?_, hEcomp.2.1, ?_⟩
    · intro x hx
      refine ⟨hcE.2 hx, hEcomp.1 hx |>.2⟩
    · intro F hEF hFsub hFirr
      have hFY : F ⊆ Y := hFsub.trans fun x hx => (hcE.1).1 hx.1
      have hFZ : F ⊆ Z := fun x hx => ⟨hFY hx, hFsub hx |>.2⟩
      exact hEcomp.2.2 F hEF hFZ hFirr
  have hterm_le : ∀ E ∈ S, v5aWeight D E * degIrr E ≤ v5aDelta D (c E ∩ Zf) := by
    intro E hE
    have hYint : IsClosedOver Ω Ω (c E ∩ Zf) :=
      v5a_isClosedOver_inter (hc E hE).1.2.1.1 f
    rw [v5a_delta_eq_sum_toFinset D hD hYint]
    let TC : Finset (Set (Fin m → Ω)) := (components_finite hYint).1.toFinset
    have hmemTC : E ∈ TC := by
      have hmem : E ∈ components (c E ∩ Zf) := hEc E hE
      simpa [TC] using ((components_finite hYint).1.mem_toFinset).mpr hmem
    exact Finset.single_le_sum (f := fun F => v5aWeight D F * degIrr F)
      (fun F _ => zero_le) hmemTC
  have hS_le : ∑ E ∈ S, v5aWeight D E * degIrr E ≤
      ∑ C ∈ T, v5aDelta D (C ∩ Zf) := by
    have hmap := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := c) hcT
      (fun E => v5aWeight D E * degIrr E)
    rw [← hmap]
    refine Finset.sum_le_sum fun C hC => ?_
    have hCcomp : C ∈ components Y := by
      simpa [T] using hC
    have hYintC : IsClosedOver Ω Ω (C ∩ Zf) :=
      v5a_isClosedOver_inter hCcomp.2.1.1 f
    let TC : Finset (Set (Fin m → Ω)) := (components_finite hYintC).1.toFinset
    have hsub : S.filter (fun E => c E = C) ⊆ TC := by
      intro E hE
      rw [Finset.mem_filter] at hE
      have hEcE : E ∈ components (c E ∩ Zf) := hEc E hE.1
      rw [hE.2] at hEcE
      simpa [TC] using ((components_finite hYintC).1.mem_toFinset).mpr hEcE
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun F _ _ => (zero_le : (0 : ℕ∞) ≤ v5aWeight D F * degIrr F))
    calc ∑ E ∈ S.filter (fun E => c E = C), v5aWeight D E * degIrr E
        ≤ ∑ F ∈ TC, v5aWeight D F * degIrr F := hle
      _ = v5aDelta D (C ∩ Zf) :=
          (v5a_delta_eq_sum_toFinset D hD hYintC).symm
  rw [hdeltaZ]
  calc ∑ E ∈ S, v5aWeight D E * degIrr E
      ≤ ∑ C ∈ T, v5aDelta D (C ∩ Zf) := hS_le
    _ ≤ ∑ C ∈ T, v5aWeight D C * degIrr C := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCcomp : C ∈ components Y := by simpa [T] using hC
        exact v5a_delta_irred_step hD hCcomp.2.1 hfdeg
    _ = v5aDelta D Y := hdeltaY.symm
private lemma v5a_deg_le_delta (D : ℕ) (hD : 1 ≤ D) {Y : Set (Fin m → Ω)}
    (hY : IsClosedOver Ω Ω Y) :
    deg Y ≤ v5aDelta D Y := by
  classical
  rw [v5a_delta_eq_sum_toFinset D hD hY]
  unfold deg
  rw [v5a_sum_degIrr_toFinset hY]
  refine Finset.sum_le_sum fun C hC => ?_
  have hCcomp : C ∈ components Y := by
    simpa using ((components_finite hY).1.mem_toFinset).mp hC
  obtain ⟨e, he⟩ := v5a_dim_eq_nat_of_isIrred hCcomp.2.1
  have hpow : (1 : ℕ∞) ≤ v5aWeight D C := by
    rw [v5a_weight_of_dim he]
    have hnat : 1 ≤ D ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e (by omega : D ≠ 0))
    have hcast : ((1 : ℕ) : ℕ∞) ≤ ((D ^ e : ℕ) : ℕ∞) := by exact_mod_cast hnat
    simpa using hcast
  calc degIrr C = 1 * degIrr C := (one_mul _).symm
    _ ≤ v5aWeight D C * degIrr C := by gcongr

private lemma v5a_vanishingIdeal_univ :
    vanishingIdeal Ω (Set.univ : Set (Fin m → Ω)) = ⊥ := by
  apply le_antisymm
  · intro p hp
    rw [Ideal.mem_bot]
    by_contra hpne
    have hfun : ∀ x : Fin m → Ω, MvPolynomial.eval x p = MvPolynomial.eval x 0 := by
      intro x
      have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) x trivial
      simpa [MvPolynomial.aeval_def] using h
    exact hpne (MvPolynomial.funext hfun)
  · exact bot_le

private lemma v5a_dim_univ :
    dim (Set.univ : Set (Fin m → Ω)) = (m : WithBot ℕ∞) := by
  unfold dim
  rw [v5a_vanishingIdeal_univ]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (R := MvPolynomial (Fin m) Ω))]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  rw [ringKrullDim_eq_zero_of_field Ω]
  simp

private lemma v5a_univ_isIrred :
    IsIrredOver Ω Ω (Set.univ : Set (Fin m → Ω)) := by
  refine ⟨⟨⊥, by simp⟩, ⟨fun _ => 0, trivial⟩, ?_⟩
  rw [v5a_vanishingIdeal_univ]
  infer_instance

private lemma v5a_degIrr_univ :
    degIrr (Set.univ : Set (Fin m → Ω)) = 1 := by
  have hIrr : IsIrredOver Ω Ω (Set.univ : Set (Fin m → Ω)) := v5a_univ_isIrred
  have hdeg : deg (Set.univ : Set (Fin m → Ω)) = 1 := by
    have h := deg_affineSubspace (Ω := Ω) (m := m) (⊤ : AffineSubspace Ω (Fin m → Ω)) (by simp)
    simpa using h
  rw [← v5a_deg_of_irred hIrr]
  exact hdeg

private lemma v5a_delta_univ (D : ℕ) :
    v5aDelta D (Set.univ : Set (Fin m → Ω)) = (D : ℕ∞) ^ m := by
  unfold v5aDelta
  rw [v5a_components_of_irred v5a_univ_isIrred]
  simp [v5aWeight, v5a_dim_univ, v5a_degIrr_univ]

private lemma v5a_zeroLocus_union (a : MvPolynomial (Fin m) Ω)
    (T : Finset (MvPolynomial (Fin m) Ω)) :
    zeroLocus Ω (Ideal.span ((T : Set (MvPolynomial (Fin m) Ω)) ∪ {a})) =
      zeroLocus Ω (Ideal.span (T : Set (MvPolynomial (Fin m) Ω))) ∩
        zeroLocus Ω (Ideal.span {a}) := by
  ext x
  simp only [Set.mem_inter_iff]
  rw [MvPolynomial.zeroLocus_span, MvPolynomial.zeroLocus_span, MvPolynomial.zeroLocus_span]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp
      exact h p (Or.inl hp)
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst p
      exact h a (Or.inr rfl)
  · rintro ⟨hT, ha⟩ p hp
    rcases hp with hp | hp
    · exact hT p hp
    · rw [Set.mem_singleton_iff] at hp
      subst p
      exact ha a rfl

/-- V5a. If `Z` is cut out by polynomials of degree at most `D ≥ 1`, then `deg Z ≤ D^m`. -/
theorem deg_le_pow {Z : Set (Fin m → Ω)} {D : ℕ} (hD : 1 ≤ D) (S : Set (MvPolynomial (Fin m) Ω))
    (hS : ∀ f ∈ S, f.totalDegree ≤ D) (hZ : Z = zeroLocus Ω (Ideal.span S)) :
    deg Z ≤ (D ^ m : ℕ) := by
  classical
  haveI : IsNoetherianRing (MvPolynomial (Fin m) Ω) := MvPolynomial.isNoetherianRing
  obtain ⟨T, hTS, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (s := S)).mp
      (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  let Y : Finset (MvPolynomial (Fin m) Ω) → Set (Fin m → Ω) := fun T =>
    zeroLocus Ω (Ideal.span (T : Set (MvPolynomial (Fin m) Ω)))
  have hYclosed : ∀ T, IsClosedOver Ω Ω (Y T) := fun T =>
    ⟨Ideal.span (T : Set (MvPolynomial (Fin m) Ω)), rfl⟩
  have hTdeg : ∀ f ∈ T, f.totalDegree ≤ D := fun f hf => hS f (hTS hf)
  have hind : ∀ T : Finset (MvPolynomial (Fin m) Ω),
      (∀ f ∈ T, f.totalDegree ≤ D) → v5aDelta D (Y T) ≤ ((D ^ m : ℕ) : ℕ∞) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have hYempty : Y ∅ = Set.univ := by
        dsimp [Y]
        rw [show ((∅ : Finset (MvPolynomial (Fin m) Ω)) : Set (MvPolynomial (Fin m) Ω)) =
          (∅ : Set (MvPolynomial (Fin m) Ω)) by simp, MvPolynomial.zeroLocus_span]
        ext x
        simp
      rw [hYempty, v5a_delta_univ D]
      simp
    | insert a T ha ih =>
      intro hdeg
      have hdegT : ∀ f ∈ T, f.totalDegree ≤ D := fun f hf =>
        hdeg f (Finset.mem_insert_of_mem hf)
      have hdegA : a.totalDegree ≤ D := hdeg a (Finset.mem_insert_self a T)
      have heq : Y (insert a T) =
          Y T ∩ zeroLocus Ω (Ideal.span {a}) := by
        dsimp [Y]
        rw [show (((insert a T : Finset (MvPolynomial (Fin m) Ω)) : Set (MvPolynomial (Fin m) Ω))) =
          ((T : Set (MvPolynomial (Fin m) Ω)) ∪ {a}) by ext; simp]
        exact v5a_zeroLocus_union a T
      have hstep := v5a_delta_step hD (hYclosed T) hdegA
      rw [← heq] at hstep
      exact hstep.trans (ih hdegT)
  have hYT : Z = Y T := by
    rw [hZ]
    dsimp [Y]
    exact congrArg (zeroLocus Ω) hspan
  have hclosedZ : IsClosedOver Ω Ω Z := by
    rw [hZ]; exact ⟨Ideal.span S, rfl⟩
  calc deg Z ≤ v5aDelta D Z := v5a_deg_le_delta D hD hclosedZ
    _ = v5aDelta D (Y T) := by rw [hYT]
    _ ≤ ((D ^ m : ℕ) : ℕ∞) := hind T hTdeg
    _ = (D : ℕ∞) ^ m := by simp


/-- Helper for V5b: a set closed over `F` is closed over any extension `Ω`. -/
private lemma isClosedOver_baseChange {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z) :
    IsClosedOver Ω Ω Z := by
  obtain ⟨I, hZeq⟩ := hZ
  refine ⟨Ideal.span (MvPolynomial.map (algebraMap F Ω) '' (I : Set (MvPolynomial (Fin m) F))), ?_⟩
  rw [hZeq]
  ext x
  have hmap_eval : ∀ f : MvPolynomial (Fin m) F,
      MvPolynomial.aeval (R := Ω) x (MvPolynomial.map (algebraMap F Ω) f) =
        MvPolynomial.aeval (R := F) x f := by
    intro f
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.zeroLocus_span]
  change (∀ p ∈ I, MvPolynomial.aeval x p = 0) ↔
    ∀ g ∈ MvPolynomial.map (algebraMap F Ω) '' (I : Set (MvPolynomial (Fin m) F)),
      MvPolynomial.aeval (R := Ω) x g = 0
  constructor
  · intro hx g hg
    obtain ⟨f, hf, rfl⟩ := hg
    rw [hmap_eval]
    exact hx f hf
  · intro hx f hf
    have h := hx (MvPolynomial.map (algebraMap F Ω) f) ⟨f, hf, rfl⟩
    rwa [hmap_eval] at h

/-- V5b (second part). For perfect `F`, an `F`-closed `Z` is cut out by polynomials over `F` of
degree at most `deg Z`. -/
theorem eq_zeroLocus_deg_le_over [PerfectField F] {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z)
    (hfin : deg Z ≠ ⊤) :
    Z = zeroLocus Ω (Ideal.span {f ∈ vanishingIdeal F Z | (f.totalDegree : ℕ∞) ≤ deg Z}) := by
  classical
  obtain ⟨D, hD⟩ := WithTop.ne_top_iff_exists.mp hfin
  ext x
  constructor
  · intro hx
    rw [MvPolynomial.zeroLocus_span]
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf.1) x hx
  · intro hx
    rw [MvPolynomial.zeroLocus_span] at hx
    by_contra hxZ
    -- V4 cuts out `Z` over `Ω` by polynomials of degree at most `deg Z`.
    have hZcut : Z = zeroLocus Ω (Ideal.span
        {g ∈ vanishingIdeal Ω Z | (g.totalDegree : ℕ∞) ≤ deg Z}) :=
      eq_zeroLocus_deg_le (isClosedOver_baseChange hZ) hfin
    have hxnot : x ∉ zeroLocus Ω (Ideal.span
        {g ∈ vanishingIdeal Ω Z | (g.totalDegree : ℕ∞) ≤ deg Z}) := by
      rw [← hZcut]
      exact hxZ
    rw [MvPolynomial.zeroLocus_span] at hxnot
    change ¬ (∀ p ∈ {g ∈ vanishingIdeal Ω Z | (g.totalDegree : ℕ∞) ≤ deg Z},
      MvPolynomial.aeval (R := Ω) x p = 0) at hxnot
    push Not at hxnot
    obtain ⟨g, hgmem, hgx⟩ := hxnot
    obtain ⟨hg, hgdeg⟩ := hgmem
    have hgD : g ∈ restrictTotalDegree (Fin m) Ω D := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      rw [← hD] at hgdeg
      exact WithTop.coe_le_coe.mp hgdeg
    have hmemR : g ∈ (vanishingIdeal Ω Z).restrictScalars Ω ⊓
        restrictTotalDegree (Fin m) Ω D := ⟨hg, hgD⟩
    -- V8: polynomials over `Ω` of degree `≤ D` vanishing on `Z` are spanned by those over `F`.
    have hV8 := span_vanishing_le_of_perfect (F := F) (Ω := Ω) (m := m) hZ D
    have hmemL : g ∈ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩
          restrictTotalDegree (Fin m) F D)) := by
      rw [hV8]
      exact hmemR
    -- Evaluation at `x` vanishes on the whole `Ω`-span if `x` satisfies the generators over `F`.
    have heval_span : ∀ h ∈ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩
          restrictTotalDegree (Fin m) F D)), MvPolynomial.aeval (R := Ω) x h = 0 := by
      intro h hh
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · intro y hy
        obtain ⟨f, hf, rfl⟩ := hy
        have hfx : MvPolynomial.aeval (R := F) x f = 0 := by
          apply hx
          refine ⟨hf.1, ?_⟩
          rw [← hD]
          have hdegf : f.totalDegree ≤ D :=
            (MvPolynomial.mem_restrictTotalDegree (m := D) (σ := Fin m) (R := F) f).mp hf.2
          exact WithTop.coe_le_coe.mpr hdegf
        have hmap_eval : MvPolynomial.aeval (R := Ω) x
            (MvPolynomial.map (algebraMap F Ω) f) = MvPolynomial.aeval (R := F) x f := by
          simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        rw [hmap_eval, hfx]
      · simp
      · intro y z hy hz hpy hpz
        rw [map_add, hpy, hpz, add_zero]
      · intro a y hy hpy
        rw [show (a • y : MvPolynomial (Fin m) Ω) = MvPolynomial.C a * y by
              rw [MvPolynomial.C_mul']]
        rw [map_mul, hpy, mul_zero]
    exact hgx (heval_span g hmemL)

/-- V5c-w helper (dimension of a projection). If no nonzero polynomial in the variables indexed
by `g` lies in the vanishing ideal of `Z` after renaming, then `k ≤ dim Z`: a prime of
`Ω[x]` containing `I(Z)` and avoiding the nonzero renamed polynomials gives a domain quotient
into which the `k` renamed variables are algebraically independent. -/
theorem v5cw_card_le_dim {k : ℕ} {Z : Set (Fin m → Ω)} (g : Fin k → Fin m)
    (h : ∀ p : MvPolynomial (Fin k) Ω, rename g p ∈ vanishingIdeal Ω Z → p = 0) :
    ((k : ℕ) : WithBot ℕ∞) ≤ dim Z := by
  classical
  let M : Submonoid (MvPolynomial (Fin m) Ω) :=
    { carrier := {x | ∃ p : MvPolynomial (Fin k) Ω, p ≠ 0 ∧ rename g p = x}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, mul_ne_zero hp hq, by simp⟩
      one_mem' := ⟨1, one_ne_zero, by simp⟩ }
  have hdisj : Disjoint ((vanishingIdeal Ω Z : Ideal (MvPolynomial (Fin m) Ω)) :
      Set (MvPolynomial (Fin m) Ω)) (M : Set (MvPolynomial (Fin m) Ω)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, hp, rfl⟩
    exact hp (h p hx)
  obtain ⟨Q, hQprime, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal Ω Z) M hdisj
  have := hQprime
  have hdimD : ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) ≤ dim Z :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIQ) (Ideal.Quotient.factor_surjective hIQ)
  have hlt : Algebra.trdeg Ω (MvPolynomial (Fin m) Ω ⧸ Q) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hD : ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) = n :=
    (ringKrullDim_eq_trdeg_of_fg (F := Ω) n).mpr hn
  have hind : AlgebraicIndependent Ω
      (fun i : Fin k => (Ideal.Quotient.mk Q (X (g i)) : MvPolynomial (Fin m) Ω ⧸ Q)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (MvPolynomial.aeval (fun i : Fin k =>
        (Ideal.Quotient.mk Q (X (g i)) : MvPolynomial (Fin m) Ω ⧸ Q)) :
        MvPolynomial (Fin k) Ω →ₐ[Ω] (MvPolynomial (Fin m) Ω ⧸ Q)) =
        (Ideal.Quotient.mkₐ Ω Q).comp (rename g) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [rename_X]
    rw [hcomp, injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hmem : rename g p ∈ (Q : Set (MvPolynomial (Fin m) Ω)) := by
      simpa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using hp
    exact Set.disjoint_left.mp hQdisj hmem ⟨p, hp0, rfl⟩
  have hle := hind.lift_cardinalMk_le_trdeg
  rw [hn, Cardinal.mk_fin] at hle
  have hk : k ≤ n := by simpa using hle
  calc ((k : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast hk
    _ = ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) := hD.symm
    _ ≤ dim Z := hdimD

/-- V5c-w helper (dimension of a projection, linear-forms form). If no nonzero polynomial in `k`
linear forms `y` lies in the vanishing ideal of `Z` after substitution, then `k ≤ dim Z`. This is
the linear-forms version of `v5cw_card_le_dim`: same prime-avoidance argument, with `aeval y` in
place of `rename g`. -/
theorem v5cw_card_le_dim_aeval {k : ℕ} {Z : Set (Fin m → Ω)}
    (y : Fin k → MvPolynomial (Fin m) Ω)
    (h : ∀ p : MvPolynomial (Fin k) Ω,
      MvPolynomial.aeval y p ∈ vanishingIdeal Ω Z → p = 0) :
    ((k : ℕ) : WithBot ℕ∞) ≤ dim Z := by
  classical
  let M : Submonoid (MvPolynomial (Fin m) Ω) :=
    { carrier := {x | ∃ p : MvPolynomial (Fin k) Ω,
        p ≠ 0 ∧ MvPolynomial.aeval y p = x}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, mul_ne_zero hp hq, by simp⟩
      one_mem' := ⟨1, one_ne_zero, by simp⟩ }
  have hdisj : Disjoint ((vanishingIdeal Ω Z : Ideal (MvPolynomial (Fin m) Ω)) :
      Set (MvPolynomial (Fin m) Ω)) (M : Set (MvPolynomial (Fin m) Ω)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, hp, rfl⟩
    exact hp (h p hx)
  obtain ⟨Q, hQprime, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal Ω Z) M hdisj
  have := hQprime
  have hdimD : ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) ≤ dim Z :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIQ) (Ideal.Quotient.factor_surjective hIQ)
  have hlt : Algebra.trdeg Ω (MvPolynomial (Fin m) Ω ⧸ Q) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hD : ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) = n :=
    (ringKrullDim_eq_trdeg_of_fg (F := Ω) n).mpr hn
  have hind : AlgebraicIndependent Ω
      (fun i : Fin k => (Ideal.Quotient.mk Q (y i) :
        MvPolynomial (Fin m) Ω ⧸ Q)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (MvPolynomial.aeval (fun i : Fin k =>
        (Ideal.Quotient.mk Q (y i) : MvPolynomial (Fin m) Ω ⧸ Q)) :
        MvPolynomial (Fin k) Ω →ₐ[Ω] (MvPolynomial (Fin m) Ω ⧸ Q)) =
        (Ideal.Quotient.mkₐ Ω Q).comp (MvPolynomial.aeval y) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [hcomp, injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hmem : MvPolynomial.aeval y p ∈ (Q : Set (MvPolynomial (Fin m) Ω)) := by
      have hp' : Ideal.Quotient.mk Q (MvPolynomial.aeval y p) = 0 := by
        simpa [Ideal.Quotient.mkₐ_eq_mk] using hp
      exact Ideal.Quotient.eq_zero_iff_mem.mp hp'
    exact Set.disjoint_left.mp hQdisj hmem ⟨p, hp0, rfl⟩
  have hle := hind.lift_cardinalMk_le_trdeg
  rw [hn, Cardinal.mk_fin] at hle
  have hk : k ≤ n := by simpa using hle
  calc ((k : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast hk
    _ = ringKrullDim (MvPolynomial (Fin m) Ω ⧸ Q) := hD.symm
    _ ≤ dim Z := hdimD

/-- V5c-w helper: `Aut(Ω/F)` preserves an `F`-closed set. -/
private lemma v5cw_aut_stable [PerfectField F] {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z)
    (τ : Ω ≃ₐ[F] Ω) : ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z := by
  obtain ⟨I, rfl⟩ := hZ
  intro z hz
  rw [MvPolynomial.mem_zeroLocus_iff] at hz ⊢
  intro f hf
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := F) (f := z) τ.toAlgHom) f
  simp only [AlgHom.comp_apply] at key
  change MvPolynomial.aeval (fun i => τ (z i)) f = 0
  rw [show MvPolynomial.aeval (fun i => τ (z i)) f = τ (MvPolynomial.aeval z f) from key.symm,
    hz f hf, map_zero]

/-- V5c-w helper (pyxis's closure lemma, placeholder): the zero locus of the vanishing ideal of an
`Aut(Ω/F)`-stable set is `F`-closed. -/
private lemma v5cw_closure_isClosedOver [PerfectField F] {k : ℕ} {Z : Set (Fin k → Ω)}
    (hZ : ∀ τ : Ω ≃ₐ[F] Ω, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z) :
    IsClosedOver F Ω (zeroLocus Ω (vanishingIdeal Ω Z)) :=
  isClosedOver_closure_of_aut_stable hZ

/-- V5c-w (witness for `lem:degree`(c)). For every set `S` of `e + 1` coordinates there is a
nonzero polynomial over `F` in the variables of `S`, of degree at most `max 1 δ`, vanishing on `Z`.
Route: the closure of the projection of `Z` to `𝔸^S` (via `LinearMap.funLeft` along `S ↪ Fin m`)
has dimension `≤ e < |S|`, so it is a proper subset of `𝔸^S`; its degree is `≤ δ` (V3) and it is
`F`-closed (closure of an `Aut(Ω/F)`-stable set; see `invariant_subspace_eq_span_fixed`), so V5b
gives a nonzero `F`-equation of degree `≤ δ`. Rename it back to `Fin m`. If `Z = ∅`, take `1`. -/
theorem exists_coord_equation [PerfectField F] {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z)
    {e δ : ℕ} (he : dim Z = e) (hδ : deg Z = δ) (S : Finset (Fin m)) (hS : S.card = e + 1) :
    ∃ P : MvPolynomial (Fin m) F, P ≠ 0 ∧ P.totalDegree ≤ max 1 δ ∧ (∀ i ∈ P.vars, i ∈ S) ∧
      P ∈ vanishingIdeal F Z := by
  classical
  have hginj : Function.Injective (S.orderEmbOfFin hS) := (S.orderEmbOfFin hS).injective
  have hgmem : ∀ j, (S.orderEmbOfFin hS) j ∈ S := fun j => Finset.orderEmbOfFin_mem S hS j
  let A : (Fin m → Ω) →ᵃ[Ω] (Fin (e + 1) → Ω) :=
    (LinearMap.funLeft Ω Ω (S.orderEmbOfFin hS)).toAffineMap
  have hA : ∀ z : Fin m → Ω, A z = fun i => z ((S.orderEmbOfFin hS) i) := fun z => rfl
  -- Step 1: the projection is not dominant, so some nonzero polynomial in the new variables
  -- vanishes on the projection of `Z`.
  have hex : ∃ p : MvPolynomial (Fin (e + 1)) Ω, p ≠ 0 ∧ p ∈ vanishingIdeal Ω (A '' Z) := by
    by_contra hcon
    push_neg at hcon
    have hcontra := v5cw_card_le_dim (Z := Z) (S.orderEmbOfFin hS) (fun p hp => by
      by_contra hp0
      apply hcon p hp0
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨z, hz, rfl⟩
      have hzp := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) z hz
      rw [aeval_rename] at hzp
      exact hzp)
    rw [he] at hcontra
    norm_cast at hcontra
    omega
  obtain ⟨p, hp0, hpZ⟩ := hex
  set Y := zeroLocus Ω (vanishingIdeal Ω (A '' Z)) with hY
  -- Step 2: `Y` is `F`-closed, of degree at most `δ`.
  have hYF : IsClosedOver F Ω Y := by
    apply v5cw_closure_isClosedOver
    rintro τ _ ⟨w, hw, rfl⟩
    exact ⟨_, v5cw_aut_stable hZ τ w hw, rfl⟩
  have hdegY : deg Y ≤ δ := by
    have h := deg_closure_image_le (isClosedOver_baseChange hZ) A
    rw [hδ] at h
    exact h
  have hfin : deg Y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top δ) hdegY
  -- Step 3: a nonzero `F`-equation of `Y` of degree at most `δ` (V5b).
  have hV5b := eq_zeroLocus_deg_le_over hYF hfin
  have hQ : ∃ Q : MvPolynomial (Fin (e + 1)) F, Q ≠ 0 ∧ Q.totalDegree ≤ δ ∧
      Q ∈ vanishingIdeal F Y := by
    by_contra hcon
    have hall : ∀ f ∈ {f ∈ vanishingIdeal F Y | (f.totalDegree : ℕ∞) ≤ deg Y}, f = 0 := by
      intro f hf
      by_contra hf0
      apply hcon
      refine ⟨f, hf0, ?_, hf.1⟩
      have h1 : (f.totalDegree : ℕ∞) ≤ (δ : ℕ∞) := hf.2.trans hdegY
      exact_mod_cast h1
    have hunivY : Y = Set.univ := by
      refine hV5b.trans ?_
      rw [Set.eq_univ_iff_forall]
      intro y
      rw [MvPolynomial.zeroLocus_span]
      intro f hf
      rw [hall f hf, map_zero]
    have hp_zero : p = 0 := by
      apply MvPolynomial.funext
      intro y
      have hy : y ∈ Y := by rw [hunivY]; trivial
      have hpy := (MvPolynomial.mem_zeroLocus_iff.mp hy) p hpZ
      simpa [MvPolynomial.coe_aeval_eq_eval] using hpy
    exact hp0 hp_zero
  obtain ⟨Q, hQ0, hQdeg, hQY⟩ := hQ
  -- Step 4: rename back to `Fin m`.
  refine ⟨rename (S.orderEmbOfFin hS) Q, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hQ0
    apply rename_injective _ hginj
    rw [h, map_zero]
  · exact (totalDegree_rename_le _ Q).trans (hQdeg.trans (le_max_right _ _))
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (vars_rename (S.orderEmbOfFin hS) Q hi)
    exact hgmem j
  · rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    rw [aeval_rename]
    have hAz : A z ∈ Y :=
      MvPolynomial.mem_zeroLocus_iff.mpr (fun q hq =>
        (MvPolynomial.mem_vanishingIdeal_iff.mp hq) (A z) ⟨z, hz, rfl⟩)
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hQY) (A z) hAz

/-- The exponent vectors of bounded total degree form a finite set. -/
private lemma finite_exponents_le (H : ℕ) :
    Finite {a : Fin m →₀ ℕ // a.degree ≤ H} := by
  classical
  let toBox : {a : Fin m →₀ ℕ // a.degree ≤ H} → (Fin m → Fin (H + 1)) := fun a i =>
    ⟨a.1 i, Nat.lt_succ_of_le (by
      have hi : a.1 i ≤ a.1.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact hi.trans a.2)⟩
  have htoBox : Function.Injective toBox := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg (fun f : Fin m → Fin (H + 1) => (f i).val) hab
  exact Finite.of_injective toBox htoBox

/-- Exponents of degree at most `H` that are not divisible by a leading monomial from `I`.
The degree-lex order is graded, so division remainders preserve the total-degree cutoff.
This is the standard-monomial set used in `lem:degree`(c). -/
private def standardExponents (I : Ideal (MvPolynomial (Fin m) F)) (H : ℕ) :=
  {a : Fin m →₀ ℕ // a.degree ≤ H ∧
    ∀ f ∈ I, f ≠ 0 → ¬ (MonomialOrder.degLex.degree f ≤ a)}

/-- The standard-monomial set in a fixed total-degree range is finite. -/
private lemma finite_standardExponents (I : Ideal (MvPolynomial (Fin m) F)) (H : ℕ) :
    Finite (standardExponents (F := F) I H) := by
  classical
  haveI := finite_exponents_le (m := m) H
  exact Finite.of_injective
    (fun a : standardExponents (F := F) I H => (⟨a.1, a.2.1⟩ : {a : Fin m →₀ ℕ // a.degree ≤ H}))
    (by
      intro a b h
      change (⟨a.1, a.2.1⟩ : {a : Fin m →₀ ℕ // a.degree ≤ H}) =
        ⟨b.1, b.2.1⟩ at h
      have hab : (a.1 : Fin m →₀ ℕ) = b.1 :=
        congrArg (fun z : {a : Fin m →₀ ℕ // a.degree ≤ H} => z.1) h
      exact Subtype.ext hab)

/-- Division by all nonzero elements of an ideal gives a degree-bounded remainder whose
support contains no monomial divisible by one of their leading monomials. -/
private lemma groebner_remainder_standard [Field F]
    (I : Ideal (MvPolynomial (Fin m) F)) (p : MvPolynomial (Fin m) F) (H : ℕ)
    (hp : p.totalDegree ≤ H) :
    ∃ r : MvPolynomial (Fin m) F, p - r ∈ I ∧ r.totalDegree ≤ H ∧
      ∀ a ∈ r.support, ∀ f ∈ I, f ≠ 0 → ¬ (MonomialOrder.degLex.degree f ≤ a) := by
  classical
  let B : Set (MvPolynomial (Fin m) F) := {f | f ∈ I ∧ f ≠ 0}
  obtain ⟨g, r, hrep, hdeg, hrem⟩ :=
    MonomialOrder.degLex.div_set (B := B) (fun f hf => by
      change f ∈ I ∧ f ≠ 0 at hf
      exact (MonomialOrder.isUnit_leadingCoeff).2 hf.2) p
  refine ⟨r, ?_, ?_, ?_⟩
  · have hq : Finsupp.linearCombination (MvPolynomial (Fin m) F) (fun f : B => (f : MvPolynomial (Fin m) F)) g ∈ I := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      apply I.sum_mem
      intro f hf
      exact I.mul_mem_left (g f) f.2.1
    rw [hrep]
    simpa [sub_eq_add_neg, add_assoc] using hq
  · have hqdeg :
        (Finsupp.linearCombination (MvPolynomial (Fin m) F)
          (fun f : B => (f : MvPolynomial (Fin m) F)) g).totalDegree ≤ H := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro f hf
      have hd := MvPolynomial.degLex_totalDegree_monotone (hdeg f)
      simpa [smul_eq_mul, mul_comm] using hd.trans hp
    have hr : r = p - Finsupp.linearCombination (MvPolynomial (Fin m) F)
          (fun f : B => (f : MvPolynomial (Fin m) F)) g := by
      rw [hrep]
      ring
    rw [hr]
    exact (MvPolynomial.totalDegree_sub p _).trans (max_le hp hqdeg)
  · intro a ha f hf hf0
    exact hrem a ha f ⟨hf, hf0⟩

/-- The Hilbert function is bounded by the number of degree-bounded standard monomials.
This is the spanning half of Gröbner division; no linear independence of standard monomials is
needed. See the standard-monomial argument in `lem:degree`(c). -/
private lemma HF_le_standardExponents [Field F] [Algebra F Ω] (Z : Set (Fin m → Ω)) (H : ℕ) :
    HF F Z H ≤ Nat.card (standardExponents (F := F) (vanishingIdeal F Z) H) := by
  classical
  let I : Ideal (MvPolynomial (Fin m) F) := vanishingIdeal F Z
  let S := standardExponents (F := F) I H
  haveI : Finite S := finite_standardExponents (F := F) I H
  letI : Fintype S := Fintype.ofFinite S
  let Q := MvPolynomial (Fin m) F ⧸ I
  let L : Submodule F Q :=
    (restrictTotalDegree (Fin m) F H).map (Ideal.Quotient.mkₐ F I).toLinearMap
  let v : S → Q := fun a => Ideal.Quotient.mk I (MvPolynomial.monomial a.1 1)
  let T : Submodule F Q := Submodule.span F (Set.range v)
  have hL : L ≤ T := by
    intro x hx
    rw [Submodule.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hpdeg : p.totalDegree ≤ H := by
      rw [MvPolynomial.mem_restrictTotalDegree] at hp
      exact hp
    obtain ⟨r, hpr, hrdeg, hrstandard⟩ := groebner_remainder_standard I p H hpdeg
    have hqr : (Ideal.Quotient.mk I p : Q) = Ideal.Quotient.mk I r := by
      have hzero : (Ideal.Quotient.mk I (p - r) : Q) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 hpr
      calc
        Ideal.Quotient.mk I p = Ideal.Quotient.mk I ((p - r) + r) := by congr 1 <;> ring
        _ = Ideal.Quotient.mk I (p - r) + Ideal.Quotient.mk I r := map_add _ _ _
        _ = Ideal.Quotient.mk I r := by rw [hzero, zero_add]
    change (Ideal.Quotient.mk I p : Q) ∈ T
    rw [hqr]
    rw [MvPolynomial.as_sum r, map_sum]
    apply T.sum_mem
    intro a ha
    have haS : ∃ z : S, z.1 = a := by
      refine ⟨⟨a, ?_, ?_⟩, rfl⟩
      · exact (MvPolynomial.le_totalDegree ha).trans hrdeg
      · exact fun f hf hf0 hdiv => hrstandard a ha f hf hf0 hdiv
    obtain ⟨z, rfl⟩ := haS
    have hmono : MvPolynomial.monomial z.1 (r.coeff z.1) =
        r.coeff z.1 • MvPolynomial.monomial z.1 (1 : F) := by
      rw [MvPolynomial.smul_monomial]
      simp
    rw [hmono]
    exact Submodule.smul_mem T _ (Submodule.subset_span ⟨z, rfl⟩)
  have hfin : Module.Finite F T := Module.Finite.span_of_finite F (Set.finite_range v)
  unfold HF
  change Module.finrank F L ≤ Nat.card S
  rw [Nat.card_eq_fintype_card]
  calc
    Module.finrank F L ≤ Module.finrank F T := Submodule.finrank_mono hL
    _ ≤ (Set.range v).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card S := by
      convert Fintype.card_range_le v using 1
      rw [Set.toFinset_card]

/-- Coordinatewise exponent box with the larger range on `T`. -/
private def exponentBox (T : Finset (Fin m)) (H D : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun i => if i ∈ T then Finset.range (H + 1) else Finset.range D)

/-- The box cardinality separates the coordinates in `T` from its complement. -/
private lemma exponentBox_card (T : Finset (Fin m)) (H D : ℕ) :
    (exponentBox T H D).card = (H + 1) ^ T.card * D ^ (m - T.card) := by
  classical
  rw [exponentBox, Fintype.card_piFinset]
  calc
    (∏ i : Fin m, (if i ∈ T then Finset.range (H + 1) else Finset.range D).card) =
        ∏ i : Fin m, if i ∈ T then H + 1 else D := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ T <;> simp [h]
    _ = (H + 1) ^ T.card * D ^ (m - T.card) := by
      change (∏ i ∈ (Finset.univ : Finset (Fin m)), if i ∈ T then H + 1 else D) = _
      rw [Finset.prod_ite]
      simp [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
        Finset.card_sdiff_of_subset (Finset.subset_univ T)]

/-- Coordinate equations force at most `e` coordinates of a standard monomial to have
exponent at least `D = max 1 δ`; classifying by those coordinates gives the standard-monomial
count in `lem:degree`(c). -/
private lemma standardExponents_card_le [PerfectField F] [Algebra F Ω]
    {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z) {e δ H : ℕ}
    (he : dim Z = e) (hδ : deg Z = δ) :
    Nat.card (standardExponents (F := F) (vanishingIdeal F Z) H) ≤
      2 ^ m * (max 1 δ) ^ m * (H + 1) ^ e := by
  classical
  let D := max 1 δ
  let S := standardExponents (F := F) (vanishingIdeal F Z) H
  haveI : Finite S := finite_standardExponents (F := F) (vanishingIdeal F Z) H
  letI : Fintype S := Fintype.ofFinite S
  let U : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powerset).filter (fun T => T.card ≤ e)
  let boxes : Finset (Fin m → ℕ) := U.biUnion (fun T => exponentBox T H D)
  have hTcard : ∀ a : S,
      (Finset.univ.filter fun i : Fin m => D ≤ a.1 i).card ≤ e := by
    intro a
    let T := Finset.univ.filter fun i : Fin m => D ≤ a.1 i
    by_contra ht
    have hneed : e + 1 ≤ T.card := by
      dsimp [T] at ht ⊢
      omega
    obtain ⟨S₀, hS₀T, hS₀card⟩ := Finset.exists_subset_card_eq hneed
    obtain ⟨P, hP0, hPD, hPvars, hPvan⟩ :=
      exists_coord_equation hZ he hδ S₀ hS₀card
    let lead := MonomialOrder.degLex.degree P
    have hlead : lead ≤ a.1 := by
      intro i
      by_cases hi : i ∈ lead.support
      · have hiP : i ∈ P.vars :=
          (MvPolynomial.mem_vars_iff_mem_support i).2
            ⟨lead, MonomialOrder.degLex.degree_mem_support hP0, hi⟩
        have hiS : i ∈ S₀ := hPvars i hiP
        have hiT : i ∈ T := hS₀T hiS
        have hlarge : D ≤ a.1 i := (Finset.mem_filter.mp hiT).2
        have hcoord : lead i ≤ lead.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have hleaddeg : lead.degree = P.totalDegree := by
          rw [← MvPolynomial.degree_degLexDegree]
        exact (hcoord.trans (hleaddeg ▸ hPD)).trans hlarge
      · have hzero : lead i = 0 := by
          by_contra h
          exact hi (Finsupp.mem_support_iff.mpr h)
        simp [hzero]
    exact a.2.2 P hPvan hP0 hlead
  have hmemBoxes (a : S) : (fun i => a.1 i) ∈ boxes := by
    let T := Finset.univ.filter fun i : Fin m => D ≤ a.1 i
    refine Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hTcard a⟩
    · change (fun i : Fin m => a.1 i) ∈
        Fintype.piFinset (fun i => if i ∈ T then Finset.range (H + 1) else Finset.range D)
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ T
      · simp only [hi, if_pos, Finset.mem_range]
        have hcoord : a.1 i ≤ a.1.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.lt_succ_of_le (hcoord.trans a.2.1)
      · have hlt : a.1 i < D := by
          by_contra h
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.le_of_not_gt h⟩)
        simp [hi, hlt]
  let emb : S → {x : Fin m → ℕ // x ∈ boxes} := fun a => ⟨fun i => a.1 i, hmemBoxes a⟩
  have hemb : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg (fun x : {x : Fin m → ℕ // x ∈ boxes} => x.1 i) hab
  have hcard : Nat.card S ≤ boxes.card := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card S ≤ Fintype.card {x : Fin m → ℕ // x ∈ boxes} :=
        Fintype.card_le_of_injective emb hemb
      _ = boxes.card := by simp [boxes]
  have hUcard : U.card ≤ 2 ^ m := by
    calc
      U.card ≤ (Finset.univ : Finset (Fin m)).powerset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ m := by simp [Finset.card_powerset]
  have hbox : boxes.card ≤ 2 ^ m * D ^ m * (H + 1) ^ e := by
    calc
      boxes.card ≤ ∑ T ∈ U, (exponentBox T H D).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ U, D ^ m * (H + 1) ^ e := by
        apply Finset.sum_le_sum
        intro T hTU
        rw [exponentBox_card]
        have hT : T.card ≤ e := (Finset.mem_filter.mp hTU).2
        have hH : (H + 1) ^ T.card ≤ (H + 1) ^ e :=
          pow_le_pow_right' (by omega) hT
        have hD : D ^ (m - T.card) ≤ D ^ m :=
          pow_le_pow_right' (by dsimp [D]; omega) (Nat.sub_le _ _)
        calc
          (H + 1) ^ T.card * D ^ (m - T.card) ≤ (H + 1) ^ e * D ^ m :=
            Nat.mul_le_mul hH hD
          _ = D ^ m * (H + 1) ^ e := Nat.mul_comm _ _
      _ = U.card * (D ^ m * (H + 1) ^ e) := by simp
      _ ≤ 2 ^ m * D ^ m * (H + 1) ^ e := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (D ^ m * (H + 1) ^ e) hUcard
  calc
    Nat.card S ≤ boxes.card := hcard
    _ ≤ 2 ^ m * D ^ m * (H + 1) ^ e := hbox
    _ = 2 ^ m * (max 1 δ) ^ m * (H + 1) ^ e := by rfl

/-- V5c. Hilbert function bound: for nonempty `F`-closed `Z` of dimension `e`,
`HF_Z(H) ≤ 2^m max(1, deg Z)^m (H+1)^e`. -/
theorem HF_le [PerfectField F] {Z : Set (Fin m → Ω)} (hZ : IsClosedOver F Ω Z) (hne : Z.Nonempty)
    {e δ : ℕ} (he : dim Z = e) (hδ : deg Z = δ) (H : ℕ) :
    HF F Z H ≤ 2 ^ m * (max 1 δ) ^ m * (H + 1) ^ e := by
  exact (HF_le_standardExponents (F := F) Z H).trans (standardExponents_card_le hZ he hδ)

/-- A singleton is closed over `Ω`, and is irreducible when `Ω` is algebraically closed. -/
private lemma singleton_isClosedOver (x : Fin m → Ω) :
    IsClosedOver Ω Ω ({x} : Set (Fin m → Ω)) := by
  classical
  refine ⟨Ideal.span (Set.range (fun i : Fin m =>
    MvPolynomial.X i - MvPolynomial.C (x i))), ?_⟩
  ext y
  rw [Set.mem_singleton_iff, MvPolynomial.zeroLocus_span]
  constructor
  · intro hy p hp
    rw [hy]
    rcases hp with ⟨i, rfl⟩
    simp
  · intro hy
    funext i
    have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈
        Set.range (fun i : Fin m => MvPolynomial.X i - MvPolynomial.C (x i)) := ⟨i, rfl⟩
    have h := hy _ hmem
    have h' : y i - x i = 0 := by simpa using h
    exact sub_eq_zero.mp h'

private lemma singleton_isIrredOver (x : Fin m → Ω) :
    IsIrredOver Ω Ω ({x} : Set (Fin m → Ω)) := by
  refine ⟨singleton_isClosedOver x, ⟨x, rfl⟩, ?_⟩
  have hker : vanishingIdeal Ω ({x} : Set (Fin m → Ω)) =
      RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h; exact h x rfl
    · intro h y hy; rw [Set.mem_singleton_iff.mp hy]; exact h
  rw [hker]
  exact RingHom.ker_isPrime _

lemma components_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    components V = {V} := by
  ext C
  constructor
  · intro hC
    rw [Set.mem_singleton_iff]
    exact (hC.2.2 V hC.1 subset_rfl hV).symm
  · intro hC
    rw [Set.mem_singleton_iff] at hC
    subst C
    refine ⟨subset_rfl, hV, ?_⟩
    intro C' hVC' hC'V hC'irred
    exact Set.Subset.antisymm hC'V hVC'

lemma deg_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    deg V = degIrr V := by
  unfold deg
  rw [components_of_irred hV]
  exact finsum_mem_singleton

lemma deg_eq_sum_toFinset {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) :
    deg Z = ∑ C ∈ ((components_finite hZ).1.toFinset), degIrr C := by
  classical
  have hcomp := (components_finite hZ).1
  have hf : (components Z ∩ Function.support (fun C : Set (Fin m → Ω) => degIrr C)).Finite :=
    hcomp.subset Set.inter_subset_left
  unfold deg
  rw [finsum_mem_eq_sum (fun C : Set (Fin m → Ω) => degIrr C) (hf := hf)]
  have hfinset_eq : hf.toFinset = hcomp.toFinset := by
    ext C
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support]
    constructor
    · intro h; exact h.1
    · intro h
      exact ⟨h, by
        have hpos := (one_le_degIrr (h.2.1)).1
        exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1) hpos)⟩
  rw [hfinset_eq]

private lemma zeroLocus_radical_eq_loc (I : Ideal (MvPolynomial (Fin m) Ω)) :
    zeroLocus Ω I.radical = zeroLocus Ω I := by
  apply Set.Subset.antisymm
  · exact zeroLocus_anti_mono (Ideal.le_radical)
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    rw [Ideal.mem_radical_iff] at hp
    obtain ⟨n, hn⟩ := hp
    have hxn : (MvPolynomial.aeval x p) ^ n = 0 := by
      rw [← map_pow]
      exact hx _ hn
    exact eq_zero_of_pow_eq_zero hxn

private lemma closed_eq_zeroLocus_vanishing (A : Set (Fin m → Ω))
    (hA : IsClosedOver Ω Ω A) : A = zeroLocus Ω (vanishingIdeal Ω A) := by
  obtain ⟨J, rfl⟩ := hA
  have hrad : vanishingIdeal Ω (zeroLocus Ω J) = J.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
  rw [hrad]
  exact (zeroLocus_radical_eq_loc J).symm

private lemma irred_dichotomy {C A B : Set (Fin m → Ω)} (hC : IsIrredOver Ω Ω C)
    (hA : IsClosedOver Ω Ω A) (hB : IsClosedOver Ω Ω B)
    (hA_sub : A ⊆ C) (hB_sub : B ⊆ C) (hunion : C = A ∪ B) : A = C ∨ B = C := by
  classical
  have hCeq : C = zeroLocus Ω (vanishingIdeal Ω C) := closed_eq_zeroLocus_vanishing C hC.1
  have hAeq : A = zeroLocus Ω (vanishingIdeal Ω A) := closed_eq_zeroLocus_vanishing A hA
  have hBeq : B = zeroLocus Ω (vanishingIdeal Ω B) := closed_eq_zeroLocus_vanishing B hB
  have hinter : vanishingIdeal Ω C = vanishingIdeal Ω A ⊓ vanishingIdeal Ω B := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff, Submodule.mem_inf,
      MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hf
      refine ⟨fun x hx => hf x (hA_sub hx), fun x hx => hf x (hB_sub hx)⟩
    · rintro ⟨hfA, hfB⟩ x hx
      rw [hunion] at hx
      rcases hx with hxA | hxB
      · exact hfA x hxA
      · exact hfB x hxB
  have hprime : (vanishingIdeal Ω C).IsPrime := hC.2.2
  have hle_or : vanishingIdeal Ω A ≤ vanishingIdeal Ω C ∨
      vanishingIdeal Ω B ≤ vanishingIdeal Ω C := by
    by_contra h
    push Not at h
    obtain ⟨hA', hB'⟩ := h
    obtain ⟨f, hfA, hfnotC⟩ := Set.not_subset.mp hA'
    obtain ⟨g, hgB, hgnotC⟩ := Set.not_subset.mp hB'
    have hfgA : f * g ∈ vanishingIdeal Ω A := (vanishingIdeal Ω A).mul_mem_right g hfA
    have hfgB : f * g ∈ vanishingIdeal Ω B := (vanishingIdeal Ω B).mul_mem_left f hgB
    have hfgC : f * g ∈ vanishingIdeal Ω C := by
      rw [hinter]; exact ⟨hfgA, hfgB⟩
    rcases hprime.mem_or_mem hfgC with hfC | hgC
    · exact hfnotC hfC
    · exact hgnotC hgC
  rcases hle_or with hle | hle
  · left
    apply Set.Subset.antisymm hA_sub
    rw [hCeq, hAeq]
    exact zeroLocus_anti_mono hle
  · right
    apply Set.Subset.antisymm hB_sub
    rw [hCeq, hBeq]
    exact zeroLocus_anti_mono hle

private lemma isClosedOver_union {A B : Set (Fin m → Ω)}
    (hA : IsClosedOver Ω Ω A) (hB : IsClosedOver Ω Ω B) :
    IsClosedOver Ω Ω (A ∪ B) := by
  classical
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  refine ⟨I ⊓ J, ?_⟩
  ext x
  simp only [Set.mem_union, MvPolynomial.mem_zeroLocus_iff, Submodule.mem_inf]
  constructor
  · rintro (hx | hx)
    · intro p hp; exact hx p hp.1
    · intro p hp; exact hx p hp.2
  · intro hx
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨f, hfI, hfne⟩, ⟨g, hgJ, hgne⟩⟩ := hnot
    have hfg : f * g ∈ I ⊓ J := ⟨I.mul_mem_right g hfI, J.mul_mem_left f hgJ⟩
    have h := hx (f * g) hfg
    rw [map_mul] at h
    exact mul_ne_zero hfne hgne h

private lemma singleton_isClosed_finset_union (S : Finset (Fin m → Ω)) :
    IsClosedOver Ω Ω (⋃ y ∈ S, ({y} : Set (Fin m → Ω))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨⊤, ?_⟩
      ext x
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false, false_iff, MvPolynomial.mem_zeroLocus_iff]
      intro h
      have h1 := h 1 Submodule.mem_top
      simp at h1
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact isClosedOver_union (singleton_isClosedOver a) ih

private lemma irred_of_finite_is_singleton {C : Set (Fin m → Ω)}
    (hC : IsIrredOver Ω Ω C) (hfin : C.Finite) :
    ∃ x, C = {x} := by
  classical
  obtain ⟨x, hx⟩ := hC.2.1
  refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx)⟩
  intro y hy
  by_contra hyx
  let S : Finset (Fin m → Ω) := hfin.toFinset.erase x
  let A : Set (Fin m → Ω) := {x}
  let B : Set (Fin m → Ω) := ⋃ z ∈ S, ({z} : Set (Fin m → Ω))
  have hAclosed : IsClosedOver Ω Ω A := singleton_isClosedOver x
  have hBclosed : IsClosedOver Ω Ω B := singleton_isClosed_finset_union S
  have hA_sub : A ⊆ C := by
    intro z hz; rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hx
  have hB_sub : B ⊆ C := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨z', hz', rfl⟩
    exact hfin.mem_toFinset.mp (Finset.mem_erase.mp hz').2
  have hunion : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzx : z = x
      · left; exact Set.mem_singleton_iff.mpr hzx
      · right
        refine Set.mem_iUnion₂.mpr ⟨z, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨hzx, hfin.mem_toFinset.mpr hz⟩
    · intro hz
      rcases hz with hzA | hzB
      · exact hA_sub hzA
      · exact hB_sub hzB
  have hdich := irred_dichotomy hC hAclosed hBclosed hA_sub hB_sub hunion
  rcases hdich with hAC | hBC
  · have hyA : y ∈ A := by rw [hAC]; exact hy
    rw [Set.mem_singleton_iff] at hyA
    exact hyx hyA
  · have hxB : x ∈ B := by rw [hBC]; exact hx
    rcases Set.mem_iUnion₂.mp hxB with ⟨z, hz, hxz⟩
    rw [Set.mem_singleton_iff] at hxz
    exact (Finset.mem_erase.mp hz).1 hxz.symm

/-- In a Noetherian ring, the Krull dimension of a nonzero quotient is the supremum of the
dimensions of the quotients by its minimal primes. A chain in the quotient starts above one of
the finitely many minimal primes, and therefore lies in that minimal-prime component. -/
private theorem ringKrullDim_quotient_eq_iSup_minimalPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ringKrullDim (R ⧸ I) =
      ⨆ Q : {Q : Ideal R // Q ∈ I.minimalPrimes}, ringKrullDim (R ⧸ Q.1) := by
  classical
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum (R ⧸ I)) ≤ _
    rw [Order.krullDim_eq_iSup_length (α := PrimeSpectrum (R ⧸ I))]
    rw [WithBot.coe_iSup (OrderTop.bddAbove _)]
    apply iSup_le
    intro l
    let eI := I.primeSpectrumQuotientOrderIsoZeroLocus
    let lR := l.map (fun p => eI p) eI.strictMono
    have hIhead : I ≤ lR.head.1.asIdeal := (eI l.head).2
    haveI : lR.head.1.asIdeal.IsPrime := lR.head.1.2
    obtain ⟨Q, hQ, hQhead⟩ := Ideal.exists_minimalPrimes_le (I := I) hIhead
    let eQ := Q.primeSpectrumQuotientOrderIsoZeroLocus
    have hQle (i : Fin (lR.length + 1)) : Q ≤ (lR i).1.asIdeal :=
      hQhead.trans (lR.monotone (Fin.zero_le i))
    let f : Fin (lR.length + 1) → PrimeSpectrum (R ⧸ Q) :=
      fun i => eQ.symm ⟨(lR i).1, hQle i⟩
    have hf : StrictMono f := by
      intro i j hij
      apply eQ.symm.strictMono
      exact lR.strictMono hij
    let lQ : LTSeries (PrimeSpectrum (R ⧸ Q)) := LTSeries.mk lR.length f hf
    have hlen : (l.length : ℕ∞) ≤ ringKrullDim (R ⧸ Q) := by
      simpa [lQ, lR, ringKrullDim] using Order.LTSeries.length_le_krullDim lQ
    exact hlen.trans (le_iSup_of_le ⟨Q, hQ⟩ le_rfl)
  · refine iSup_le fun Q => ?_
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor
      (show I ≤ Q.1 from Q.2.le))
      (Ideal.Quotient.factor_surjective _)

/-- For a nonempty closed algebraic set, at least one irreducible component has the dimension of
the whole set. This is the finite-component Krull dimension statement used in the proof of
`prop:dimension`. -/
theorem exists_component_dim_eq {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z)
    (hne : Z.Nonempty) : ∃ C ∈ components Z, dim C = dim Z := by
  classical
  let R := MvPolynomial (Fin m) Ω
  let I : Ideal R := vanishingIdeal Ω Z
  have hIne : I ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : R) ∈ I := by rw [htop]; exact Submodule.mem_top
    have hz := (MvPolynomial.mem_vanishingIdeal_iff.mp h1) x hx
    simpa using hz
  have hdim : dim Z =
      ⨆ Q : {Q : Ideal R // Q ∈ I.minimalPrimes}, ringKrullDim (R ⧸ Q.1) := by
    change ringKrullDim (R ⧸ I) = _
    exact ringKrullDim_quotient_eq_iSup_minimalPrimes I hIne
  have hfin : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing
      (R := MvPolynomial (Fin m) Ω) I
  have hminne : I.minimalPrimes.Nonempty := by
    obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hIne
    exact ⟨q, hq⟩
  obtain ⟨q, hq, hqmax⟩ := Set.Finite.exists_maximalFor
    (f := fun q : Ideal R => ringKrullDim (R ⧸ q)) (s := I.minimalPrimes) hfin
    hminne
  have hqdim : dim Z = ringKrullDim (R ⧸ q) := by
    rw [hdim]
    apply le_antisymm
    · refine iSup_le fun Q => ?_
      by_cases h : ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ Q.1)
      · exact hqmax Q.2 h
      · exact le_of_not_ge h
    · exact le_iSup_of_le ⟨q, hq⟩ le_rfl
  let C : Set (Fin m → Ω) := zeroLocus Ω q
  have hqPrime : q.IsPrime := hq.isPrime
  have hIZ : ∃ J : Ideal R, Z = zeroLocus Ω J := hZ
  obtain ⟨J, rfl⟩ := hIZ
  have hJI : J ≤ I := MvPolynomial.le_vanishingIdeal_zeroLocus J
  have hJq : J ≤ q := hJI.trans hq.le
  have hCZ : C ⊆ zeroLocus Ω J := MvPolynomial.zeroLocus_anti_mono hJq
  have hCne : C.Nonempty := by
    obtain ⟨M', hM', hqM'⟩ := Ideal.exists_le_maximal q hqPrime.ne_top
    obtain ⟨x, hxM'⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM'
    refine ⟨x, ?_⟩
    intro f hf
    rw [hxM'] at hqM'
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hqM' hf)) x (by simp)
  have hvanC : vanishingIdeal Ω C = q := by simp [C]
  have hCirred : IsIrredOver Ω Ω C := by
    refine ⟨⟨q, rfl⟩, hCne, ?_⟩
    rw [hvanC]
    exact hqPrime
  have hCcomp : C ∈ components (zeroLocus Ω J) := by
    refine ⟨hCZ, hCirred, ?_⟩
    intro C' hCC' hC'Z hC'irred
    have hIle' : I ≤ vanishingIdeal Ω C' :=
      vanishingIdeal_anti_mono hC'Z
    have hq'le : vanishingIdeal Ω C' ≤ q := by
      rw [← hvanC]
      exact vanishingIdeal_anti_mono hCC'
    have hqeq : vanishingIdeal Ω C' = q := by
      apply le_antisymm hq'le
      exact hq.2 ⟨hC'irred.2.2, hIle'⟩ hq'le
    calc
      C' = zeroLocus Ω (vanishingIdeal Ω C') :=
        closed_eq_zeroLocus_vanishing C' hC'irred.1
      _ = zeroLocus Ω q := by rw [hqeq]
      _ = C := rfl
  have hdimC : dim C = ringKrullDim (R ⧸ q) := by
    change ringKrullDim (R ⧸ vanishingIdeal Ω C) = _
    rw [hvanC]
  exact ⟨C, hCcomp, hdimC.trans hqdim.symm⟩

/-- V5d. All degrees are finite: `deg Z < ⊤` for closed `Z`. -/
theorem deg_ne_top {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) : deg Z ≠ ⊤ := by
  classical
  rw [deg_eq_sum_toFinset hZ]
  rw [ENat.sum_ne_top]
  intro C hC
  have hCcomp := ((components_finite hZ).1.mem_toFinset).mp hC
  exact (one_le_degIrr hCcomp.2.1).2

/-- V5e. The number of components is at most the degree (for nonempty `Z`), and each component
has degree at most `deg Z`. -/
theorem ncard_components_le {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) :
    ((components Z).ncard : ℕ∞) ≤ deg Z ∧ ∀ C ∈ components Z, deg C ≤ deg Z := by
  classical
  have hcomp := (components_finite hZ).1
  rw [deg_eq_sum_toFinset hZ]
  constructor
  · rw [Set.ncard_eq_toFinset_card _ hcomp]
    have hsum1 : ((hcomp.toFinset.card : ℕ) : ℕ∞) =
        ∑ _C ∈ hcomp.toFinset, (1 : ℕ∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1]
    refine Finset.sum_le_sum ?_
    intro C hC
    exact (one_le_degIrr ((hcomp.mem_toFinset).mp hC).2.1).1
  · intro C hCmem
    have hCirred : IsIrredOver Ω Ω C := hCmem.2.1
    rw [deg_of_irred hCirred]
    have hCmemfinset : C ∈ hcomp.toFinset := (hcomp.mem_toFinset).mpr hCmem
    exact Finset.single_le_sum (f := fun C : Set (Fin m → Ω) => degIrr C)
      (fun C _ => (zero_le : (0 : ℕ∞) ≤ Var.degIrr C)) hCmemfinset

/-- V5f. A finite closed set has at most `deg Z` points. -/
theorem ncard_le_deg_of_finite {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) (hfin : Z.Finite) :
    (Z.ncard : ℕ∞) ≤ deg Z := by
  classical
  have hcomp := (components_finite hZ).1
  have hinj : Function.Injective (fun x : Fin m → Ω => ({x} : Set (Fin m → Ω))) := by
    intro x y h
    have h' : ({x} : Set (Fin m → Ω)) = {y} := h
    have hx : x ∈ ({y} : Set (Fin m → Ω)) := h' ▸ Set.mem_singleton x
    exact Set.mem_singleton_iff.mp hx
  have hcomp_eq : components Z = (fun x : Fin m → Ω => ({x} : Set (Fin m → Ω))) '' Z := by
    ext C
    constructor
    · intro hC
      obtain ⟨x, hxeq⟩ := irred_of_finite_is_singleton hC.2.1 (hfin.subset hC.1)
      refine ⟨x, ?_, hxeq.symm⟩
      have hxmem : x ∈ C := by rw [hxeq]; exact Set.mem_singleton x
      exact hC.1 hxmem
    · rintro ⟨x, hxZ, rfl⟩
      change ({x} : Set (Fin m → Ω)) ∈ components Z
      have hxcomp : x ∈ ⋃₀ components Z := by
        rw [← (components_finite hZ).2]
        exact hxZ
      rcases Set.mem_sUnion.mp hxcomp with ⟨C, hCcomp, hxC⟩
      obtain ⟨y, hyeq⟩ := irred_of_finite_is_singleton hCcomp.2.1 (hfin.subset hCcomp.1)
      have hxy : x = y := by
        rw [hyeq] at hxC
        exact hxC
      have hCeq : C = {x} := by rw [hyeq, hxy]
      rw [← hCeq]
      exact hCcomp
  have hdeg : deg Z = ((components Z).ncard : ℕ∞) := by
    rw [deg_eq_sum_toFinset hZ]
    have hterm : ∀ C ∈ hcomp.toFinset, degIrr C = 1 := by
      intro C hC
      obtain ⟨x, hxeq⟩ := irred_of_finite_is_singleton ((hcomp.mem_toFinset).mp hC).2.1
        (hfin.subset ((hcomp.mem_toFinset).mp hC).1)
      rw [hxeq]
      exact degIrr_singleton x
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Set.ncard_eq_toFinset_card _ hcomp]
  rw [hdeg]
  rw [show (Z.ncard : ℕ∞) = ((components Z).ncard : ℕ∞) by
    rw [hcomp_eq, Set.ncard_image_of_injective Z hinj]]


end DenisAxSchanuel.Var
