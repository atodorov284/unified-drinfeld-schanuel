module

public import UnifiedDrinfeldSchanuel.Lifting.VerticalL5a

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Vertical relations, part 2: L5-b (generic forms, bad loci, perfect closures)

Second part of the vertical-relations development, split from `Lifting/Vertical.lean` (release
10k-line cap): the L5-b1 tensor-quotient and equidimensionality helpers, L5-b2a hypersurface
images, L5-b2c perfect-closure and degree steps, the L5-d linear algebra and `l5b_generic_forms`.
Continued in `Lifting/VerticalL6.lean`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

section l5b1aTQSection

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-! Generic tensor-quotient helpers for the L5-b1a dimension step (`l5b1a_comp_dim`).
They identify `L ⊗[K] (K[σ] ⧸ P)` with `L[σ] ⧸ P L[σ]` and transport dimension and minimal
primes along it; kept generic so that no tensor-ring instance terms appear in the main proof. -/

/-- Coefficient extension `K[σ] → L[σ] → L[σ] ⧸ P L` as a `K`-algebra map (generic helper). -/
noncomputable def l5b1a_tqPhi (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L)) :=
  (Ideal.Quotient.mkₐ K _).comp (MvPolynomial.mapAlgHom (Algebra.ofId K L))

lemma l5b1a_tqPhi_apply (P : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    l5b1a_tqPhi K L σ P p = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K L) p) := rfl

lemma l5b1a_tqPhi_ker (P : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) (hp : p ∈ P) :
    l5b1a_tqPhi K L σ P p = 0 := by
  rw [l5b1a_tqPhi_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hp)

/-- The quotient `K[σ] ⧸ P → L[σ] ⧸ P L` (generic helper). -/
noncomputable def l5b1a_tqQ (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K ⧸ P →ₐ[K] MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L)) :=
  Ideal.Quotient.liftₐ P (l5b1a_tqPhi K L σ P) (fun p hp => l5b1a_tqPhi_ker P p hp)

lemma l5b1a_tqQ_mk (P : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    l5b1a_tqQ K L σ P (Ideal.Quotient.mk P p) = l5b1a_tqPhi K L σ P p := rfl

/-- Forward map `L ⊗[K] (K[σ] ⧸ P) → L[σ] ⧸ P L` (generic helper). -/
noncomputable def l5b1a_tqFwd (P : Ideal (MvPolynomial σ K)) :
    L ⊗[K] (MvPolynomial σ K ⧸ P) →ₐ[K]
      MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L)) :=
  Algebra.TensorProduct.lift
    ((Ideal.Quotient.mkₐ K _).comp (IsScalarTower.toAlgHom K L (MvPolynomial σ L)))
    (l5b1a_tqQ K L σ P)
    (fun _ _ => Commute.all _ _)

/-- The tensor generator `1 ⊗ (X i mod P)`. -/
noncomputable def l5b1a_tqX (P : Ideal (MvPolynomial σ K)) (i : σ) : L ⊗[K] (MvPolynomial σ K ⧸ P) :=
  1 ⊗ₜ[K] Ideal.Quotient.mk P (X i)

/-- `K`-algebra map `K[σ] → L ⊗[K] (K[σ] ⧸ P)`, `p ↦ 1 ⊗ p`. -/
noncomputable def l5b1a_tqG (P : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₐ[K] L ⊗[K] (MvPolynomial σ K ⧸ P) :=
  (Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ K P)

lemma l5b1a_tqG_eq_aeval (P : Ideal (MvPolynomial σ K)) :
    l5b1a_tqG (L := L) P = MvPolynomial.aeval (fun i => l5b1a_tqX (L := L) P i) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [l5b1a_tqG, l5b1a_tqX]

lemma l5b1a_tqG_apply (P : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    l5b1a_tqG (L := L) P p = 1 ⊗ₜ[K] Ideal.Quotient.mk P p := rfl

/-- Inverse map on `L[σ] ⧸ P L`. -/
noncomputable def l5b1a_tqInv (P : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L)) →+*
      L ⊗[K] (MvPolynomial σ K ⧸ P) := by
  have hle : P.map (MvPolynomial.map (algebraMap K L)) ≤
      RingHom.ker (MvPolynomial.aeval (R := L) (fun i => l5b1a_tqX (L := L) P i)).toRingHom := by
    refine Ideal.map_le_iff_le_comap.2 (fun p hp => ?_)
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show MvPolynomial.aeval (R := L) (fun i => l5b1a_tqX (L := L) P i)
      (MvPolynomial.map (algebraMap K L) p) = 0
    rw [MvPolynomial.aeval_map_algebraMap, ← l5b1a_tqG_eq_aeval, l5b1a_tqG_apply,
      (Ideal.Quotient.eq_zero_iff_mem.2 hp), TensorProduct.tmul_zero]
  exact Ideal.Quotient.lift _ (MvPolynomial.aeval (R := L) (fun i => l5b1a_tqX (L := L) P i)).toRingHom
    (fun a ha => RingHom.mem_ker.1 (hle ha))


lemma l5b1a_tqFwd_tmul_mk (P : Ideal (MvPolynomial σ K)) (a : L) (p : MvPolynomial σ K) :
    l5b1a_tqFwd (L := L) P (a ⊗ₜ[K] Ideal.Quotient.mk P p) =
      Ideal.Quotient.mk _ (MvPolynomial.C a * MvPolynomial.map (algebraMap K L) p) := by
  rw [l5b1a_tqFwd, Algebra.TensorProduct.lift_tmul, l5b1a_tqQ_mk, l5b1a_tqPhi_apply]
  show Ideal.Quotient.mk _ (MvPolynomial.C a) * Ideal.Quotient.mk _ _ = _
  rw [← map_mul]

lemma l5b1a_tqFwd_mk_X (P : Ideal (MvPolynomial σ K)) (i : σ) :
    l5b1a_tqFwd (L := L) P (l5b1a_tqX (L := L) P i) = Ideal.Quotient.mk _ (X i) := by
  rw [l5b1a_tqX, l5b1a_tqFwd_tmul_mk]
  simp

lemma l5b1a_tqFwd_tqG (P : Ideal (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    l5b1a_tqFwd (L := L) P (l5b1a_tqG (L := L) P p) = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K L) p) := by
  rw [l5b1a_tqG_apply, l5b1a_tqFwd_tmul_mk]
  simp

lemma l5b1a_tqInv_mk (P : Ideal (MvPolynomial σ K)) (q : MvPolynomial σ L) :
    l5b1a_tqInv (L := L) P (Ideal.Quotient.mk _ q) =
      MvPolynomial.aeval (R := L) (fun i => l5b1a_tqX (L := L) P i) q := by
  rfl

lemma l5b1a_tqFwd_tmul_one (P : Ideal (MvPolynomial σ K)) (a : L) :
    l5b1a_tqFwd (L := L) P (a ⊗ₜ[K] (1 : MvPolynomial σ K ⧸ P)) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) := by
  have h1 : (1 : MvPolynomial σ K ⧸ P) = Ideal.Quotient.mk P 1 := rfl
  rw [h1, l5b1a_tqFwd_tmul_mk]
  simp

lemma l5b1a_tqFwd_inv (P : Ideal (MvPolynomial σ K)) :
    (l5b1a_tqFwd (L := L) P).toRingHom.comp (l5b1a_tqInv (L := L) P) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    show l5b1a_tqFwd (L := L) P (l5b1a_tqInv (L := L) P (Ideal.Quotient.mk _ (MvPolynomial.C a))) =
      Ideal.Quotient.mk _ (MvPolynomial.C a)
    rw [l5b1a_tqInv_mk, MvPolynomial.aeval_C]
    exact l5b1a_tqFwd_tmul_one P a
  · intro i
    show l5b1a_tqFwd (L := L) P (l5b1a_tqInv (L := L) P (Ideal.Quotient.mk _ (X i))) =
      Ideal.Quotient.mk _ (X i)
    rw [l5b1a_tqInv_mk, MvPolynomial.aeval_X, l5b1a_tqFwd_mk_X]


/-- Generic extensionality for ring homomorphisms out of `L ⊗[K] A`. -/
lemma l5b1a_tq_ringHom_ext {K L A C : Type*} [Field K] [Field L] [Algebra K L] [CommRing A]
    [Algebra K A] [Semiring C] {f g : L ⊗[K] A →+* C}
    (h1 : f.comp Algebra.TensorProduct.includeLeftRingHom =
      g.comp Algebra.TensorProduct.includeLeftRingHom)
    (h2 : f.comp (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom =
      g.comp (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A).toRingHom) : f = g :=
  Algebra.TensorProduct.ringHom_ext h1 h2

lemma l5b1a_tqInv_fwd (P : Ideal (MvPolynomial σ K)) :
    (l5b1a_tqInv (L := L) P).comp (l5b1a_tqFwd (L := L) P).toRingHom =
      RingHom.id (L ⊗[K] (MvPolynomial σ K ⧸ P)) := by
  refine l5b1a_tq_ringHom_ext (C := L ⊗[K] (MvPolynomial σ K ⧸ P)) ?_ ?_
  · apply RingHom.ext
    intro a
    show l5b1a_tqInv (L := L) P (l5b1a_tqFwd (L := L) P (a ⊗ₜ[K] (1 : MvPolynomial σ K ⧸ P))) = a ⊗ₜ[K] 1
    rw [l5b1a_tqFwd_tmul_one, l5b1a_tqInv_mk, MvPolynomial.aeval_C]
    rfl
  · apply RingHom.ext
    intro q
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    show l5b1a_tqInv (L := L) P (l5b1a_tqFwd (L := L) P (1 ⊗ₜ[K] Ideal.Quotient.mk P q)) =
      1 ⊗ₜ[K] Ideal.Quotient.mk P q
    rw [l5b1a_tqFwd_tmul_mk, l5b1a_tqInv_mk, MvPolynomial.C_1, one_mul, MvPolynomial.aeval_map_algebraMap,
      ← l5b1a_tqG_eq_aeval, l5b1a_tqG_apply]

/-- The isomorphism `L ⊗[K] (K[σ] ⧸ P) ≃ L[σ] ⧸ P L` (generic helper). -/
noncomputable def l5b1a_tqEquiv (P : Ideal (MvPolynomial σ K)) :
    L ⊗[K] (MvPolynomial σ K ⧸ P) ≃+*
      MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L)) :=
  RingEquiv.ofRingHom (l5b1a_tqFwd (L := L) P).toRingHom (l5b1a_tqInv (L := L) P) (l5b1a_tqFwd_inv P) (l5b1a_tqInv_fwd P)

/-- Generic transport of minimal primes along a ring isomorphism. -/
lemma l5b1a_tq_minimal_transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (Q₂ : Ideal S) [Q₂.IsPrime]
    (hmin : ∀ y : Ideal S, y.IsPrime → y ≤ Q₂ → y = Q₂) :
    Q₂.comap e.toRingHom ∈ minimalPrimes R := by
  rw [minimalPrimes_eq_minimals]
  show Minimal Ideal.IsPrime (Q₂.comap e.toRingHom)
  refine ⟨inferInstance, fun y hy hyle => ?_⟩
  haveI : (y.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  have hy2le : y.map e.toRingHom ≤ Q₂ := Ideal.map_le_iff_le_comap.2 hyle
  have hJ : y.map e.toRingHom = Q₂ := hmin _ inferInstance hy2le
  have hyQ : y = Q₂.comap e.toRingHom := by
    rw [← hJ]
    exact (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm
  exact hyQ.symm.le

/-- Generic: the quotient of `R` by the contraction of an ideal along an isomorphism. -/
lemma l5b1a_tq_dim_iso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (Q₂ : Ideal S) :
    ringKrullDim (R ⧸ Q₂.comap e.toRingHom) = ringKrullDim (S ⧸ Q₂) :=
  ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ Q₂ e
    (Ideal.map_comap_of_surjective _ e.surjective Q₂).symm)

/-- Generic: dimension of `(L ⊗[K] A) ⧸ Q` for a minimal prime `Q` is `dim A` when `A` is a
finitely generated domain. -/
lemma l5b1a_tq_dim_tensor {K L A : Type*} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] (Q' : Ideal (L ⊗[K] A))
    (hQ' : Q' ∈ minimalPrimes (L ⊗[K] A)) :
    ringKrullDim ((L ⊗[K] A) ⧸ Q') = ringKrullDim A := by
  rw [Ideal.ringKrullDim_quotient_tensorProduct_of_mem_minimalPrimes Q' hQ']
  have hm := Ideal.comap_includeRight_mem_minimalPrimes Q' hQ'
  rw [IsDomain.minimalPrimes_eq_singleton_bot] at hm
  rw [show Q'.comap Algebra.TensorProduct.includeRight = ⊥ from hm]
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)

/-- Generic core: for a ring isomorphism `e : L ⊗[K] A ≃+* S` and a prime `Q₂` of `S` minimal
among primes of `S`, `dim (S ⧸ Q₂) = dim A` for a finitely generated domain `A`. -/
lemma l5b1a_tq_core {K L A S : Type*} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] [CommRing S] (e : L ⊗[K] A ≃+* S) (Q₂ : Ideal S)
    [Q₂.IsPrime] (hmin : ∀ y : Ideal S, y.IsPrime → y ≤ Q₂ → y = Q₂) :
    ringKrullDim (S ⧸ Q₂) = ringKrullDim A := by
  rw [← l5b1a_tq_dim_iso e Q₂, l5b1a_tq_dim_tensor _ (l5b1a_tq_minimal_transport e Q₂ hmin)]

/-- Generic dimension identity: for `K ⊆ L`, a prime `P` of `K[σ]` and a prime `Q` of `L[σ]`
containing `P L[σ]` and minimal over it, `dim L[σ]/Q = dim K[σ]/P`. -/
theorem l5b1a_tq_ringKrullDim [Finite σ] (P : Ideal (MvPolynomial σ K)) (hP : P.IsPrime)
    (Q : Ideal (MvPolynomial σ L)) (hQ : Q.IsPrime)
    (hPQ : P.map (MvPolynomial.map (algebraMap K L)) ≤ Q)
    (hmin : ∀ Q' : Ideal (MvPolynomial σ L), Q'.IsPrime →
        P.map (MvPolynomial.map (algebraMap K L)) ≤ Q' → Q' ≤ Q → Q' = Q) :
    ringKrullDim (MvPolynomial σ L ⧸ Q) = ringKrullDim (MvPolynomial σ K ⧸ P) := by
  have hQ₂ : (Q.map (Ideal.Quotient.mk (P.map (MvPolynomial.map (algebraMap K L))))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  have hmin₂ : ∀ y : Ideal (MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L))),
      y.IsPrime → y ≤ Q.map (Ideal.Quotient.mk _) → y = Q.map (Ideal.Quotient.mk _) := by
    intro y hy hyle
    have hzQ : y.comap (Ideal.Quotient.mk _) = Q := by
      refine hmin _ (Ideal.comap_isPrime _ _) ?_ ?_
      · intro p hp
        show Ideal.Quotient.mk _ p ∈ y
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hp]
        exact Ideal.zero_mem _
      · exact (Ideal.comap_mono hyle).trans (le_of_eq (Ideal.comap_map_mk hPQ))
    calc y = Ideal.map (Ideal.Quotient.mk _) (y.comap (Ideal.Quotient.mk _)) :=
          (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective y).symm
      _ = Ideal.map (Ideal.Quotient.mk _) Q := by rw [hzQ]
  calc ringKrullDim (MvPolynomial σ L ⧸ Q)
      = ringKrullDim ((MvPolynomial σ L ⧸ P.map (MvPolynomial.map (algebraMap K L))) ⧸
          Q.map (Ideal.Quotient.mk _)) :=
        (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)).symm
    _ = ringKrullDim (MvPolynomial σ K ⧸ P) :=
        l5b1a_tq_core (l5b1a_tqEquiv (L := L) P) _ hmin₂

end l5b1aTQSection

/-- L5-b1a helper (dimension of a component through the generic prime). Let `P ⊆ F[Y]` be the
prime of `l5b1a_generic_prime` and `Q ⊆ Ω[Y]` a prime over the equations, minimal among such
primes. Then `dim (Ω[Y]/Q) = dim (F[Y]/P)`. Route (Tau Ceti): `Ω ⊗_F (F[Y]/J) ≅ Ω[Y]/J_Ω`
(`quotIdealMapEquivTensorQuot`, `algebraTensorAlgEquiv`), so `Q` is a minimal prime of
`Ω ⊗_F A` with `A = F[Y]/J`; `Ideal.ringKrullDim_quotient_tensorProduct_of_mem_minimalPrimes`
(Tau Ceti, `TauCeti/RingTheory/KrullDimension/Equidimensional.lean`) gives
`dim (Ω ⊗ A)/Q = dim A/(Q ∩ A)`, and `Q ∩ A` is a minimal prime of `A`
(`Q.comap_includeRight_mem_minimalPrimes`). Since `P/J` is the unique minimal prime of `A`
(`J ≤ P ≤ √J`, `P` prime), `Q ∩ A = P/J`. Here `Q` is minimal over `P L[σ]` as well, since
`P ≤ √J` gives `P L[σ] ⊆ √(J L[σ]) ⊆ Q`; the identification is `l5b1a_tq_ringKrullDim`. -/
theorem l5b1a_comp_dim (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    {P : Ideal (MvPolynomial (Fin S.D) (l5bField S V))} (hP : P.IsPrime)
    (hJP : Ideal.span (Set.range fun i => l5bToK S V (E i)) ≤ P)
    (hPJ : P ≤ (Ideal.span (Set.range fun i => l5bToK S V (E i))).radical)
    {Q : Ideal (MvPolynomial (Fin S.D) (l5bOmega S V))} (hQ : Q.IsPrime)
    (hQJ : Ideal.span (Set.range (l5bGenEq S V E)) ≤ Q)
    (hQmin : ∀ Q' : Ideal (MvPolynomial (Fin S.D) (l5bOmega S V)), Q'.IsPrime →
        Ideal.span (Set.range (l5bGenEq S V E)) ≤ Q' → Q' ≤ Q → Q' = Q) :
    ringKrullDim (MvPolynomial (Fin S.D) (l5bOmega S V) ⧸ Q) =
      ringKrullDim (MvPolynomial (Fin S.D) (l5bField S V) ⧸ P) := by
  have hspan : Ideal.span (Set.range (l5bGenEq S V E)) =
      (Ideal.span (Set.range fun i => l5bToK S V (E i))).map
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hPQ : P.map (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) ≤ Q := by
    refine Ideal.map_le_iff_le_comap.2 (fun p hp => ?_)
    obtain ⟨n, hn⟩ := hPJ hp
    have h2 : MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (p ^ n) ∈
        Ideal.span (Set.range (l5bGenEq S V E)) := by
      rw [hspan]
      exact Ideal.mem_map_of_mem _ hn
    rw [map_pow] at h2
    exact hQ.mem_of_pow_mem n (hQJ h2)
  refine l5b1a_tq_ringKrullDim P hP Q hQ hPQ ?_
  intro Q' hQ'prime hPQ' hQ'le
  refine hQmin Q' hQ'prime ?_ hQ'le
  rw [hspan]
  exact (Ideal.map_mono hJP).trans hPQ'

/-- L5-b1a-i (nonemptiness of the geometric generic fibre). Since `W` dominates
`V × 𝔸^{h+1}`, the coordinate ring of `W` is a domain containing `𝔽[V][t]`, so its localisation
at `𝔽[V][t] \ {0}` is nonzero; a point over `Ω = AlgebraicClosure F` then exists by the
Nullstellensatz. -/
theorem l5b1a_nonempty (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    (l5bGen S V E).Nonempty := by
  obtain ⟨P, hP, hJP, -⟩ :=
    l5b1a_generic_prime S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  have hJ : Ideal.span (Set.range fun i => l5bToK S V (E i)) ≠ ⊤ := by
    intro h
    have h' := hJP
    rw [h] at h'
    exact hP.ne_top (eq_top_iff.2 h')
  have hmap := l5b1a_map_ne_top S V hJ
  have hspan : Ideal.span (Set.range (l5bGenEq S V E)) =
      (Ideal.span (Set.range fun i => l5bToK S V (E i))).map
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← hspan] at hmap
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hmap
  obtain ⟨x, rfl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 hm
  refine ⟨x, ?_⟩
  rw [l5bGen, MvPolynomial.mem_zeroLocus_iff]
  intro p hp
  have hpx := hle hp
  rwa [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpx

/-- L5-b1a-ii (equidimensionality of the geometric generic fibre). The generic fibre of the
integral variety `W` over the integral base is integral over `F = 𝔽(V)(t,z)`, and its base change
to the algebraic closure `Ω` is pure-dimensional (TauCeti
`isPureDimensional_primeSpectrum_tensorProduct_iff`, `Equidimensional.lean`). Hence every
irreducible component of `l5bGen S V E` has the full dimension of the fibre. -/
theorem l5b1a_equidim (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = Var.dim (l5bGen S V E) := by
  obtain ⟨P, hP, hJP, hPJ⟩ :=
    l5b1a_generic_prime S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  have hZc : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) (l5bGen S V E) := ⟨_, rfl⟩
  have hne := l5b1a_nonempty S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  obtain ⟨C0, hC0, hdimZ⟩ := Var.exists_component_dim_eq hZc hne
  have key : ∀ D ∈ Var.components (l5bGen S V E),
      Var.dim D = ringKrullDim (MvPolynomial (Fin S.D) (l5bField S V) ⧸ P) := by
    intro D hD
    obtain ⟨hDp, hDle, hDmin⟩ := l5b1a_comp_minimal S (E := E) hD
    exact l5b1a_comp_dim S hP hJP hPJ hDp hDle hDmin
  intro C hC
  rw [key C hC, ← hdimZ, key C0 hC0]

/-- L5-b1a (pure-dimensional generic fibre, split from `l5b_generic_fibre`). The geometric
generic fibre is nonempty and every component has dimension `μ`. Assembled from
`l5b1a_nonempty`, `l5b1a_equidim` and `l5b1_fibre_dim`. -/
theorem l5b1_pure (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    (l5bGen S V E).Nonempty ∧
      (∀ C ∈ Var.components (l5bGen S V E), Var.dim C =
        (μ : WithBot ℕ∞)) := by
  refine ⟨l5b1a_nonempty S hV hW hsub hdom hdim hH hEvan hEdeg hWzero, fun C hC => ?_⟩
  have hfib := l5b1_fibre_dim S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  rw [l5b1a_equidim S hV hW hsub hdom hdim hH hEvan hEdeg hWzero C hC, hfib]

/-- L5-b1b (degree of the generic fibre, split from `l5b_generic_fibre`). The geometric generic
fibre is a linear section of `W` after base change to `Ω`, so its degree is at most `deg W ≤ H`. -/
theorem l5b1_deg (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    Var.deg (l5bGen S V E) ≤ (H : ℕ∞) := by
  classical
  let I : Ideal (MvPolynomial (Fin S.NN) 𝔽) := Ideal.span (Set.range E)
  let Z : Set (Fin S.NN → l5bOmega S V) :=
    MvPolynomial.zeroLocus (l5bOmega S V) I
  let A : AffineSubspace (l5bOmega S V) (Fin S.NN → l5bOmega S V) := l5bBaseAffine S V
  let Sset : Set (Fin S.NN → l5bOmega S V) := Z ∩ (A : Set (Fin S.NN → l5bOmega S V))
  have hZcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) Z :=
    l5b_zeroLocus_span_closed S V E
  have hAcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V)
      (A : Set (Fin S.NN → l5bOmega S V)) := l5b_baseAffine_closed S V
  have hScl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) Sset :=
    l5b_isClosedOver_inter hZcl hAcl
  have hRcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) (l5bGen S V E) :=
    ⟨Ideal.span (Set.range (l5bGenEq S V E)), rfl⟩
  have hdeg_proj : Var.deg (l5bGen S V E) ≤ Var.deg Sset := by
    have h := Var.deg_closure_image_le (Ω := l5bOmega S V) (m := S.NN) (k := S.D)
      hScl (l5bProjLin S (l5bOmega S V)).toAffineMap
    have himg : (l5bProjLin S (l5bOmega S V)).toAffineMap '' Sset =
        l5bGen S V E := by
      simpa [Sset, Z, A, I] using l5bProj_image_section S V E
    rw [himg] at h
    rw [zeroLocus_vanishingIdeal_eq_of_isClosed hRcl] at h
    exact h
  have hdeg_embed : Var.deg Sset ≤ Var.deg (l5bGen S V E) := by
    have h := Var.deg_closure_image_le (Ω := l5bOmega S V) (m := S.D) (k := S.NN)
      hRcl (l5bEmbedAffine S V)
    have himg : l5bEmbedAffine S V '' l5bGen S V E = Sset := by
      simpa [Sset, Z, A, I] using l5bEmbed_image_gen S V E
    rw [himg] at h
    rw [zeroLocus_vanishingIdeal_eq_of_isClosed hScl] at h
    exact h
  have hdeg_inter : Var.deg Sset ≤ Var.deg Z := by
    have h := Var.deg_inter_affineSubspace_le (Ω := l5bOmega S V) (m := S.NN) hZcl A
    simpa [Sset] using h
  have hdegZ : Var.deg Z ≤ (H : ℕ∞) := by
    have hI : I = Ideal.span (Set.range E) := rfl
    calc Var.deg Z = Var.deg (MvPolynomial.zeroLocus M I) := by
          exact (deg_zeroLocus_eq_of_isAlgClosed (F := 𝔽) (M := M)
            (Ω := l5bOmega S V) I).symm
      _ = Var.deg W := by
          rw [show MvPolynomial.zeroLocus M I = W from hWzero.symm]
      _ ≤ (H : ℕ∞) := hH
  calc Var.deg (l5bGen S V E) = Var.deg Sset := le_antisymm hdeg_proj hdeg_embed
    _ ≤ Var.deg Z := hdeg_inter
    _ ≤ (H : ℕ∞) := hdegZ

/-- L5-b0 (generic-fibre geometry). The geometric generic fibre `R` of `W` over
`Ω = AlgebraicClosure F` is nonempty, all its components have dimension `μ`, and
`deg R ≤ deg W ≤ H`. -/
theorem l5b_generic_fibre (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    (l5bGen S V E).Nonempty ∧
      (∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞)) ∧
      Var.deg (l5bGen S V E) ≤ (H : ℕ∞) := by
  obtain ⟨hne, hpure⟩ := l5b1_pure S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  exact ⟨hne, hpure, l5b1_deg S hV hW hsub hdom hdim hH hEvan hEdeg hWzero⟩

/-- Geometric separating condition for a linear coordinate matrix over `Ω`, used to split
`l5b_generic_forms`: every component of the generic fibre projects to a hypersurface whose
reduced equation has nonzero derivative in the last coordinate. -/
def l5b2Separating (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bOmega S V)) : Prop :=
  Matrix.det L ≠ 0 ∧
  ∀ C ∈ Var.components (l5bGen S V E), ∀ j : Fin (S.D - μ),
    ∃ g : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
      g ≠ 0 ∧
      (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) ∧
      (∀ h : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
        (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) ∧
      (∃ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y)
        (MvPolynomial.pderiv (l5bLast μ) g) ≠ 0)

/-- L5-b2a1 (integral projection). For a matrix `L` of linear forms, `C` is integral over the
first `μ` forms: every coordinate of `C` satisfies a monic relation whose coefficients are
polynomials in `ℓ_1,…,ℓ_μ` (`ℓ_a(y) = ∑_k L_{a,k} y_k`). This is the Noether position used in
`l5b2a1_finite_open`. -/
def l5b2a1_IntegralProj {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D) (C : Set (Fin D → Ω))
    (L : Matrix (Fin D) (Fin D) Ω) : Prop :=
  ∀ k : Fin D, ∃ (n : ℕ) (a : Fin n → MvPolynomial (Fin μ) Ω), ∀ y ∈ C,
    y k ^ n + ∑ i : Fin n,
      MvPolynomial.eval (fun b : Fin μ => l5bCoordVal L y (l5bII hμ b)) (a i) * y k ^ (i : ℕ) = 0

set_option maxHeartbeats 4000000 in
/-- L5-b2a1(a) (generic finiteness, Noether position). For an irreducible `C` of dimension `μ`
over the algebraically closed `Ω`, a nonzero polynomial `A` in the entries of `L` such that
`A(L) ≠ 0` makes the projection to the first `μ` linear forms finite, in the form
`l5b2a1_IntegralProj`. Cf. `exists_linear_noether_position` in `Varieties/Degree.lean`. -/
theorem l5b2a1_finite_open {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (C : Set (Fin D → Ω)) (hC : Var.IsIrredOver Ω Ω C) (hCdim : Var.dim C = (μ : WithBot ℕ∞)) :
    ∃ A : MvPolynomial (Fin D × Fin D) Ω, A ≠ 0 ∧
      ∀ L : Matrix (Fin D) (Fin D) Ω,
        MvPolynomial.eval (fun ij : Fin D × Fin D => L ij.1 ij.2) A ≠ 0 →
        l5b2a1_IntegralProj hμ C L := by
  classical
  let A0 : Type _ := MvPolynomial (Fin D) Ω
  let I : Ideal A0 := MvPolynomial.vanishingIdeal Ω C
  have hIprime : I.IsPrime := hC.2.2
  haveI : I.IsPrime := hIprime
  let B := A0 ⧸ I
  haveI : IsDomain B := Ideal.Quotient.isDomain I
  let qm : A0 →ₐ[Ω] B := Ideal.Quotient.mkₐ Ω I
  let x : Fin D → B := fun k => qm (MvPolynomial.X k)
  have haeval : MvPolynomial.aeval (R := Ω) x = qm := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [x]
  have hfin : (MvPolynomial.aeval (R := Ω) x).Finite := by
    refine RingHom.Finite.of_surjective (MvPolynomial.aeval (R := Ω) x).toRingHom ?_
    rw [haeval]
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    exact ⟨p, rfl⟩
  let R : Type _ := MvPolynomial (Fin μ × Fin D) Ω
  let F : Type _ := Fgen Ω μ D
  have hgen : (MvPolynomial.aeval (R := F)
      (lamF (K := Ω) x (genMatrix Ω μ D))).Finite :=
    DenisAxSchanuel.generic_finite_aux D (K := Ω) (B := B) μ (by simpa [B, I, Var.dim] using hCdim) x hfin
  have hrel : ∀ k : Fin D,
      ∃ (q : Polynomial (MvPolynomial (Fin μ) R)) (b : R) (n : ℕ),
        b ≠ 0 ∧ q.coeff n = MvPolynomial.C b ∧ (∀ i, n < i → q.coeff i = 0) ∧
        (∀ y ∈ C, Polynomial.eval₂ (MvPolynomial.aeval (R := R)
            (fun a : Fin μ => ∑ l : Fin D, MvPolynomial.X (a, l) * MvPolynomial.C (y l))).toRingHom
            (MvPolynomial.C (y k)) q = 0) := by
    intro k
    let z : F ⊗[Ω] B := (1 : F) ⊗ₜ[Ω] x k
    obtain ⟨p, hpmonic, hpzero⟩ := hgen.to_isIntegral z
    let Sloc := MvPolynomial (Fin μ) F
    let Rloc := MvPolynomial (Fin μ) R
    let Mloc : Submonoid Rloc := (nonZeroDivisors R).map (MvPolynomial.C (σ := Fin μ))
    letI : Algebra Rloc Sloc := MvPolynomial.algebraMvPolynomial (R := R) (S := F) (σ := Fin μ)
    haveI hLoc : IsLocalization Mloc Sloc :=
      MvPolynomial.isLocalization (σ := Fin μ) (R := R) (S := F) (M := nonZeroDivisors R)
    let qpoly : Polynomial Rloc := IsLocalization.integerNormalization Mloc p
    obtain ⟨b, hbM, hqspec⟩ := IsLocalization.integerNormalization_spec Mloc p
    obtain ⟨b0, hb0, hbEq⟩ := hbM
    have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
    have hbEq' : b = MvPolynomial.C b0 := hbEq.symm
    have hqspec' : qpoly.map (algebraMap Rloc Sloc) =
        (MvPolynomial.C b0 : Rloc) • p := by
      simpa [hbEq'] using hqspec
    have hinj : Function.Injective (algebraMap Rloc Sloc) := by
      apply IsLocalization.injective (M := Mloc) (S := Sloc)
      rintro x ⟨b0', hb0', rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero
        (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero hb0'))
    let n : ℕ := p.natDegree
    have hpcoeff : p.coeff n = 1 := hpmonic.coeff_natDegree
    have hqcoeff_n : qpoly.coeff n = MvPolynomial.C b0 := by
      apply hinj
      have h := congrArg (fun r : Polynomial Sloc => r.coeff n) hqspec'
      rw [Polynomial.coeff_map] at h
      rw [Algebra.smul_def] at h
      have hC : algebraMap Rloc (Polynomial Sloc) (MvPolynomial.C b0) =
          Polynomial.C (MvPolynomial.C (algebraMap R F b0)) := by
        rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
      rw [hC, Polynomial.coeff_C_mul, hpcoeff, mul_one] at h
      have hR : (MvPolynomial.C (algebraMap R F b0) : Sloc) =
          algebraMap Rloc Sloc (MvPolynomial.C b0) := by
        rw [MvPolynomial.algebraMap_def, MvPolynomial.map_C]
      rwa [hR] at h
    have hq_gt : ∀ i, n < i → qpoly.coeff i = 0 := by
      intro i hi
      apply hinj
      have h := congrArg (fun r : Polynomial Sloc => r.coeff i) hqspec'
      rw [Polynomial.coeff_map] at h
      rw [Algebra.smul_def] at h
      have hC : algebraMap Rloc (Polynomial Sloc) (MvPolynomial.C b0) =
          Polynomial.C (MvPolynomial.C (algebraMap R F b0)) := by
        rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
      have hpi : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hC, Polynomial.coeff_C_mul, hpi, mul_zero] at h
      simpa using h
    -- evaluation relation in R
    have heval_rel : ∀ y ∈ C, Polynomial.eval₂ (MvPolynomial.aeval (R := R)
        (fun a : Fin μ => ∑ l : Fin D, MvPolynomial.X (a, l) * MvPolynomial.C (y l))).toRingHom
        (MvPolynomial.C (y k)) qpoly = 0 := by
      intro y hy
      let evB : A0 →ₐ[Ω] Ω := MvPolynomial.aeval (R := Ω) y
      have hker : ∀ r ∈ I, evB r = 0 := by
        intro r hr
        have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hr) y hy
        change MvPolynomial.eval y r = 0 at h
        change MvPolynomial.aeval (R := Ω) y r = 0
        rw [MvPolynomial.aeval_eq_eval]
        exact h
      let evy : B →ₐ[Ω] Ω := Ideal.Quotient.liftₐ I evB hker
      have hevy_all : ∀ l : Fin D, evy (x l) = y l := by
        intro l
        change (Ideal.Quotient.lift I (evB : A0 →+* Ω) hker)
          (Ideal.Quotient.mk I (MvPolynomial.X l)) = y l
        change evB (MvPolynomial.X l) = y l
        exact MvPolynomial.aeval_X y l
      let evTensor : F ⊗[Ω] B →ₐ[Ω] F :=
        Algebra.TensorProduct.lift (AlgHom.id Ω F)
          ((Algebra.ofId Ω F).comp evy) (fun _ _ => Commute.all _ _)
      have hevz : evTensor z = algebraMap Ω F (y k) := by
        change evTensor ((1 : F) ⊗ₜ[Ω] x k) = _
        rw [Algebra.TensorProduct.lift_tmul]
        simp [hevy_all k]
      let lam : Fin μ → F ⊗[Ω] B := lamF (K := Ω) x (genMatrix Ω μ D)
      let g : Rloc →+* F ⊗[Ω] B :=
        (MvPolynomial.aeval (R := F) lam).toRingHom.comp (algebraMap Rloc Sloc)
      let lamY : Fin μ → R := fun a => ∑ l : Fin D,
        MvPolynomial.X (a, l) * MvPolynomial.C (y l)
      let coeffHom : Rloc →+* F :=
        (algebraMap R F).comp (MvPolynomial.aeval (R := R) lamY).toRingHom
      have hcoeff : evTensor.toRingHom.comp g = coeffHom := by
        apply MvPolynomial.ringHom_ext (R := R)
        · intro a
          change evTensor ((MvPolynomial.aeval (R := F) lam).toRingHom
            ((algebraMap Rloc Sloc) (MvPolynomial.C a))) =
            (algebraMap R F) ((MvPolynomial.aeval (R := R) lamY).toRingHom
              (MvPolynomial.C a))
          have h1 : (algebraMap Rloc Sloc) (MvPolynomial.C a) =
              MvPolynomial.C (algebraMap R F a) := by
            rw [MvPolynomial.algebraMap_def, MvPolynomial.map_C]
          rw [h1]
          change evTensor ((MvPolynomial.aeval (R := F) lam)
            (MvPolynomial.C (algebraMap R F a))) =
            (algebraMap R F) ((MvPolynomial.aeval (R := R) lamY)
              (MvPolynomial.C a))
          rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          simp only [Algebra.algebraMap_self_apply]
          change evTensor (algebraMap F (F ⊗[Ω] B) (algebraMap R F a)) = algebraMap R F a
          rw [Algebra.TensorProduct.algebraMap_apply]
          change (Algebra.TensorProduct.lift (AlgHom.id Ω F)
            ((Algebra.ofId Ω F).comp evy) (fun _ _ => Commute.all _ _))
            ((algebraMap F F (algebraMap R F a)) ⊗ₜ[Ω] (1 : B)) = algebraMap R F a
          rw [Algebra.algebraMap_self_apply, Algebra.TensorProduct.lift_tmul]
          simp
        · intro a
          change evTensor ((MvPolynomial.aeval (R := F) lam).toRingHom
            ((algebraMap Rloc Sloc) (MvPolynomial.X a))) =
            (algebraMap R F) ((MvPolynomial.aeval (R := R) lamY).toRingHom
              (MvPolynomial.X a))
          have h1 : (algebraMap Rloc Sloc) (MvPolynomial.X a) =
              MvPolynomial.X a := by
            rw [MvPolynomial.algebraMap_def, MvPolynomial.map_X]
          rw [h1]
          change evTensor ((MvPolynomial.aeval (R := F) lam) (MvPolynomial.X a)) =
            (algebraMap R F) ((MvPolynomial.aeval (R := R) lamY) (MvPolynomial.X a))
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          change evTensor (∑ l : Fin D, genMatrix Ω μ D a l • ((1 : F) ⊗ₜ[Ω] x l)) =
            (algebraMap R F) (∑ l : Fin D,
              MvPolynomial.X (a, l) * MvPolynomial.C (y l))
          have hsumR : (algebraMap R F) (∑ l : Fin D,
              MvPolynomial.X (a, l) * MvPolynomial.C (y l)) =
              ∑ l : Fin D,
                (algebraMap R F) (MvPolynomial.X (a, l) * MvPolynomial.C (y l)) := by
            rw [map_sum]
          have hsumL : evTensor (∑ l : Fin D,
              genMatrix Ω μ D a l • ((1 : F) ⊗ₜ[Ω] x l)) =
              ∑ l : Fin D,
                evTensor (genMatrix Ω μ D a l • ((1 : F) ⊗ₜ[Ω] x l)) := by
            rw [map_sum]
          rw [hsumR, hsumL]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          rw [← TensorProduct.tmul_eq_smul_one_tmul (R := Ω) (S := F)
            (genMatrix Ω μ D a l) (x l)]
          change (Algebra.TensorProduct.lift (AlgHom.id Ω F)
            ((Algebra.ofId Ω F).comp evy) (fun _ _ => Commute.all _ _))
            (genMatrix Ω μ D a l ⊗ₜ[Ω] x l) =
            (algebraMap R F) (MvPolynomial.X (a, l)) *
              (algebraMap R F) (MvPolynomial.C (y l))
          rw [Algebra.TensorProduct.lift_tmul]
          have hCmap : (algebraMap R F) (MvPolynomial.C (y l)) =
              algebraMap Ω F (y l) := by
            rw [MvPolynomial.C_eq_algebraMap]
            exact IsScalarTower.algebraMap_apply Ω R F (y l)
          change genMatrix Ω μ D a l * algebraMap Ω F (evy (x l)) =
            (algebraMap R F) (MvPolynomial.X (a, l)) *
              (algebraMap R F) (MvPolynomial.C (y l))
          rw [hevy_all l, hCmap]
          rfl
      have hEval : Polynomial.eval₂ g z qpoly = 0 := by
        have h := congrArg (fun r : Polynomial Sloc =>
          Polynomial.eval₂ (MvPolynomial.aeval (R := F) lam).toRingHom z r) hqspec'
        rw [Polynomial.eval₂_map] at h
        have hrhs : Polynomial.eval₂ (MvPolynomial.aeval (R := F) lam).toRingHom z
            ((MvPolynomial.C b0 : Rloc) • p) = 0 := by
          rw [Algebra.smul_def]
          have hC : algebraMap Rloc (Polynomial Sloc) (MvPolynomial.C b0) =
              Polynomial.C (MvPolynomial.C (algebraMap R F b0)) := by
            rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
          rw [hC, Polynomial.eval₂_mul, Polynomial.eval₂_C, hpzero, mul_zero]
        rw [hrhs] at h
        exact h
      have h2 : Polynomial.eval₂ (evTensor.toRingHom.comp g) (evTensor z) qpoly = 0 := by
        have h := congrArg evTensor.toRingHom hEval
        rwa [Polynomial.hom_eval₂ (f := g) (x := z) (g := evTensor.toRingHom)] at h
      rw [hcoeff, hevz] at h2
      have h3 : (algebraMap R F) (Polynomial.eval₂
          (MvPolynomial.aeval (R := R) lamY).toRingHom (MvPolynomial.C (y k)) qpoly) = 0 := by
        have hhom : (algebraMap R F) (Polynomial.eval₂
            (MvPolynomial.aeval (R := R) lamY).toRingHom
            (MvPolynomial.C (y k)) qpoly) =
            Polynomial.eval₂ ((algebraMap R F).comp
              (MvPolynomial.aeval (R := R) lamY).toRingHom)
              ((algebraMap R F) (MvPolynomial.C (y k))) qpoly :=
          Polynomial.hom_eval₂ (p := qpoly)
            (f := (MvPolynomial.aeval (R := R) lamY).toRingHom)
            (x := MvPolynomial.C (y k)) (g := algebraMap R F)
        rw [hhom]
        exact h2
      exact IsFractionRing.injective R F (by simpa using h3)
    refine ⟨qpoly, b0, n, hb0_ne, hqcoeff_n, hq_gt, heval_rel⟩
  choose qf bf nf hbf0 hqcoeff hqgt hqeval using hrel
  let A : MvPolynomial (Fin D × Fin D) Ω :=
    MvPolynomial.rename (fun il : Fin μ × Fin D => (l5bII hμ il.1, il.2))
      (∏ k : Fin D, bf k)
  have hAne : A ≠ 0 := by
    intro hA0
    have hrinj : Function.Injective
        (fun il : Fin μ × Fin D => (l5bII hμ il.1, il.2)) := by
      intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      have h1' : (l5bII hμ a.1) = (l5bII hμ b.1) := h1
      have h1'' : a.1 = b.1 := by
        apply Fin.ext
        have := congrArg Fin.val h1'
        simpa [l5bII] using this
      exact Prod.ext h1'' h2
    have h0 : (MvPolynomial.rename (fun il : Fin μ × Fin D => (l5bII hμ il.1, il.2))
        (∏ k : Fin D, bf k) : MvPolynomial (Fin D × Fin D) Ω) = 0 := by
      simpa [A] using hA0
    have hprod : (∏ k : Fin D, bf k) = 0 :=
      MvPolynomial.rename_injective _ hrinj h0
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hbf0 k) hprod
  refine ⟨A, hAne, fun L hL => ?_⟩
  have hprodL : MvPolynomial.eval (fun il : Fin μ × Fin D => L (l5bII hμ il.1) il.2)
      (∏ k : Fin D, bf k) ≠ 0 := by
    intro h0
    apply hL
    dsimp only [A]
    rw [MvPolynomial.eval_rename]
    simpa [Function.comp_def] using h0
  intro k
  let evL : R →ₐ[Ω] Ω := MvPolynomial.aeval (R := Ω)
    (fun il : Fin μ × Fin D => L (l5bII hμ il.1) il.2)
  have hbL : evL (bf k) ≠ 0 := by
    intro h0
    apply hprodL
    rw [MvPolynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) h0
  let n := nf k
  let q := qf k
  let b := bf k
  have hcoeffn : q.coeff n = MvPolynomial.C b := hqcoeff k
  have hgt : ∀ i, n < i → q.coeff i = 0 := hqgt k
  let mapEvL : MvPolynomial (Fin μ) R →ₐ[Ω] MvPolynomial (Fin μ) Ω :=
    MvPolynomial.mapAlgHom evL
  let a : Fin n → MvPolynomial (Fin μ) Ω := fun i =>
    MvPolynomial.C (evL b)⁻¹ * mapEvL (q.coeff i.1)
  refine ⟨n, a, fun y hy => ?_⟩
  -- evaluate the relation at y and L
  have hyrel := hqeval k y hy
  let first : Fin μ → Ω := fun b' => l5bCoordVal L y (l5bII hμ b')
  let evFirst : MvPolynomial (Fin μ) Ω →ₐ[Ω] Ω := MvPolynomial.aeval (R := Ω) first
  have hevalL : Polynomial.eval₂ evFirst.toRingHom (y k)
      (Polynomial.map mapEvL.toRingHom q) = 0 := by
    have h1 := congrArg evL hyrel
    have hcomp : evL.toRingHom.comp
        (MvPolynomial.aeval (R := R)
          (fun a : Fin μ => ∑ l : Fin D, MvPolynomial.X (a, l) * MvPolynomial.C (y l))).toRingHom =
        evFirst.toRingHom.comp mapEvL.toRingHom := by
      apply MvPolynomial.ringHom_ext (R := R)
      · intro c
        simp [evFirst, mapEvL, evL, MvPolynomial.algebraMap_def]
      · intro a
        change evL ((MvPolynomial.aeval (R := R)
            (fun a : Fin μ => ∑ l : Fin D, MvPolynomial.X (a, l) * MvPolynomial.C (y l)))
            (MvPolynomial.X a)) =
          evFirst (mapEvL (MvPolynomial.X a))
        rw [MvPolynomial.aeval_X, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X,
          MvPolynomial.aeval_X]
        change evL (∑ l : Fin D,
            MvPolynomial.X (a, l) * MvPolynomial.C (y l)) = first a
        have hsum : evL (∑ l : Fin D,
            MvPolynomial.X (a, l) * MvPolynomial.C (y l)) =
            ∑ l : Fin D, L (l5bII hμ a) l * y l := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          change MvPolynomial.aeval (R := Ω)
            (fun il : Fin μ × Fin D => L (l5bII hμ il.1) il.2)
            (MvPolynomial.X (a, l)) *
            MvPolynomial.aeval (R := Ω)
            (fun il : Fin μ × Fin D => L (l5bII hμ il.1) il.2)
            (MvPolynomial.C (y l)) = L (l5bII hμ a) l * y l
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C]
          simp
        rw [hsum]
        simp [first, l5bCoordVal]
    let fR : MvPolynomial (Fin μ) R →ₐ[R] R :=
      MvPolynomial.aeval (R := R)
        (fun a : Fin μ => ∑ l : Fin D, MvPolynomial.X (a, l) * MvPolynomial.C (y l))
    have h1 : evL (q.eval₂ fR.toRingHom (MvPolynomial.C (y k))) = 0 := by
      simpa [fR] using congrArg evL hyrel
    have hhom : evL (q.eval₂ fR.toRingHom (MvPolynomial.C (y k))) =
        q.eval₂ (evL.toRingHom.comp fR.toRingHom) (evL (MvPolynomial.C (y k))) := by
      exact Polynomial.hom_eval₂ (p := q) (f := fR.toRingHom)
        (x := MvPolynomial.C (y k)) (g := evL.toRingHom)
    have h1' : q.eval₂ (evFirst.toRingHom.comp mapEvL.toRingHom) (y k) = 0 := by
      rw [hhom] at h1
      have hcomp' : evL.toRingHom.comp fR.toRingHom =
          evFirst.toRingHom.comp mapEvL.toRingHom := hcomp
      rw [hcomp'] at h1
      have hval : evL (MvPolynomial.C (y k)) = y k := by
        change MvPolynomial.aeval (R := Ω)
          (fun il : Fin μ × Fin D => L (l5bII hμ il.1) il.2)
          (MvPolynomial.C (y k)) = y k
        rw [MvPolynomial.aeval_C]
        simp
      rw [hval] at h1
      exact h1
    rw [Polynomial.eval₂_map]
    exact h1'
  let q' : Polynomial (MvPolynomial (Fin μ) Ω) := Polynomial.map mapEvL.toRingHom q
  have hq'coeff_n : q'.coeff n = MvPolynomial.C (evL b) := by
    dsimp only [q']
    rw [Polynomial.coeff_map]
    have hc : q.coeff n = MvPolynomial.C b := hcoeffn
    rw [hc]
    dsimp only [mapEvL]
    change (MvPolynomial.mapAlgHom evL) (MvPolynomial.C b) =
      MvPolynomial.C (evL b)
    rw [MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
    rfl
  have hq'gt : ∀ i, n < i → q'.coeff i = 0 := by
    intro i hi
    dsimp only [q']
    rw [Polynomial.coeff_map, hgt i hi, map_zero]
  have hterm : ∀ (i : ℕ) (hi : i < n),
      evFirst (q'.coeff i) = evL b * evFirst (a ⟨i, hi⟩) := by
    intro i hi
    have hci : q'.coeff i = MvPolynomial.C (evL b) * a ⟨i, hi⟩ := by
      dsimp only [q', a]
      rw [Polynomial.coeff_map]
      change mapEvL (q.coeff i) = MvPolynomial.C (evL b) *
        (MvPolynomial.C (evL b)⁻¹ * mapEvL (q.coeff i))
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hbL, MvPolynomial.C_1,
        one_mul]
    rw [hci]
    simp [evFirst]
  have hnat : q'.natDegree = n := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      exact hq'gt i hi
    · rw [hq'coeff_n]
      exact MvPolynomial.C_ne_zero.mpr hbL
  have hsum : ∑ i ∈ Finset.range (n + 1), evFirst (q'.coeff i) * (y k) ^ i = 0 := by
    have h := hevalL
    rw [Polynomial.eval₂_eq_sum_range] at h
    change ∑ i ∈ Finset.range (q'.natDegree + 1),
      evFirst (q'.coeff i) * (y k) ^ i = 0 at h
    rwa [hnat] at h
  rw [Finset.sum_range_succ, hq'coeff_n] at hsum
  have hlower : ∑ i ∈ Finset.range n, evFirst (q'.coeff i) * (y k) ^ i =
      evL b * ∑ i : Fin n, evFirst (a i) * (y k) ^ (i : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => evFirst (q'.coeff i) * (y k) ^ i)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i i.isLt, mul_assoc]
  rw [hlower] at hsum
  have hlead : evFirst (MvPolynomial.C (evL b)) * (y k) ^ n =
      evL b * (y k) ^ n := by
    simp [evFirst]
  rw [hlead, ← mul_add] at hsum
  have hzero : (∑ i : Fin n, evFirst (a i) * (y k) ^ (i : ℕ)) + (y k) ^ n = 0 := by
    exact (mul_eq_zero.mp hsum).resolve_left hbL
  simpa [evFirst, MvPolynomial.aeval_eq_eval, add_comm] using hzero


/-! ### L5-b2a1(b) helpers (haiku-probe127): image of an integral projection is a hypersurface.
Route: the substitution `ψ : Ω[x_0..x_μ] → Ω[y]`, `x_a ↦ ℓ_a(y)`, pulls the prime ideal `I(C)`
back to the prime `I(image)`; integrality of `C` over `Ω[ℓ_1..ℓ_μ]` makes `Ω[y]/I(C)` a finite
module over the image ring, so the Krull dimensions agree (`μ`); a prime of height one in the
polynomial ring is principal. Copies of the private `Varieties/Basic` finite-map lemmas. -/

/-- Finite ring maps do not increase Krull dimension (copy of the private `Basic` lemma). -/
private theorem l5b2a1_ringKrullDim_le_of_finite {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hfin : φ.Finite) : ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.Finite R S := hfin
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hmono : StrictMono (PrimeSpectrum.comap φ) := by
    intro P Q hPQ
    have h1 : P.asIdeal < Q.asIdeal := hPQ
    haveI : P.asIdeal.IsPrime := P.isPrime
    exact Ideal.IsIntegral.under_lt_under (R := R) h1
  exact Order.krullDim_le_of_strictMono _ hmono

/-- Finite injective ring maps preserve Krull dimension (copy of the private `Basic` lemma). -/
private theorem l5b2a1_ringKrullDim_eq_of_finite_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hinj : Function.Injective φ) (hfin : φ.Finite) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm (l5b2a1_ringKrullDim_le_of_finite φ hfin) ?_
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.Finite R S := hfin
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun l => ?_
  obtain ⟨P, -, hP, hPover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := S) (RelSeries.head l).asIdeal ⊥ (by
      intro x hx
      have hx' : algebraMap R S x = 0 := by simpa [Ideal.under, Ideal.mem_comap] using hx
      have hx0 : x = 0 := hinj (by rw [map_zero]; exact hx')
      rw [hx0]
      exact Ideal.zero_mem _)
  haveI : P.IsPrime := hP
  haveI : P.LiesOver (RelSeries.head l).asIdeal := ⟨hPover.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp (R := R) (S := S) l P
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

/-- An algebra generated by finitely many integral elements is a finite module. -/
private theorem l5b2a1_finite_of_adjoin {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    {D : ℕ} (s : Fin D → A) (hs : Algebra.adjoin B (Set.range s) = ⊤)
    (hint : ∀ k, IsIntegral B (s k)) : Module.Finite B A := by
  classical
  have hall : ∀ x : A, IsIntegral B x := by
    intro x
    have hx : x ∈ Algebra.adjoin B (Set.range s) := by rw [hs]; trivial
    have hle : Algebra.adjoin B (Set.range s) ≤ integralClosure B A := by
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      exact hint k
    exact hle hx
  haveI : Algebra.IsIntegral B A := ⟨hall⟩
  haveI : Algebra.FiniteType B A := ⟨⟨Finset.univ.image s, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hs]⟩⟩
  exact Algebra.IsIntegral.finite

/-- Krull dimension of the quotient by the pullback of `P` along a `K`-algebra map `ψ` is that of
`S/P`, provided every variable of `S` is integral over the image of `ψ` modulo `P`. -/
private theorem l5b2a1_ringKrullDim_comap {K : Type*} [Field K] {a D : ℕ}
    (ψ : MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin D) K) (P : Ideal (MvPolynomial (Fin D) K))
    (hint : ∀ k : Fin D, ∃ (n : ℕ) (c : Fin n → MvPolynomial (Fin a) K),
      Ideal.Quotient.mk P ((MvPolynomial.X k) ^ n +
        ∑ i : Fin n, ψ (c i) * (MvPolynomial.X k) ^ (i : ℕ)) = 0) :
    ringKrullDim (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom) =
      ringKrullDim (MvPolynomial (Fin D) K ⧸ P) := by
  classical
  let φ : (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom) →+* (MvPolynomial (Fin D) K ⧸ P) :=
    Ideal.quotientMap P ψ.toRingHom le_rfl
  have hφmk : ∀ g : MvPolynomial (Fin a) K,
      φ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk P (ψ g) := fun g => rfl
  have hψC : ∀ c : K, ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c => ψ.commutes c
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφmk, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  letI : Algebra (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom) (MvPolynomial (Fin D) K ⧸ P) :=
    φ.toAlgebra
  have halg : ∀ b, algebraMap (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom)
      (MvPolynomial (Fin D) K ⧸ P) b = φ b := fun b => rfl
  have hadj : Algebra.adjoin (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom)
      (Set.range fun k : Fin D => Ideal.Quotient.mk P (MvPolynomial.X k)) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : Ideal.Quotient.mk P (MvPolynomial.C c) =
          algebraMap _ _ (Ideal.Quotient.mk (P.comap ψ.toRingHom) (MvPolynomial.C c)) := by
        rw [halg, hφmk, hψC]
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p k hp =>
      rw [map_mul]
      exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
  have hint' : ∀ k : Fin D, IsIntegral (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom)
      (Ideal.Quotient.mk P (MvPolynomial.X k)) := by
    intro k
    obtain ⟨n, c, hc⟩ := hint k
    refine ⟨Polynomial.X ^ n + ∑ i : Fin n,
      Polynomial.C (Ideal.Quotient.mk (P.comap ψ.toRingHom) (c i)) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    rw [← hc]
    simp only [map_add, map_sum, map_mul, map_pow, halg, hφmk]
  have hmod : Module.Finite (MvPolynomial (Fin a) K ⧸ P.comap ψ.toRingHom)
      (MvPolynomial (Fin D) K ⧸ P) :=
    l5b2a1_finite_of_adjoin (fun k => Ideal.Quotient.mk P (MvPolynomial.X k)) hadj hint'
  exact (l5b2a1_ringKrullDim_eq_of_finite_injective φ hinj hmod).symm

/-- Principal primes: a prime `J` of `Ω[x_0..x_d]` with quotient of dimension `d` is generated by
one nonzero element (height one in a UFD). Copy of the first half of `l45a_principal`, whose
instance hypotheses on `Ω` are not available here. -/
private theorem l5b2a1_principal {Ω : Type*} [Field Ω] {d : ℕ}
    (J : Ideal (MvPolynomial (Fin (d + 1)) Ω)) (hJ : J.IsPrime)
    (hcod : ringKrullDim (MvPolynomial (Fin (d + 1)) Ω ⧸ J) = (d : WithBot ℕ∞)) :
    ∃ f : MvPolynomial (Fin (d + 1)) Ω, f ≠ 0 ∧ ∀ R, R ∈ J ↔ f ∣ R := by
  classical
  haveI := hJ
  have hdimA : ringKrullDim (MvPolynomial (Fin (d + 1)) Ω) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := Ω) (ι := Fin (d + 1)),
      ringKrullDim_eq_zero_of_field Ω]
    simp
  have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType (k := Ω)
    (A := MvPolynomial (Fin (d + 1)) Ω) J
  rw [hcod, hdimA] at hcat
  have hph : J.height = 1 := by
    have htopne : J.height ≠ ⊤ := by
      intro htop'
      rw [htop'] at hcat
      have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞) = ((⊤ + d : ℕ∞) : WithBot ℕ∞) := by
        norm_cast
      rw [h1] at hcat
      have h' := WithBot.coe_injective hcat
      have h'' : (⊤ : ℕ∞) = (d : ℕ∞) + 1 := by simpa using h'
      exact (by simp : ((d : ℕ∞) + 1) ≠ ⊤) h''.symm
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htopne
    rw [← hk] at hcat
    have hnat : k + d = d + 1 := by exact_mod_cast hcat
    have hk1 : k = 1 := by omega
    rw [← hk, hk1]
    norm_num
  haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (R := MvPolynomial (Fin (d + 1)) Ω) hph
  obtain ⟨g, rfl⟩ : ∃ g, J = Ideal.span {g} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator J).symm⟩
  refine ⟨g, ?_, fun R => ?_⟩
  · rintro rfl
    simp at hph
  · rw [Ideal.mem_span_singleton]

/-- The substitution `x_a ↦ ℓ_a(y)` for the forms `(ℓ_1,…,ℓ_μ,ℓ_{μ+j})`. -/
noncomputable def l5b2a1_psi {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ)) :
    MvPolynomial (Fin (μ + 1)) Ω →ₐ[Ω] MvPolynomial (Fin D) Ω :=
  MvPolynomial.aeval (fun a => ∑ k, MvPolynomial.C (L (l5bRow hμ j a) k) * MvPolynomial.X k)

/-- The `a`-th component of `l5bVec` is the linear form with row `l5bRow hμ j a`. -/
theorem l5b2a1_vec_apply {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ)) (y : Fin D → Ω) (a : Fin (μ + 1)) :
    l5bVec hμ L j y a = ∑ k, L (l5bRow hμ j a) k * y k := by
  refine Fin.addCases (fun b => ?_) (fun c => ?_) a
  · simp [l5bVec, l5bRow, l5bCoordVal]
  · simp [l5bVec, l5bRow, l5bCoordVal]

theorem l5b2a1_psi_X {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ)) (a : Fin (μ + 1)) :
    l5b2a1_psi hμ L j (MvPolynomial.X a) =
      ∑ k, MvPolynomial.C (L (l5bRow hμ j a) k) * MvPolynomial.X k := by
  unfold l5b2a1_psi
  rw [MvPolynomial.aeval_X]

theorem l5b2a1_psi_eval {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ)) (y : Fin D → Ω)
    (g : MvPolynomial (Fin (μ + 1)) Ω) :
    MvPolynomial.eval y (l5b2a1_psi hμ L j g) = MvPolynomial.eval (l5bVec hμ L j y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [l5b2a1_psi]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p a hp =>
    have h1 : MvPolynomial.eval y (l5b2a1_psi hμ L j (MvPolynomial.X a)) =
        l5bVec hμ L j y a := by
      rw [l5b2a1_psi_X, l5b2a1_vec_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by simp
    simp only [map_mul]
    rw [hp, h1, MvPolynomial.eval_X]

theorem l5b2a1_mem_comap {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ)) (C : Set (Fin D → Ω))
    (g : MvPolynomial (Fin (μ + 1)) Ω) :
    g ∈ (vanishingIdeal Ω C).comap (l5b2a1_psi hμ L j).toRingHom ↔
      ∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0 := by
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  exact forall₂_congr fun y _ => by rw [← l5b2a1_psi_eval]; rfl

/-- L5-b2a1(b) (image hypersurface). If `C` is integral over the first `μ` forms, then the
image of `C` under `(ℓ_1,…,ℓ_μ,ℓ_{μ+j})` is a hypersurface of `Ω^{μ+1}` with an equation `g`
generating its vanishing ideal: `g ≠ 0`, `g` vanishes on the image, and `g` divides every
polynomial vanishing on the image. Route: the image has closure of dimension `μ`, then
`l45a_principal` (`Lifting/Near.lean`) applies to the vanishing ideal. -/
theorem l5b2a1_image_hypersurface {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {D μ : ℕ}
    (hμ : μ ≤ D) (C : Set (Fin D → Ω)) (hC : Var.IsIrredOver Ω Ω C)
    (hCdim : Var.dim C = (μ : WithBot ℕ∞)) (j : Fin (D - μ))
    (L : Matrix (Fin D) (Fin D) Ω) (hL : l5b2a1_IntegralProj hμ C L) :
    ∃ g : MvPolynomial (Fin (μ + 1)) Ω, g ≠ 0 ∧
      (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) ∧
      (∀ h : MvPolynomial (Fin (μ + 1)) Ω,
        (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) := by
  classical
  have hpr : (vanishingIdeal Ω C).IsPrime := hC.2.2
  have hJprime : ((vanishingIdeal Ω C).comap (l5b2a1_psi hμ L j).toRingHom).IsPrime :=
    Ideal.IsPrime.comap _
  have hint : ∀ k : Fin D, ∃ (n : ℕ) (c : Fin n → MvPolynomial (Fin (μ + 1)) Ω),
      Ideal.Quotient.mk (vanishingIdeal Ω C)
        ((MvPolynomial.X k) ^ n +
          ∑ i : Fin n, l5b2a1_psi hμ L j (c i) * (MvPolynomial.X k) ^ (i : ℕ)) = 0 := by
    intro k
    obtain ⟨n, a, ha⟩ := hL k
    refine ⟨n, fun i => MvPolynomial.rename Fin.castSucc (a i), ?_⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
    intro y hy
    show MvPolynomial.eval y _ = 0
    dsimp only
    have key : ∀ i : Fin n, MvPolynomial.eval y (l5b2a1_psi hμ L j (MvPolynomial.rename Fin.castSucc (a i)))
        = MvPolynomial.eval (fun b : Fin μ => l5bCoordVal L y (l5bII hμ b)) (a i) := by
      intro i
      have hfun : (l5bVec hμ L j y ∘ Fin.castSucc) =
          fun b : Fin μ => l5bCoordVal L y (l5bII hμ b) := by
        funext b
        simp [l5bVec, Fin.castSucc]
      rw [l5b2a1_psi_eval, MvPolynomial.eval_rename, hfun]
    simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_X]
    simp only [key]
    exact ha y hy
  have hcod : ringKrullDim (MvPolynomial (Fin (μ + 1)) Ω ⧸
      (vanishingIdeal Ω C).comap (l5b2a1_psi hμ L j).toRingHom) = (μ : WithBot ℕ∞) := by
    rw [l5b2a1_ringKrullDim_comap (l5b2a1_psi hμ L j) (vanishingIdeal Ω C) hint]
    exact hCdim
  obtain ⟨f, hf0, hfiff⟩ := l5b2a1_principal _ hJprime hcod
  refine ⟨f, hf0, fun y hy => ?_, fun h hh => ?_⟩
  · exact (l5b2a1_mem_comap hμ L j C f).mp ((hfiff f).mpr dvd_rfl) y hy
  · exact (hfiff h).mp ((l5b2a1_mem_comap hμ L j C h).mpr hh)

open MvPolynomial in
/-- Helper (L5-b2a1(c)): a nonzero partial derivative has strictly smaller total degree. -/
theorem l5b2a1_totalDegree_pderiv_lt {Ω : Type*} [Field Ω] {n : ℕ} (i : Fin n)
    (g : MvPolynomial (Fin n) Ω) (hd : MvPolynomial.pderiv i g ≠ 0) :
    (MvPolynomial.pderiv i g).totalDegree < g.totalDegree := by
  classical
  have key : ∀ m ∈ (MvPolynomial.pderiv i g).support,
      (m.sum fun _ e => e) + 1 ≤ g.totalDegree := by
    intro m hm
    have hc : (MvPolynomial.pderiv i g).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hc
    have hg' : g.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hc
    have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hg')
    have h2 : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index (by simp)]
    omega
  obtain ⟨m0, hm0⟩ : (MvPolynomial.pderiv i g).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hd)
  have h0 := key m0 hm0
  have hs : (MvPolynomial.pderiv i g).totalDegree ≤ g.totalDegree - 1 := by
    apply Finset.sup_le
    intro m hm
    have := key m hm
    omega
  omega

open MvPolynomial in
/-- Helper (L5-b2a1(c)): a nonzero partial derivative is not divisible by the polynomial. -/
theorem l5b2a1_pderiv_not_dvd {Ω : Type*} [Field Ω] {n : ℕ} (i : Fin n)
    (g : MvPolynomial (Fin n) Ω) (hg : g ≠ 0) (hd : MvPolynomial.pderiv i g ≠ 0) :
    ¬ g ∣ MvPolynomial.pderiv i g := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    apply hd
    simpa using hq
  have hdeg : (MvPolynomial.pderiv i g).totalDegree = g.totalDegree + q.totalDegree := by
    rw [hq, MvPolynomial.totalDegree_mul_of_isDomain hg hq0]
  have hlt := l5b2a1_totalDegree_pderiv_lt i g hd
  omega

set_option maxHeartbeats 1000000 in
open scoped IntermediateField.algebraAdjoinAdjoin DualNumber Classical in
/-- Helper (L5-b2a1(c)): over a perfect field `Ω`, a finitely generated field extension `K`
has a transcendence basis `s` such that for each `z ∈ s` there is an `Ω`-derivation of `K` with
`δ z = 1` and `δ w = 0` for the other `w ∈ s` (formal étaleness of `K` over `Ω(s)` and dual
numbers). -/
theorem l5b2a1_sepDer_exists {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K] [PerfectField Ω]
    [Algebra.EssFiniteType Ω K] :
    ∃ s : Finset K, IsTranscendenceBasis Ω ((↑) : s → K) ∧
      ∀ z ∈ s, ∃ δ : Derivation Ω K K, ∀ w ∈ s, δ w = if w = z then 1 else 0 := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField Ω K
  refine ⟨s, hs, fun z hz => ?_⟩
  set v : s → K := (↑) with hv
  set F := IntermediateField.adjoin Ω (Set.range v) with hF
  have hsep' : Algebra.IsSeparable F K := by
    convert hsep <;> simp [v]
  have hfe : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  set R := Algebra.adjoin Ω (Set.range v) with hR
  let φ0 : MvPolynomial s Ω →ₐ[Ω] (DualNumber K) :=
    MvPolynomial.aeval (fun w : s => (TrivSqZeroExt.inl (w : K) : (DualNumber K)) +
      (if (w : K) = z then (ε : (DualNumber K)) else 0))
  let e : MvPolynomial s Ω ≃ₐ[Ω] R := hs.1.aevalEquiv
  let φ : R →ₐ[Ω] (DualNumber K) := φ0.comp e.symm.toAlgHom
  have hfstφ0 : (TrivSqZeroExt.fstHom Ω K K).comp φ0 = MvPolynomial.aeval v :=
    MvPolynomial.algHom_ext (fun w => by
      simp only [AlgHom.comp_apply, φ0, MvPolynomial.aeval_X, v]
      by_cases h : (w : K) = z <;> simp [h])
  have hfst : ∀ r : R, (φ r).fst = (r : K) := by
    intro r
    have h1 : (φ r).fst = MvPolynomial.aeval v (e.symm r) := by
      have := congrArg (fun f => f (e.symm r)) hfstφ0
      simpa [φ] using this
    rw [h1]
    have : ((e (e.symm r) : R) : K) = MvPolynomial.aeval v (e.symm r) := rfl
    rw [← this]; simp
  have hunit : ∀ r : nonZeroDivisors R, IsUnit (φ r) := by
    intro r
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst]
    apply isUnit_iff_ne_zero.mpr
    have : (r : R) ≠ 0 := nonZeroDivisors.coe_ne_zero r
    intro h
    exact this (Subtype.ext h)
  let σ0 : F →+* (DualNumber K) := IsLocalization.lift (M := nonZeroDivisors R) (S := F) (g := φ.toRingHom) hunit
  have hσ0 : ∀ r : R, σ0 (algebraMap R F r) = φ r := fun r =>
    IsLocalization.lift_eq (M := nonZeroDivisors R) (S := F) (g := φ.toRingHom) hunit r
  have hfstσ : (TrivSqZeroExt.fstHom Ω K K).toRingHom.comp σ0 = algebraMap F K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    simp [hσ0, hfst]
    rfl
  letI : Algebra F (DualNumber K) := σ0.toAlgebra
  let g : (DualNumber K) →ₐ[F] K :=
    { toRingHom := (TrivSqZeroExt.fstHom Ω K K).toRingHom
      commutes' := fun f => by
        exact congrArg (fun h => h f) hfstσ }
  have hgs : Function.Surjective g := fun a => ⟨TrivSqZeroExt.inl a, TrivSqZeroExt.fst_inl K a⟩
  have hgn : IsNilpotent (RingHom.ker (g : (DualNumber K) →+* K)) := by
    refine ⟨2, ?_⟩
    refine (sq (RingHom.ker (g : (DualNumber K) →+* K))).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha' : TrivSqZeroExt.fst a = 0 := ha
    have hb' : TrivSqZeroExt.fst b = 0 := hb
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · simp [ha']
    · simp [ha', hb']
  let τ : K →ₐ[F] (DualNumber K) := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id F K) g hgs hgn
  have hτ : ∀ a, (τ a).fst = a := fun a => by
    have := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id F K) g hgs hgn a
    exact this
  have hτc : ∀ c : Ω, τ (algebraMap Ω K c) = TrivSqZeroExt.inl (algebraMap Ω K c) := by
    intro c
    have h1 : algebraMap Ω K c = algebraMap F K (algebraMap Ω F c) := rfl
    have h2 : algebraMap Ω F c = algebraMap R F (algebraMap Ω R c) := rfl
    rw [h1, AlgHom.commutes]
    show σ0 (algebraMap Ω F c) = _
    rw [h2, hσ0, AlgHom.commutes]
    show (algebraMap Ω (DualNumber K)) c = TrivSqZeroExt.inl (algebraMap Ω K c)
    apply TrivSqZeroExt.ext <;> rfl
  let D : Derivation Ω K K :=
    { toFun := fun a => (τ a).snd
      map_add' := fun a b => by simp [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c a => by
        have h : c • a = algebraMap Ω K c * a := Algebra.smul_def c a
        show (τ (c • a)).snd = c • (τ a).snd
        rw [h, map_mul, hτc, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hτ]
        simp [Algebra.smul_def, mul_comm]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show (τ (a * b)).snd = a • (τ b).snd + b • (τ a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hτ, hτ]
        simp [mul_comm] }
  refine ⟨D, fun w hw => ?_⟩
  have hwR : (w : K) ∈ R := Algebra.subset_adjoin ⟨⟨w, hw⟩, rfl⟩
  have hesymm : e.symm ⟨w, hwR⟩ = MvPolynomial.X ⟨w, hw⟩ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    show w = MvPolynomial.aeval v (MvPolynomial.X ⟨w, hw⟩)
    simp [v]
  have h1 : τ w = φ ⟨w, hwR⟩ := by
    have : w = algebraMap F K (algebraMap R F ⟨w, hwR⟩) := rfl
    conv_lhs => rw [this]
    rw [AlgHom.commutes]
    exact hσ0 _
  show (τ w).snd = _
  rw [h1]
  show (φ0 (e.symm ⟨w, hwR⟩)).snd = _
  rw [hesymm]
  simp only [φ0, MvPolynomial.aeval_X]
  by_cases h : w = z <;> simp [h]

open MvPolynomial in
/-- Helper (L5-b2a1(c)): chain rule for a derivation applied to `aeval`. -/
theorem l5b2a1_aeval_deriv_chain {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K] {n : ℕ}
    (D : Derivation Ω K K) (ℓ : Fin n → K) (p : MvPolynomial (Fin n) Ω) :
    D (aeval ℓ p) = ∑ i, aeval ℓ (pderiv i p) * D (ℓ i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, ih, smul_eq_mul, pderiv_X, Pi.single_apply,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_add, mul_assoc, mul_comm, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum,
      add_mul]
    simp [apply_ite, mul_comm]

open MvPolynomial in
/-- Helper (L5-b2a1(c)): over a perfect field, a nonzero `g` generating the relations of a point
of a field extension cannot have all partial derivatives zero. -/
theorem l5b2a1_pderiv_all_zero_contra {Ω K : Type*} [Field Ω] [PerfectField Ω] [Field K] [Algebra Ω K]
    {n : ℕ} (ℓ : Fin n → K) (g : MvPolynomial (Fin n) Ω) (hg : g ≠ 0) (hv : aeval ℓ g = 0)
    (hmin : ∀ h : MvPolynomial (Fin n) Ω, aeval ℓ h = 0 → g ∣ h)
    (hd : ∀ i, pderiv i g = 0) : False := by
  classical
  have hdeg0 : g.totalDegree = 0 → False := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, aeval_C, map_eq_zero] at hv
    apply hg
    rw [h0, hv, map_zero]
  obtain ⟨p, hpc⟩ : ∃ p, CharP Ω p := CharP.exists Ω
  have hdiv : ∀ m ∈ g.support, ∀ i, p ∣ m i := by
    intro m hm i
    have hc : g.coeff m ≠ 0 := mem_support_iff.mp hm
    by_cases h0 : m i = 0
    · simp [h0]
    · have hle : Finsupp.single i 1 ≤ m := by
        rw [Finsupp.single_le_iff]; omega
      obtain ⟨m', hm'⟩ : ∃ m' : Fin n →₀ ℕ, m' = m - Finsupp.single i 1 := ⟨_, rfl⟩
      have h1 : m' + Finsupp.single i 1 = m := hm' ▸ tsub_add_cancel_of_le hle
      have h2 : g.coeff m * ((m' i : ℕ) + 1 : Ω) = 0 := by
        calc _ = (pderiv i g).coeff m' := by rw [coeff_pderiv, h1]
          _ = 0 := by rw [hd i]; simp
      have h3 : ((m' i + 1 : ℕ) : Ω) = 0 := by
        have := (mul_eq_zero.mp h2).resolve_left hc
        simpa using this
      have h4 : m' i + 1 = m i := by
        rw [hm']; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [h4] at h3
      exact (CharP.cast_eq_zero_iff Ω p _).mp h3
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · subst hp0
    apply hdeg0
    have : g = C (g.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : m ∈ g.support
      · have : m = 0 := by
          ext i; simpa using hdiv m hm i
        simp [this]
      · rw [notMem_support_iff.mp hm]
        split_ifs with h
        · subst h; exact (notMem_support_iff.mp hm).symm ▸ rfl
        · rfl
    rw [this, totalDegree_C]
  · have hfact : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero Ω p).resolve_right hp0.ne'⟩
    have hexp : ExpChar Ω p := ExpChar.prime hfact.out
    let h : MvPolynomial (Fin n) Ω := ∑ m ∈ g.support,
      monomial (m.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv Ω p).symm (g.coeff m))
    have hpow : h ^ p = g := by
      simp only [h]
      rw [sum_pow_char]
      conv_rhs => rw [g.as_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [monomial_pow, frobeniusEquiv_symm_pow_p]
      have e : p • m.mapRange (· / p) (Nat.zero_div p) = m := by
        ext i
        show p * (m i / p) = m i
        exact Nat.mul_div_cancel' (hdiv m hm i)
      rw [e]
    have hh0 : h ≠ 0 := by
      intro h0; rw [h0, zero_pow hfact.out.ne_zero] at hpow; exact hg hpow.symm
    have hav : aeval ℓ h = 0 := by
      have hh : aeval ℓ h ^ p = 0 := by rw [← map_pow, hpow, hv]
      exact (pow_eq_zero_iff hfact.out.ne_zero).mp hh
    obtain ⟨q, hq⟩ := hmin h hav
    have hq0 : q ≠ 0 := by rintro rfl; apply hh0; simpa using hq
    have hpd : ∀ k : ℕ, (h ^ k).totalDegree = k * h.totalDegree := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hh0) hh0, ih]; ring
    have h1 : h.totalDegree = g.totalDegree + q.totalDegree := by
      conv_lhs => rw [hq]
      exact totalDegree_mul_of_isDomain hg hq0
    have h2 : g.totalDegree = p * h.totalDegree := by rw [← hpow, hpd]
    have hp2 : 2 ≤ p := hfact.out.two_le
    apply hdeg0
    nlinarith


open MvPolynomial in
/-- Helper (L5-b2a1(c)): if the derivation matrix `δ_c(ℓ_a)` (`a < μ`) is invertible, the last
partial derivative of a minimal relation `g` of `ℓ` is nonzero. -/
theorem l5b2a1_deriv_core {Ω K : Type*} [Field Ω] [PerfectField Ω] [Field K] [Algebra Ω K]
    {μ : ℕ} (δ : Fin μ → Derivation Ω K K) (ℓ : Fin (μ + 1) → K)
    (hP : (Matrix.of fun c a : Fin μ => δ c (ℓ (Fin.castSucc a))).det ≠ 0)
    (g : MvPolynomial (Fin (μ + 1)) Ω) (hg : g ≠ 0) (hv : aeval ℓ g = 0)
    (hmin : ∀ h : MvPolynomial (Fin (μ + 1)) Ω, aeval ℓ h = 0 → g ∣ h) :
    pderiv (Fin.last μ) g ≠ 0 := by
  classical
  intro h0
  have hx : ∀ a : Fin μ, aeval ℓ (pderiv (Fin.castSucc a) g) = 0 := by
    have hm : (Matrix.of fun c a : Fin μ => δ c (ℓ (Fin.castSucc a))).mulVec
        (fun a => aeval ℓ (pderiv (Fin.castSucc a) g)) = 0 := by
      funext c
      have h1 := l5b2a1_aeval_deriv_chain (δ c) ℓ g
      rw [hv, map_zero, Fin.sum_univ_castSucc, h0] at h1
      simp only [map_zero, zero_mul, add_zero] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [h1]
      exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    exact fun a => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hP hm) a
  refine l5b2a1_pderiv_all_zero_contra ℓ g hg hv hmin (fun i => ?_)
  induction i using Fin.lastCases with
  | last => exact h0
  | cast a =>
    by_contra hne
    exact l5b2a1_pderiv_not_dvd (Fin.castSucc a) g hg hne (hmin _ (hx a))

open MvPolynomial in
/-- Helper (L5-b2a1(c)): a nonzero `K`-polynomial yields a nonzero `Ω`-polynomial whose
nonvanishing at `Ω`-points forces nonvanishing of the original. -/
theorem l5b2a1_exists_omega_poly {Ω K σ : Type*} [Field Ω] [Field K] [Algebra Ω K]
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) :
    ∃ A : MvPolynomial σ Ω, A ≠ 0 ∧ ∀ pt : σ → Ω, eval pt A ≠ 0 →
      eval (fun i => algebraMap Ω K (pt i)) Q ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Q.coeff m ≠ 0 := by
    by_contra h
    exact hQ (MvPolynomial.ext _ _ fun m => by
      by_contra hne; exact h ⟨m, by simpa using hne⟩)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω K, φ (Q.coeff m) ≠ 0 := by
    by_contra h
    exact hm ((Module.forall_dual_apply_eq_zero_iff Ω _).mp (fun φ => by
      by_contra h'; exact h ⟨φ, h'⟩))
  have hA : ∀ pt : σ → Ω, eval pt (∑ d ∈ Q.support, monomial d (φ (Q.coeff d))) =
      φ (eval (fun i => algebraMap Ω K (pt i)) Q) := by
    intro pt
    rw [map_sum]
    simp only [eval_monomial]
    rw [MvPolynomial.eval_eq, map_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp only [Finsupp.prod]
    have e : ∏ i ∈ d.support, (algebraMap Ω K (pt i)) ^ d i =
        algebraMap Ω K (∏ i ∈ d.support, pt i ^ d i) := by simp [map_prod, map_pow]
    rw [e, mul_comm (Q.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨∑ d ∈ Q.support, monomial d (φ (Q.coeff d)), ?_, fun pt hpt hQ0 => hpt ?_⟩
  · intro h0
    have := congrArg (fun f : MvPolynomial σ Ω => f.coeff m) h0
    simp only [coeff_sum, coeff_monomial] at this
    rw [Finset.sum_ite_eq'] at this
    by_cases hmem : m ∈ Q.support
    · rw [if_pos hmem] at this
      exact hφ (by simpa using this)
    · exact hm (by simpa using hmem)
  · rw [hA, hQ0, map_zero]

open MvPolynomial in
/-- Helper (L5-b2a1(c)): generic invertibility of `N * Lᵀ` for `N` of full row rank. -/
theorem l5b2a1_det_poly {Ω K : Type*} [Field Ω] [Field K] [Algebra Ω K] {μ D : ℕ}
    (N : Matrix (Fin μ) (Fin D) K) (idx : Fin μ → Fin D) (hidx : Function.Injective idx)
    (hN : ∀ α : Fin μ → K, (∀ b, ∑ c, α c * N c b = 0) → α = 0) :
    ∃ A : MvPolynomial (Fin D × Fin D) Ω, A ≠ 0 ∧ ∀ L : Matrix (Fin D) (Fin D) Ω,
      eval (fun ij : Fin D × Fin D => L ij.1 ij.2) A ≠ 0 →
      (Matrix.of fun c a : Fin μ => ∑ b, N c b * algebraMap Ω K (L (idx a) b)).det ≠ 0 := by
  classical
  let Q : MvPolynomial (Fin D × Fin D) K :=
    (Matrix.of fun c a : Fin μ => ∑ b, C (N c b) * X (idx a, b)).det
  have hQev : ∀ pt : Fin D × Fin D → K, eval pt Q =
      (Matrix.of fun c a : Fin μ => ∑ b, N c b * pt (idx a, b)).det := by
    intro pt
    rw [show eval pt Q = _ from RingHom.map_det (eval pt) _]
    congr 1
    ext c a
    simp
  have hinj : Function.Injective N.vecMul := by
    intro α β h
    have : α - β = 0 := hN (α - β) (fun b => by
      have := congrFun h b
      simp only [Matrix.vecMul, dotProduct] at this
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self])
    exact sub_eq_zero.mp this
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (LinearIndependent.mulVec_surjective (Matrix.vecMul_injective_iff.mp hinj))
  have hQ : Q ≠ 0 := by
    intro h0
    let L' : Fin D × Fin D → K := fun ij => ∑ a, if idx a = ij.1 then B ij.2 a else 0
    have h1 := hQev L'
    rw [h0, map_zero] at h1
    have h2 : (Matrix.of fun c a : Fin μ => ∑ b, N c b * L' (idx a, b)) = N * B := by
      ext c a
      simp only [Matrix.of_apply, Matrix.mul_apply, L']
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [hidx.ne ha']
      · simp
    rw [h2, hB, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  obtain ⟨A, hA0, hA⟩ := l5b2a1_exists_omega_poly (Ω := Ω) Q hQ
  refine ⟨A, hA0, fun L hL => ?_⟩
  have := hA _ hL
  rw [hQev] at this
  exact this

open MvPolynomial in
/-- L5-b2a1(c) core (generic nonvanishing of the last derivative of the image equation). For an
irreducible `C` of dimension `μ` over the algebraically closed `Ω`, a nonzero polynomial `A` in
the entries of `L` such that `A(L) ≠ 0` and `L` makes the first `μ` forms an integral projection
makes the last partial derivative of every generator `g` of the image of `C` nonzero as a
polynomial. This is the separability of `Ω(C)/Ω(ℓ_1..ℓ_μ)` for generic `L` (`Ω` perfect),
equivalent to the pointwise statement `l5b2a1_generic_separable_proj` (see its proof). -/
theorem l5b2a1_generic_pderiv_ne {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {D μ : ℕ}
    (hμ : μ ≤ D) (C : Set (Fin D → Ω)) (hC : Var.IsIrredOver Ω Ω C)
    (hCdim : Var.dim C = (μ : WithBot ℕ∞)) (j : Fin (D - μ)) :
    ∃ A : MvPolynomial (Fin D × Fin D) Ω, A ≠ 0 ∧
      ∀ L : Matrix (Fin D) (Fin D) Ω,
        MvPolynomial.eval (fun ij : Fin D × Fin D => L ij.1 ij.2) A ≠ 0 →
        l5b2a1_IntegralProj hμ C L →
        ∀ g : MvPolynomial (Fin (μ + 1)) Ω, g ≠ 0 →
          (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) →
          (∀ h : MvPolynomial (Fin (μ + 1)) Ω,
            (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) →
          MvPolynomial.pderiv (l5bLast μ) g ≠ 0 := by
  classical
  let I : Ideal (MvPolynomial (Fin D) Ω) := vanishingIdeal Ω C
  have hIp : I.IsPrime := hC.2.2
  let B := MvPolynomial (Fin D) Ω ⧸ I
  have hBd : IsDomain B := Ideal.Quotient.isDomain I
  let K := FractionRing B
  let mk : MvPolynomial (Fin D) Ω →ₐ[Ω] B := Ideal.Quotient.mkₐ Ω I
  let ι : B →ₐ[Ω] K := IsScalarTower.toAlgHom Ω B K
  let x : Fin D → K := fun k => ι (mk (X k))
  have hιmk : ι.comp mk = aeval x := algHom_ext fun k => by simp [x]
  have hker : ∀ p, aeval x p = 0 ↔ p ∈ I := by
    intro p
    rw [← hιmk, AlgHom.comp_apply]
    have h1 : ι (mk p) = algebraMap B K (mk p) := rfl
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective B K)]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hfin : Algebra.EssFiniteType Ω K := inferInstance
  have hdimeq : ringKrullDim B = ((Algebra.trdeg Ω K).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing Ω B K
  obtain ⟨s, hs, hder⟩ := l5b2a1_sepDer_exists (Ω := Ω) (K := K)
  have hcard : s.card = μ := by
    have h1 : Algebra.trdeg Ω K = (s.card : Cardinal) := by
      rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]
    have h2 : ((μ : ℕ) : WithBot ℕ∞) = ((Algebra.trdeg Ω K).toNat : WithBot ℕ∞) := by
      rw [← hdimeq]; exact hCdim.symm
    rw [h1, Cardinal.toNat_natCast] at h2
    exact (Nat.cast_injective h2).symm
  let e : Fin μ ≃ s := (s.equivFinOfCardEq hcard).symm
  have hδ : ∀ c : Fin μ, ∃ δ : Derivation Ω K K, ∀ w ∈ s,
      δ w = if w = (e c : K) then 1 else 0 := fun c => by
    obtain ⟨δ, h⟩ := hder (e c) (e c).2
    exact ⟨δ, fun w hw => by convert h w hw⟩
  choose δ hδ using hδ
  let N : Matrix (Fin μ) (Fin D) K := fun c b => δ c (x b)
  have hN : ∀ α : Fin μ → K, (∀ b, ∑ c, α c * N c b = 0) → α = 0 := by
    intro α hα
    let Δ : Derivation Ω K K := ∑ c, α c • δ c
    have hΔ : ∀ y, Δ y = ∑ c, α c * δ c y := by
      intro y
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp
    have hx0 : ∀ b, Δ (x b) = 0 := fun b => by rw [hΔ]; exact hα b
    have hB0 : ∀ p : MvPolynomial (Fin D) Ω, Δ (aeval x p) = 0 := by
      intro p
      rw [l5b2a1_aeval_deriv_chain]
      simp [hx0]
    have hK0 : ∀ k : K, Δ k = 0 := by
      intro k
      obtain ⟨a, t, ht, hk⟩ := IsFractionRing.div_surjective (A := B) k
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective t
      have hta : algebraMap B K t ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr (nonZeroDivisors.ne_zero ht)
      have e1 : algebraMap B K (Ideal.Quotient.mk I p) = aeval x p := by
        rw [← hιmk]; rfl
      have e2 : algebraMap B K t = aeval x q := by
        rw [← hq, ← hιmk]; rfl
      have hkm : k * algebraMap B K t = algebraMap B K (Ideal.Quotient.mk I p) := by
        rw [← hk]; field_simp
      have := congrArg Δ hkm
      rw [Derivation.leibniz, e1, e2, hB0, hB0] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      rw [← e2] at this
      exact (mul_eq_zero.mp this).resolve_left hta
    funext d
    have h1 := hK0 (e d : K)
    rw [hΔ] at h1
    have h2 : ∀ c, δ c (e d : K) = if c = d then 1 else 0 := by
      intro c
      rw [hδ c _ (e d).2]
      by_cases h : c = d
      · subst h; simp
      · have h' : (e d : K) ≠ (e c : K) := fun h' => h (e.injective (Subtype.ext h')).symm
        simp [h, h']
    simpa [h2] using h1
  have hidx : Function.Injective (fun a : Fin μ => l5bII hμ a) := by
    intro a b h; exact Fin.ext (by simpa [l5bII] using congrArg Fin.val h)
  obtain ⟨A, hA0, hA⟩ := l5b2a1_det_poly (Ω := Ω) N (fun a => l5bII hμ a) hidx hN
  refine ⟨A, hA0, fun L hL _ g hg0 hv hmin => ?_⟩
  have hdet := hA L hL
  let ℓ : Fin (μ + 1) → K := fun a => aeval x (l5b2a1_psi hμ L j (X a))
  have hcomp : (aeval x).comp (l5b2a1_psi hμ L j) = aeval ℓ :=
    algHom_ext fun a => by simp [ℓ]
  have hev : ∀ h : MvPolynomial (Fin (μ + 1)) Ω, aeval ℓ h = 0 ↔
      ∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0 := by
    intro h
    rw [← hcomp, AlgHom.comp_apply, hker]
    exact l5b2a1_mem_comap hμ L j C h
  refine l5b2a1_deriv_core δ ℓ ?_ g hg0 ((hev g).mpr hv) (fun h hh => hmin h ((hev h).mp hh))
  have hl : ∀ a : Fin μ, ℓ a.castSucc = ∑ b, algebraMap Ω K (L (l5bII hμ a) b) * x b := by
    intro a
    have hrow : Fin.append (fun b : Fin μ => l5bII hμ b) (fun _ : Fin 1 => l5bJJ hμ j)
        a.castSucc = l5bII hμ a := Fin.append_left _ _ a
    simp [ℓ, l5b2a1_psi, l5bRow]
    rw [hrow]
  have hP' : ∀ c a : Fin μ, δ c (ℓ a.castSucc) = ∑ b, N c b * algebraMap Ω K (L (l5bII hμ a) b) := by
    intro c a
    rw [hl, map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, mul_comm]
  convert hdet using 2
  ext c a
  exact hP' c a

/-- L5-b2a1(c) helper (generic separability under an integral projection). For an irreducible
`C` of dimension `μ` over the algebraically closed `Ω`, a nonzero polynomial `A` in the entries
of `L` such that `A(L) ≠ 0` and `L` makes the first `μ` forms an integral projection makes every
equation `g` of the image of `C` under `(ℓ_1,…,ℓ_μ,ℓ_{μ+j})` have nonzero last partial
derivative at some point of `C`. Route: `Ω(C)/Ω(ℓ_1..ℓ_μ)` is separable for generic `L`
(`Ω` perfect), so the minimal polynomial of `ℓ_{μ+j}` is separable. -/
theorem l5b2a1_generic_separable_proj {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {D μ : ℕ}
    (hμ : μ ≤ D) (C : Set (Fin D → Ω)) (hC : Var.IsIrredOver Ω Ω C)
    (hCdim : Var.dim C = (μ : WithBot ℕ∞)) (j : Fin (D - μ)) :
    ∃ A : MvPolynomial (Fin D × Fin D) Ω, A ≠ 0 ∧
      ∀ L : Matrix (Fin D) (Fin D) Ω,
        MvPolynomial.eval (fun ij : Fin D × Fin D => L ij.1 ij.2) A ≠ 0 →
        l5b2a1_IntegralProj hμ C L →
        ∀ g : MvPolynomial (Fin (μ + 1)) Ω, g ≠ 0 →
          (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) →
          (∀ h : MvPolynomial (Fin (μ + 1)) Ω,
            (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) →
          ∃ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y)
            (MvPolynomial.pderiv (l5bLast μ) g) ≠ 0 := by
  obtain ⟨A, hA0, hA⟩ := l5b2a1_generic_pderiv_ne hμ C hC hCdim j
  refine ⟨A, hA0, fun L hAL hL g hg0 hvan hmin => ?_⟩
  by_contra hcon
  push_neg at hcon
  exact (l5b2a1_pderiv_not_dvd (l5bLast μ) g hg0 (hA L hAL hL g hg0 hvan hmin))
    (hmin _ hcon)

/-- L5-b2a1(c) (separability, generic in `L`). For an irreducible `C` of dimension `μ` over the
algebraically closed `Ω`, a nonzero polynomial `A` in the entries of `L` such that `A(L) ≠ 0`
makes every equation `g` of the image of `C` under `(ℓ_1,…,ℓ_μ,ℓ_{μ+j})` (in the sense of
`l5b2a1_image_hypersurface`) have nonzero last partial derivative at some point of `C`.
Route: `Ω(C)/Ω(ℓ_1..ℓ_μ)` is separable for generic `L` (`Ω` perfect), so the minimal polynomial
of `ℓ_{μ+j}` is separable. -/
theorem l5b2a1_separable_open {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (C : Set (Fin D → Ω)) (hC : Var.IsIrredOver Ω Ω C)
    (hCdim : Var.dim C = (μ : WithBot ℕ∞)) (j : Fin (D - μ)) :
    ∃ A : MvPolynomial (Fin D × Fin D) Ω, A ≠ 0 ∧
      ∀ L : Matrix (Fin D) (Fin D) Ω,
        MvPolynomial.eval (fun ij : Fin D × Fin D => L ij.1 ij.2) A ≠ 0 →
        ∀ g : MvPolynomial (Fin (μ + 1)) Ω, g ≠ 0 →
          (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) →
          (∀ h : MvPolynomial (Fin (μ + 1)) Ω,
            (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) →
          ∃ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y)
            (MvPolynomial.pderiv (l5bLast μ) g) ≠ 0 := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := l5b2a1_finite_open hμ C hC hCdim
  obtain ⟨A₂, hA₂0, hA₂⟩ := l5b2a1_generic_separable_proj hμ C hC hCdim j
  refine ⟨A₁ * A₂, mul_ne_zero hA₁0 hA₂0, fun L hL g hg0 hgv hgdiv => ?_⟩
  rw [map_mul] at hL
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hL
  exact hA₂ L h2 (hA₁ L h1) g hg0 hgv hgdiv

/-- L5-b2a(a) (generic projection of one component). For a component `C` of the generic fibre
of dimension `μ` and `j : Fin (D - μ)`, there is a nonzero polynomial `B` in the entries of
a `D × D` matrix such that every matrix `L` with `B(L) ≠ 0` gives a separable hypersurface
projection of `C` along the forms `(ℓ_1,…,ℓ_μ,ℓ_{μ+j})`: a nonzero equation `g` of the
projection which divides every equation of the projection and has nonzero last derivative at
some point of `C`. Over the algebraically closed field `Ω` (perfect), a generic linear
projection of an irreducible `μ`-dimensional variety is generically finite and the function
field is separably generated, so a primitive element with separable minimal polynomial exists
for generic `L` (cf. `exists_linear_noether_position` in `Varieties/Degree.lean`). -/
theorem l5b2a_component_bad_locus (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    {μ : ℕ} (hμ : μ ≤ S.D) (C : Set (Fin S.D → l5bOmega S V))
    (hC : C ∈ Var.components (l5bGen S V E)) (hCdim : Var.dim C = (μ : WithBot ℕ∞))
    (j : Fin (S.D - μ)) :
    ∃ B : MvPolynomial (Fin S.D × Fin S.D) (l5bOmega S V),
      B ≠ 0 ∧
      ∀ L : Matrix (Fin S.D) (Fin S.D) (l5bOmega S V),
        MvPolynomial.eval (fun ij : Fin S.D × Fin S.D => L ij.1 ij.2) B ≠ 0 →
        ∃ g : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
          g ≠ 0 ∧
          (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) ∧
          (∀ h : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
            (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) ∧
          (∃ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y)
            (MvPolynomial.pderiv (l5bLast μ) g) ≠ 0) := by
  obtain ⟨A₁, hA₁0, hA₁⟩ := l5b2a1_finite_open hμ C hC.2.1 hCdim
  obtain ⟨A₂, hA₂0, hA₂⟩ := l5b2a1_separable_open hμ C hC.2.1 hCdim j
  refine ⟨A₁ * A₂, mul_ne_zero hA₁0 hA₂0, fun L hL => ?_⟩
  rw [map_mul] at hL
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hL
  obtain ⟨g, hg0, hgv, hgdiv⟩ :=
    l5b2a1_image_hypersurface hμ C hC.2.1 hCdim j L (hA₁ L h1)
  exact ⟨g, hg0, hgv, hgdiv, hA₂ L h2 g hg0 hgv hgdiv⟩

/-- L5-b2a(b) (the determinant is a nonzero polynomial). The determinant of the generic
`D × D` matrix of indeterminates is nonzero: evaluating at the identity gives `1`. -/
theorem l5b2a_det_poly_ne_zero (K : Type*) [Field K] (D : ℕ) :
    (Matrix.of fun i j : Fin D => (MvPolynomial.X (i, j) : MvPolynomial (Fin D × Fin D) K)).det ≠ 0 := by
  intro h
  have key := congrArg (MvPolynomial.eval (fun ij : Fin D × Fin D =>
    (1 : Matrix (Fin D) (Fin D) K) ij.1 ij.2)) h
  rw [RingHom.map_det, map_zero] at key
  have hm : (MvPolynomial.eval (fun ij : Fin D × Fin D =>
      (1 : Matrix (Fin D) (Fin D) K) ij.1 ij.2)).mapMatrix
        (Matrix.of fun i j : Fin D => (MvPolynomial.X (i, j) : MvPolynomial (Fin D × Fin D) K))
        = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.one_apply]
  rw [hm, Matrix.det_one] at key
  exact one_ne_zero key

/-- L5-b2a(b') (evaluation of the generic determinant). -/
theorem l5b2a_det_eval (K : Type*) [Field K] (D : ℕ) (L : Matrix (Fin D) (Fin D) K) :
    MvPolynomial.eval (fun ij : Fin D × Fin D => L ij.1 ij.2)
      (Matrix.of fun i j : Fin D => (MvPolynomial.X (i, j) : MvPolynomial (Fin D × Fin D) K)).det
      = L.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

/-- L5-b2a (bad locus over `Ω`). There is a nonzero polynomial in the entries of a `D × D`
matrix such that every matrix on which it is nonzero satisfies `l5b2Separating`. -/
theorem l5b2_bad_locus (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (hRdeg : Var.deg (l5bGen S V E) ≤ (H : ℕ∞)) :
    ∃ B : MvPolynomial (Fin S.D × Fin S.D) (l5bOmega S V),
      B ≠ 0 ∧
      ∀ L : Matrix (Fin S.D) (Fin S.D) (l5bOmega S V),
        MvPolynomial.eval (fun ij : Fin S.D × Fin S.D => L ij.1 ij.2) B ≠ 0 →
        l5b2Separating S V E μ hμ L := by
  classical
  have hRcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) (l5bGen S V E) :=
    ⟨Ideal.span (Set.range (l5bGenEq S V E)), rfl⟩
  obtain ⟨hfin, -⟩ := Var.components_finite hRcl
  have ha : ∀ C ∈ Var.components (l5bGen S V E), ∀ j : Fin (S.D - μ),
      ∃ B : MvPolynomial (Fin S.D × Fin S.D) (l5bOmega S V), B ≠ 0 ∧
        ∀ L : Matrix (Fin S.D) (Fin S.D) (l5bOmega S V),
          MvPolynomial.eval (fun ij : Fin S.D × Fin S.D => L ij.1 ij.2) B ≠ 0 →
          ∃ g : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
            g ≠ 0 ∧
            (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) g = 0) ∧
            (∀ h : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
              (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) ∧
            (∃ y ∈ C, MvPolynomial.eval (l5bVec hμ L j y)
              (MvPolynomial.pderiv (l5bLast μ) g) ≠ 0) :=
    fun C hC j => l5b2a_component_bad_locus S V E hμ C hC (hRdim C hC) j
  choose! Bc hBc0 hBcgood using ha
  refine ⟨(Matrix.of fun i j : Fin S.D => (MvPolynomial.X (i, j) :
      MvPolynomial (Fin S.D × Fin S.D) (l5bOmega S V))).det *
      ∏ C ∈ hfin.toFinset, ∏ j : Fin (S.D - μ), Bc C j, ?_, ?_⟩
  · refine mul_ne_zero (l5b2a_det_poly_ne_zero (l5bOmega S V) S.D) ?_
    rw [Finset.prod_ne_zero_iff]
    intro C hCmem
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hBc0 C (hfin.mem_toFinset.mp hCmem) j
  · intro L hL
    simp only [map_mul, map_prod] at hL
    obtain ⟨hdet, hprod⟩ := mul_ne_zero_iff.mp hL
    rw [l5b2a_det_eval] at hdet
    unfold l5b2Separating
    refine ⟨hdet, fun C hC j => ?_⟩
    have hCmem : C ∈ hfin.toFinset := hfin.mem_toFinset.mpr hC
    have h1 := Finset.prod_ne_zero_iff.mp hprod C hCmem
    have h2 := Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_univ j)
    exact hBcgood C hC j L h2

/-- L5-b2b (rational point of the good locus). Since `F = 𝔽(V)(t,z)` is infinite, a nonzero
`Ω`-polynomial does not vanish on every `F`-rational matrix. -/
theorem l5b2_rational_point (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)]
    (B : MvPolynomial (Fin S.D × Fin S.D) (l5bOmega S V)) (hB : B ≠ 0) :
    ∃ L : Matrix (Fin S.D) (Fin S.D) (l5bField S V),
      MvPolynomial.eval (fun ij : Fin S.D × Fin S.D =>
        algebraMap (l5bField S V) (l5bOmega S V) (L ij.1 ij.2)) B ≠ 0 := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let A := MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V
  haveI : Nontrivial A := by
    by_contra hnt
    have hsub : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    have h10 : (1 : A) = 0 := Subsingleton.elim _ _
    have hB10 : (1 : l5bBaseCoord S V) = 0 := by
      have hc := congrArg (MvPolynomial.C (σ := Fin (S.h + 1))) h10
      simpa using hc
    exact one_ne_zero hB10
  haveI : IsDomain A :=
    Function.Injective.isDomain (MvPolynomial.C : A →+* l5bBaseCoord S V)
      (MvPolynomial.C_injective (Fin (S.h + 1)) A)
  haveI : Infinite (l5bBaseCoord S V) :=
    MvPolynomial.infinite_of_nonempty (Fin (S.h + 1)) A
  haveI : Infinite K :=
    Infinite.of_injective (algebraMap (l5bBaseCoord S V) K)
      (IsFractionRing.injective (l5bBaseCoord S V) K)
  have hRange : (Set.range (algebraMap K Ω)).Infinite := by
    rw [Set.infinite_range_iff (RingHom.injective (algebraMap K Ω))]
    exact inferInstance
  let s : Fin S.D × Fin S.D → Set Ω := fun _ => Set.range (algebraMap K Ω)
  have hs : ∀ i, (s i).Infinite := fun _ => hRange
  by_contra hno
  push Not at hno
  apply hB
  refine MvPolynomial.funext_set (s := s) (p := B) (q := 0) hs ?_
  intro x hx
  rw [map_zero]
  let g : Fin S.D × Fin S.D → K := fun ij =>
    Classical.choose (show x ij ∈ Set.range (algebraMap K Ω) from hx ij (Set.mem_univ _))
  have hgx : (fun ij : Fin S.D × Fin S.D => algebraMap K Ω (g ij)) = x := by
    funext ij
    exact Classical.choose_spec (show x ij ∈ Set.range (algebraMap K Ω) from
      hx ij (Set.mem_univ _))
  let L : Matrix (Fin S.D) (Fin S.D) K := fun i j => g (i, j)
  have hL := hno L
  have hval : MvPolynomial.eval x B = 0 := by
    rw [← hgx]
    simpa [L] using hL
  exact hval

private lemma l5b2c_key_eval2 {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {D : ℕ}
    (τ : Ω ≃ₐ[F] Ω) (y : Fin D → Ω) (p : MvPolynomial (Fin D) F) :
    MvPolynomial.eval₂ (algebraMap F Ω) (fun i => τ (y i)) p =
      τ (MvPolynomial.eval₂ (algebraMap F Ω) y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [AlgEquiv.commutes]
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp]

private lemma l5b2c_key_aeval {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {D : ℕ}
    (τ : Ω ≃ₐ[F] Ω) (y : Fin D → Ω) (g : MvPolynomial (Fin D) F) :
    MvPolynomial.aeval (fun i => τ (y i)) (MvPolynomial.map (algebraMap F Ω) g) =
      τ (MvPolynomial.aeval y (MvPolynomial.map (algebraMap F Ω) g)) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  simpa using l5b2c_key_eval2 τ y g

private lemma l5b2c_gen_aut_stable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {D r : ℕ}
    (gen : Fin r → MvPolynomial (Fin D) Ω)
    (hgen : ∀ i, ∃ g : MvPolynomial (Fin D) F,
      gen i = MvPolynomial.map (algebraMap F Ω) g)
    (τ : Ω ≃ₐ[F] Ω) (y : Fin D → Ω)
    (hy : y ∈ MvPolynomial.zeroLocus Ω (Ideal.span (Set.range gen))) :
    (fun i => τ (y i)) ∈ MvPolynomial.zeroLocus Ω (Ideal.span (Set.range gen)) := by
  rw [MvPolynomial.mem_zeroLocus_iff] at hy ⊢
  have hle : Ideal.span (Set.range gen) ≤
      RingHom.ker (MvPolynomial.aeval (fun i => τ (y i))) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨g, hg⟩ := hgen i
    have hi := hy (gen i) (Ideal.subset_span ⟨i, rfl⟩)
    show MvPolynomial.aeval (fun i => τ (y i)) (gen i) = 0
    rw [hg, l5b2c_key_aeval, ← hg, hi, map_zero]
  intro f hf
  exact hle hf

/-- L5-b2c-1 (Aut-stability of the geometric generic fibre). The equations `l5bGenEq` have
coefficients in `F`, so `R = l5bGen` is stable under every `F`-automorphism of `Ω`
acting coordinatewise. -/
theorem l5b2c_aut_stable (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) :
    ∀ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
      ∀ y ∈ l5bGen S V E, (fun i => τ (y i)) ∈ l5bGen S V E := by
  intro τ y hy
  exact l5b2c_gen_aut_stable (l5bGenEq S V E)
    (fun i => ⟨l5bToK S V (E i), rfl⟩) τ y hy

/-- L5-b2c-2 (normalization of an Aut-semi-invariant polynomial). If each `τ ∈ Aut(Ω/F)`
multiplies a nonzero polynomial `G` by a scalar, then some nonzero scalar multiple of `G` is
fixed coefficientwise by all of `Aut(Ω/F)`. -/
private lemma l5b2c_leadingCoeff_C_mul {n : ℕ} {Ω : Type*} [Field Ω]
    {m : MonomialOrder (Fin n)} (c : Ω) (hc : c ≠ 0) (p : MvPolynomial (Fin n) Ω) :
    m.leadingCoeff (MvPolynomial.C c * p) = c * m.leadingCoeff p := by
  have hdeg : m.degree (MvPolynomial.C c * p) = m.degree p := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
  unfold MonomialOrder.leadingCoeff
  rw [hdeg]
  exact MvPolynomial.coeff_C_mul (m.degree p) c p

private lemma l5b2c_leadingCoeff_map {n : ℕ} {Ω : Type*} [Field Ω]
    {m : MonomialOrder (Fin n)} (τ : Ω →+* Ω) (hτ : Function.Injective τ)
    (p : MvPolynomial (Fin n) Ω) :
    m.leadingCoeff (MvPolynomial.map τ p) = τ (m.leadingCoeff p) := by
  have hsupp : (MvPolynomial.map τ p).support = p.support :=
    MvPolynomial.support_map_of_injective p hτ
  have hdeg : m.degree (MvPolynomial.map τ p) = m.degree p := by
    simp only [MonomialOrder.degree, hsupp]
  change (MvPolynomial.map τ p).coeff (m.degree (MvPolynomial.map τ p)) =
    τ (p.coeff (m.degree p))
  rw [hdeg]
  exact MvPolynomial.coeff_map (f := τ) p (m.degree p)

theorem l5b2c_normalize {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ}
    (G : MvPolynomial (Fin n) Ω) (hG : G ≠ 0)
    (hsemi : ∀ τ : Ω ≃ₐ[F] Ω, ∃ c : Ω, c ≠ 0 ∧
      MvPolynomial.map (τ : Ω →+* Ω) G = MvPolynomial.C c * G) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ τ : Ω ≃ₐ[F] Ω,
      MvPolynomial.map (τ : Ω →+* Ω) (MvPolynomial.C a * G) = MvPolynomial.C a * G := by
  classical
  let m : MonomialOrder (Fin n) := MonomialOrder.degLex
  have hlc_ne : m.leadingCoeff G ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hG
  refine ⟨(m.leadingCoeff G)⁻¹, inv_ne_zero hlc_ne, fun τ => ?_⟩
  obtain ⟨c, hc0, hc⟩ := hsemi τ
  have hmapC : ∀ a : Ω, MvPolynomial.map (τ : Ω →+* Ω)
      (MvPolynomial.C a : MvPolynomial (Fin n) Ω) =
      (MvPolynomial.C (τ a) : MvPolynomial (Fin n) Ω) := fun a => by simp
  have h1 : MvPolynomial.map (τ : Ω →+* Ω)
      (MvPolynomial.C (m.leadingCoeff G)⁻¹ * G) =
      MvPolynomial.C (τ (m.leadingCoeff G)⁻¹) * (MvPolynomial.C c * G) := by
    rw [map_mul, hmapC, hc]
  rw [h1, ← mul_assoc, ← MvPolynomial.C_mul]
  congr 1
  have hlc_map : m.leadingCoeff (MvPolynomial.map (τ : Ω →+* Ω) G) =
      τ (m.leadingCoeff G) :=
    l5b2c_leadingCoeff_map (τ : Ω →+* Ω) τ.injective G
  have hlc_rhs : m.leadingCoeff (MvPolynomial.C c * G) = c * m.leadingCoeff G :=
    l5b2c_leadingCoeff_C_mul c hc0 G
  have hτlc : τ (m.leadingCoeff G) = c * m.leadingCoeff G := by
    rw [← hlc_map, hc, hlc_rhs]
  rw [map_inv₀, hτlc]
  field_simp [hc0, hlc_ne]

/-- L5-b2c-3 (fixed elements are purely inseparable). An element of `Ω = AlgebraicClosure F`
fixed by all of `Aut(Ω/F)` has a `p^k`-th power in `F` (`p = ringChar 𝔽`), so the
coefficients of a normalized polynomial are purely inseparable over `F`. -/
theorem l5b2c_perfect_closure_pow (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (x : l5bOmega S V)
    (hx : ∀ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V, τ x = x) :
    ∃ k : ℕ, ∃ a : l5bField S V, x ^ (ringChar 𝔽 ^ k) = algebraMap (l5bField S V) (l5bOmega S V) a := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let p := ringChar 𝔽
  haveI : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  haveI hCharK : CharP K p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K) p).mp inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K Ω) p).mp hCharK
  haveI : ExpChar K p := inferInstance
  haveI : PerfectField Ω := inferInstance
  let L : IntermediateField K Ω := perfectClosure K Ω
  haveI : PerfectField L := perfectClosure.perfectField K Ω
  haveI : Algebra.IsAlgebraic L Ω := by
    refine ⟨fun z => ?_⟩
    have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
    obtain ⟨q, hq0, hq⟩ := hz
    refine ⟨q.map (algebraMap K L), ?_, ?_⟩
    · intro h0
      apply hq0
      apply Polynomial.map_injective (algebraMap K L) (RingHom.injective _)
      simpa using h0
    · have hcomp : (algebraMap L Ω).comp (algebraMap K L) = algebraMap K Ω := by
        ext a; simp
      rw [← Polynomial.aeval_eq_aeval_map hcomp q z]
      exact hq
  have hSep : Algebra.IsSeparable L Ω :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  by_cases hxL : x ∈ L
  · obtain ⟨n, hn⟩ := (mem_perfectClosure_iff_pow_mem (F := K) (E := Ω) p).mp hxL
    obtain ⟨a, ha⟩ := hn
    exact ⟨n, a, by simpa [p] using ha.symm⟩
  · exfalso
    let q := minpoly L x
    have hint : IsIntegral L x := (Algebra.IsSeparable.isSeparable L x).isIntegral
    have hqsep : q.Separable := Algebra.IsSeparable.isSeparable L x
    have hdeg2 : 2 ≤ q.natDegree := by
      rw [minpoly.two_le_natDegree_iff hint]
      intro hmem
      obtain ⟨y, hy⟩ := hmem
      apply hxL
      rw [← hy]
      exact y.2
    have hqne : q ≠ 0 := minpoly.ne_zero hint
    haveI : Module.IsTorsionFree L Ω := Module.IsTorsionFree.of_smul_eq_zero fun r m hrm => by
      rw [Algebra.smul_def] at hrm
      exact (mul_eq_zero.mp hrm).imp
        (fun h => (RingHom.injective (algebraMap L Ω)) (by simpa using h)) id
    have hsplit : (q.map (algebraMap L Ω)).Splits := IsAlgClosed.splits _
    have hcard : Fintype.card (q.rootSet Ω) = q.natDegree :=
      Polynomial.card_rootSet_eq_natDegree hqsep hsplit
    have hxroot : x ∈ q.rootSet Ω :=
      (Polynomial.mem_rootSet_of_ne hqne).mpr (minpoly.aeval L x)
    have hcard2 : 1 < Fintype.card (q.rootSet Ω) := by omega
    obtain ⟨⟨y, hyroot⟩, hyne⟩ := Fintype.exists_ne_of_one_lt_card hcard2 ⟨x, hxroot⟩
    have hyx : y ≠ x := by
      intro h
      apply hyne
      exact Subtype.ext h
    have hyaeval : (Polynomial.aeval y) q = 0 :=
      (Polynomial.mem_rootSet_of_ne hqne).mp hyroot
    have hKcond : ∀ s ∈ ({x} : Set Ω),
        IsIntegral L s ∧ ((minpoly L s).map (algebraMap L Ω)).Splits := by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact ⟨hint, IsAlgClosed.splits _⟩
    have hxadj : x ∈ IntermediateField.adjoin L ({x} : Set Ω) :=
      IntermediateField.subset_adjoin L {x} (Set.mem_singleton x)
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval
      (F := L) (E := Ω) (K := Ω) (S := {x}) hKcond hxadj hyaeval
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L ({x} : Set Ω)) Ω := by
      refine ⟨fun z => ?_⟩
      have hzint : IsIntegral L z := Algebra.IsSeparable.isIntegral L z
      obtain ⟨q', hq'0, hq'⟩ := hzint.isAlgebraic
      refine ⟨q'.map (algebraMap L (IntermediateField.adjoin L ({x} : Set Ω))), ?_, ?_⟩
      · intro h0
        refine hq'0 (Polynomial.map_injective
          (algebraMap L (IntermediateField.adjoin L ({x} : Set Ω)))
          (RingHom.injective (algebraMap L (IntermediateField.adjoin L ({x} : Set Ω)))) ?_)
        rw [h0, Polynomial.map_zero]
      · have hcomp : (algebraMap (IntermediateField.adjoin L ({x} : Set Ω)) Ω).comp
            (algebraMap L (IntermediateField.adjoin L ({x} : Set Ω))) = algebraMap L Ω := by
          ext a
          exact IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L ({x} : Set Ω)) Ω a
        rw [← Polynomial.aeval_eq_aeval_map hcomp q' z]
        exact hq'
    obtain ⟨ψ, hψ⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := L) (L := IntermediateField.adjoin L ({x} : Set Ω)) (M := Ω) (E := Ω)) φ
    have hψx : ψ x = y := by
      have h1 : ψ x = φ ⟨x, hxadj⟩ := by
        have := congrArg (fun g : IntermediateField.adjoin L ({x} : Set Ω) →ₐ[L] Ω =>
          g ⟨x, hxadj⟩) hψ
        simpa [AlgHom.domRestrict] using this
      rw [hφ] at h1
      exact h1
    have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
    let τ : Ω ≃ₐ[L] Ω := AlgEquiv.ofBijective ψ hbij
    have hτx : τ x = y := hψx
    let τK : Ω ≃ₐ[K] Ω := τ.restrictScalars K
    have hτKx : τK x = y := by
      change τ x = y
      exact hτx
    have hfix := hx τK
    rw [hτKx] at hfix
    exact hyx hfix

/-- Helper (L5-b2c): an automorphism of `Ω` over `K` commutes with polynomial evaluation
after applying it to all coordinates and to all coefficients. -/
private lemma l5b2c_eval_map_aut {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {m : ℕ}
    (τ : Ω ≃ₐ[K] Ω) (x : Fin m → Ω) (g : MvPolynomial (Fin m) Ω) :
    MvPolynomial.eval (fun i => τ (x i)) (MvPolynomial.map (τ : Ω →+* Ω) g) =
      τ (MvPolynomial.eval x g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Helper (L5-b2c): the linear forms `l5bVec` commute with a `K`-automorphism of `Ω`
applied coordinatewise. -/
private lemma l5b2c_l5bVec_aut {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {D μ : ℕ}
    (hμ : μ ≤ D) (τ : Ω ≃ₐ[K] Ω) (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (y : Fin D → Ω) :
    l5bVec hμ L j (fun i => τ (y i)) =
      fun a => τ (l5bVec hμ L j y a) := by
  classical
  funext a
  unfold l5bVec
  refine Fin.addCases (fun b => ?_) (fun d => ?_) a
  · simp only [Fin.append_left, l5bCoordVal]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, τ.commutes]
  · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
    simp only [Fin.append_right, l5bCoordVal]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, τ.commutes]

/-- Helper (L5-b2c): a `K`-automorphism of `Ω` applied coordinatewise is a Zariski
homeomorphism of the affine space, preserving `Ω`-irreducibility of closed sets. -/
private lemma l5b2c_aut_image_isIrredOver {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {D : ℕ} (τ : Ω ≃ₐ[K] Ω) {Z : Set (Fin D → Ω)}
    (hZ : Var.IsIrredOver Ω Ω Z) :
    Var.IsIrredOver Ω Ω ((fun y : Fin D → Ω => fun i => τ (y i)) '' Z) := by
  classical
  let T : (Fin D → Ω) → (Fin D → Ω) := fun y i => τ (y i)
  have hTsym : ∀ y : Fin D → Ω, T (fun i => τ.symm (y i)) = y := by
    intro y; funext i; simp [T]
  have hmapT : ∀ f : MvPolynomial (Fin D) Ω,
      MvPolynomial.map (τ : Ω →+* Ω) (MvPolynomial.map (τ.symm : Ω →+* Ω) f) = f := by
    intro f
    rw [MvPolynomial.map_map]
    have hcomp : (τ : Ω →+* Ω).comp (τ.symm : Ω →+* Ω) = RingHom.id Ω := by
      ext a; simp
    rw [hcomp, MvPolynomial.map_id]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨I, hI⟩ := hZ.1
    refine ⟨Ideal.map (MvPolynomial.map (τ : Ω →+* Ω)) I, ?_⟩
    rw [hI]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : ∀ p ∈ I, MvPolynomial.aeval (R := Ω) y p = 0 :=
        (MvPolynomial.mem_zeroLocus_iff.mp hy)
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro q hq
      have hle : I.map (MvPolynomial.map (τ : Ω →+* Ω)) ≤
          RingHom.ker (MvPolynomial.aeval (R := Ω) (T y)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro p hp
        show MvPolynomial.aeval (R := Ω) (T y) (MvPolynomial.map (τ : Ω →+* Ω) p) = 0
        have h0 : MvPolynomial.aeval (R := Ω) y p = 0 := hy' p hp
        have h0' : MvPolynomial.eval y p = 0 := by
          simpa [MvPolynomial.aeval_eq_eval] using h0
        have h1 : MvPolynomial.eval (T y) (MvPolynomial.map (τ : Ω →+* Ω) p) = 0 := by
          rw [l5b2c_eval_map_aut, h0', map_zero]
        simpa [MvPolynomial.aeval_eq_eval] using h1
      exact RingHom.mem_ker.mp (hle hq)
    · intro hz
      let y : Fin D → Ω := fun i => τ.symm (z i)
      refine ⟨y, ?_, hTsym z⟩
      have hz' : ∀ q ∈ Ideal.map (MvPolynomial.map (τ : Ω →+* Ω)) I,
          MvPolynomial.aeval (R := Ω) z q = 0 :=
        (MvPolynomial.mem_zeroLocus_iff.mp hz)
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro p hp
      have hmem : MvPolynomial.map (τ : Ω →+* Ω) p ∈
          Ideal.map (MvPolynomial.map (τ : Ω →+* Ω)) I :=
        Ideal.mem_map_of_mem _ hp
      have h0 : MvPolynomial.aeval (R := Ω) z (MvPolynomial.map (τ : Ω →+* Ω) p) = 0 :=
        hz' _ hmem
      have h0' : MvPolynomial.eval z (MvPolynomial.map (τ : Ω →+* Ω) p) = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using h0
      have hEq : MvPolynomial.eval z (MvPolynomial.map (τ : Ω →+* Ω) p) =
          τ (MvPolynomial.eval y p) := by
        rw [show z = T y from (hTsym z).symm]
        exact l5b2c_eval_map_aut τ y p
      rw [hEq] at h0'
      have h1 : MvPolynomial.eval y p = 0 := τ.injective (by simpa using h0')
      simpa [MvPolynomial.aeval_eq_eval] using h1
  · obtain ⟨y, hy⟩ := hZ.2.1
    exact ⟨T y, y, hy, rfl⟩
  · have hne : (MvPolynomial.vanishingIdeal Ω (T '' Z)) ≠ ⊤ := by
      intro htop
      obtain ⟨y, hy⟩ := hZ.2.1
      have h1 : (1 : MvPolynomial (Fin D) Ω) ∈ MvPolynomial.vanishingIdeal Ω (T '' Z) := by
        rw [htop]; trivial
      have hval := (MvPolynomial.mem_vanishingIdeal_iff.mp h1) (T y) ⟨y, hy, rfl⟩
      simpa using hval
    refine ⟨hne, fun {f g} hfg => ?_⟩
    let f' : MvPolynomial (Fin D) Ω := MvPolynomial.map (τ.symm : Ω →+* Ω) f
    let g' : MvPolynomial (Fin D) Ω := MvPolynomial.map (τ.symm : Ω →+* Ω) g
    have hfg' : f' * g' ∈ MvPolynomial.vanishingIdeal Ω Z := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      have h0 : MvPolynomial.aeval (R := Ω) (T y) (f * g) = 0 :=
        (MvPolynomial.mem_vanishingIdeal_iff.mp hfg) (T y) ⟨y, hy, rfl⟩
      have h0' : MvPolynomial.eval (T y) (f * g) = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using h0
      have hmapfg : MvPolynomial.map (τ : Ω →+* Ω) (f' * g') = f * g := by
        dsimp [f', g']
        rw [map_mul, hmapT f, hmapT g]
      have hEq := l5b2c_eval_map_aut τ y (f' * g')
      rw [hmapfg, h0'] at hEq
      have h1 : MvPolynomial.eval y (f' * g') = 0 := τ.injective (by simpa using hEq.symm)
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rcases hZ.2.2.mem_or_mem' hfg' with hf | hg
    · left
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hf ⊢
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hf0 : MvPolynomial.aeval (R := Ω) y f' = 0 := hf y hy
      have hf0' : MvPolynomial.eval y f' = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using hf0
      have hval := l5b2c_eval_map_aut τ y f'
      rw [hmapT f, hf0', map_zero] at hval
      rwa [MvPolynomial.aeval_eq_eval]
    · right
      rw [MvPolynomial.mem_vanishingIdeal_iff] at hg ⊢
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hg0 : MvPolynomial.aeval (R := Ω) y g' = 0 := hg y hy
      have hg0' : MvPolynomial.eval y g' = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using hg0
      have hval := l5b2c_eval_map_aut τ y g'
      rw [hmapT g, hg0', map_zero] at hval
      rwa [MvPolynomial.aeval_eq_eval]


/-- Helper (L5-b2c): `l5bVec` computed with the base-changed matrix agrees with the original. -/
private lemma l5b2c_l5bVec_map {K Ω : Type*} [CommSemiring K] [CommSemiring Ω] [Algebra K Ω]
    {D μ : ℕ} (hμ : μ ≤ D) (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (y : Fin D → Ω) :
    l5bVec hμ (L.map (algebraMap K Ω)) j y = l5bVec hμ L j y := by
  classical
  funext a
  unfold l5bVec
  refine Fin.addCases (fun b => ?_) (fun d => ?_) a
  · simp only [Fin.append_left, l5bCoordVal, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
    simp only [Fin.append_right, l5bCoordVal, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp

/-- Helper (L5-b2c): the linear map `y ↦ l5bVec L j y` as an `Ω`-linear map. -/
private noncomputable def l5b2c_lin (K Ω : Type*) [CommSemiring K] [CommSemiring Ω] [Algebra K Ω]
    {D μ : ℕ} (hμ : μ ≤ D) (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) :
    (Fin D → Ω) →ₗ[Ω] (Fin (μ + 1) → Ω) where
  toFun y := l5bVec hμ L j y
  map_add' x y := by
    classical
    funext a
    unfold l5bVec
    refine Fin.addCases (fun b => ?_) (fun d => ?_) a
    · simp only [Fin.append_left, l5bCoordVal, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
      simp only [Fin.append_right, l5bCoordVal, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  map_smul' c x := by
    classical
    funext a
    unfold l5bVec
    refine Fin.addCases (fun b => ?_) (fun d => ?_) a
    · simp only [Fin.append_left, l5bCoordVal, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
      simp only [Fin.append_right, l5bCoordVal, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

/-- Helper (L5-b2c): degree of an irreducible closed set is its `degIrr`. -/
private lemma l5b2c_deg_eq_degIrr {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}
    {Z : Set (Fin m → Ω)} (hZ : Var.IsIrredOver Ω Ω Z) :
    Var.deg Z = Var.degIrr Z := by
  classical
  have hcomp : Var.components Z = {Z} := by
    ext C
    constructor
    · intro hC
      have hCZ : C ⊆ Z := hC.1
      exact Set.mem_singleton_iff.mpr (hC.2.2 Z hCZ (subset_refl Z) hZ).symm
    · intro hC
      rw [Set.mem_singleton_iff] at hC
      rw [hC]
      refine ⟨subset_refl Z, hZ, fun C' hsub hC'sub hC'irr => ?_⟩
      exact le_antisymm hC'sub hsub
  unfold Var.deg
  rw [hcomp]
  simp

/-- Helper (L5-b2c): a `K`-automorphism of `Ω` permutes the components of `l5bGen`. -/
private lemma l5b2c_aut_component (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V)
    {C : Set (Fin S.D → l5bOmega S V)}
    (hC : C ∈ Var.components (l5bGen S V E)) :
    (fun y : Fin S.D → l5bOmega S V => fun i => τ (y i)) '' C ∈
      Var.components (l5bGen S V E) := by
  classical
  let Ω := l5bOmega S V
  let T : (Fin S.D → Ω) → (Fin S.D → Ω) := fun y i => τ (y i)
  let Ts : (Fin S.D → Ω) → (Fin S.D → Ω) := fun y i => τ.symm (y i)
  have hTsT : ∀ y, Ts (T y) = y := by intro y; funext i; simp [T, Ts]
  have hTsub : ∀ Z : Set (Fin S.D → Ω), Z ⊆ l5bGen S V E →
      T '' Z ⊆ l5bGen S V E := by
    intro Z hZ w hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact l5b2c_aut_stable S V E τ y (hZ hy)
  have hTssub : ∀ Z : Set (Fin S.D → Ω), Z ⊆ l5bGen S V E →
      Ts '' Z ⊆ l5bGen S V E := by
    intro Z hZ w hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact l5b2c_aut_stable S V E τ.symm y (hZ hy)
  refine ⟨hTsub C hC.1, l5b2c_aut_image_isIrredOver τ hC.2.1, ?_⟩
  intro C' hsub hC'R hC'irr
  let D : Set (Fin S.D → Ω) := Ts '' C'
  have hDirr : Var.IsIrredOver Ω Ω D := l5b2c_aut_image_isIrredOver τ.symm hC'irr
  have hDR : D ⊆ l5bGen S V E := hTssub C' hC'R
  have hCD : C ⊆ D := by
    intro y hy
    exact ⟨T y, hsub ⟨y, hy, rfl⟩, hTsT y⟩
  have hDC : D = C := hC.2.2 D hCD hDR hDirr
  have hTD : T '' D = C' := by
    ext w
    constructor
    · rintro ⟨y, ⟨w', hw', rfl⟩, rfl⟩
      simpa [T, Ts] using hw'
    · intro hw
      refine ⟨Ts w, ⟨w, hw, rfl⟩, ?_⟩
      funext i; simp [T, Ts]
  rw [← hTD, hDC]



/-- Normalization data (L5-b2c): the chosen equation of a component of the generic fibre, as a
function of the separating matrix and its separating property. -/
noncomputable def l5b2cRawg (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) (C : Set (Fin S.D → l5bOmega S V)) :
    MvPolynomial (Fin (μ + 1)) (l5bOmega S V) := by
  classical
  exact if hC : C ∈ Var.components (l5bGen S V E) then
    Classical.choose (hsep.2 C hC j) else 0

/-- Normalized monic equation of the image of a component (L5-b2c). -/
noncomputable def l5b2cMg (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) (C : Set (Fin S.D → l5bOmega S V)) :
    MvPolynomial (Fin (μ + 1)) (l5bOmega S V) := by
  classical
  exact if hC : C ∈ Var.components (l5bGen S V E) then
    MvPolynomial.C
      ((MonomialOrder.degLex.leadingCoeff
        (l5b2cRawg S V E μ hμ L hsep j C))⁻¹) *
      l5b2cRawg S V E μ hμ L hsep j C
  else 0

/-- Product of the distinct normalized component image equations (L5-b2c). -/
noncomputable def l5b2cG (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) : MvPolynomial (Fin (μ + 1)) (l5bOmega S V) := by
  classical
  let hRcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) (l5bGen S V E) :=
    ⟨Ideal.span (Set.range (l5bGenEq S V E)), rfl⟩
  let comps : Finset (Set (Fin S.D → l5bOmega S V)) :=
    (Var.components_finite hRcl).1.toFinset
  exact ∏ g ∈ comps.image (fun C => l5b2cMg S V E μ hμ L hsep j C), g

/-- Minimal common `p`-power exponent making all coefficients of the family lie in the image
of the base field (L5-b2c). -/
noncomputable def l5b2cExp (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {n : ℕ}
    (G : MvPolynomial (Fin n) (l5bOmega S V)) : ℕ := by
  classical
  exact if h : ∀ β ∈ G.support, ∃ k : ℕ, ∃ a : l5bField S V,
      G.coeff β ^ (ringChar 𝔽 ^ k) =
        algebraMap (l5bField S V) (l5bOmega S V) a then
    G.support.sup (fun β => if hβ : β ∈ G.support then Nat.find (h β hβ) else 0)
  else 0

/-- Helper (L5-b2c): two monic polynomials dividing each other are equal (copy of
`l5b2c_monic_assoc_eq`, needed earlier in the file). -/
private lemma l5b2c5_monic_assoc_eq {n : ℕ} {Ω : Type*} [Field Ω]
    (m : MonomialOrder (Fin n)) {f g : MvPolynomial (Fin n) Ω}
    (hf : m.leadingCoeff f = 1) (hg : m.leadingCoeff g = 1)
    (hfg : f ∣ g) (hgf : g ∣ f) : f = g := by
  classical
  have hzero : m.leadingCoeff (0 : MvPolynomial (Fin n) Ω) = 0 :=
    m.leadingCoeff_eq_zero_iff.mpr rfl
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, hzero] at hf
    exact one_ne_zero hf.symm
  obtain ⟨q, hq⟩ := hfg
  obtain ⟨r, hr⟩ := hgf
  have hqr : q * r = 1 := by
    apply mul_left_cancel₀ hf0
    calc f * (q * r) = f * q * r := by ring
      _ = g * r := by rw [← hq]
      _ = f := hr.symm
      _ = f * 1 := (mul_one f).symm
  have hq_unit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨r, hqr⟩
  obtain ⟨c, hc_unit, hqc⟩ :=
    (MvPolynomial.isUnit_iff_eq_C_of_isReduced (R := Ω) (σ := Fin n)).mp hq_unit
  have hc0 : c ≠ 0 := by
    intro h0
    have hq0' : q = 0 := by rw [hqc, h0, map_zero]
    rw [hq0', zero_mul] at hqr
    exact zero_ne_one hqr
  have hc1 : c = 1 := by
    have h1 := hg
    rw [hq, hqc, mul_comm, l5b2c_leadingCoeff_C_mul c hc0 f, hf, mul_one] at h1
    exact h1
  rw [hq, hqc, hc1]
  simp

/-- Helper (L5-b2c): evaluation of a pulled-back polynomial agrees with evaluation at
`l5bVec` (copy of `l5b2c_eval_comp_same`, needed earlier in the file). -/
private lemma l5b2c5_eval_comp_same {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) Ω) (y : Fin D → Ω) :
    MvPolynomial.eval y (l5bComp hμ L j h) =
      MvPolynomial.eval (l5bVec hμ L j y) h := by
  have h1 := l5b_eval_comp (K := Ω) (Ω := Ω) hμ L j h y
  simpa using h1

/-- L5-b2c helper (basic properties of the product equation `l5b2cG`). The product `G` of the
distinct normalized component image equations is nonzero, nonconstant, has coefficients fixed by
every `F`-automorphism of `Ω`, and vanishes on the image of the generic fibre. -/
theorem l5b2c5_G_props (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) (hRne : (l5bGen S V E).Nonempty) :
    l5b2cG S V E μ hμ L hsep j ≠ 0 ∧
      1 ≤ (l5b2cG S V E μ hμ L hsep j).totalDegree ∧
      (∀ (τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V) (α : Fin (μ + 1) →₀ ℕ),
        τ ((l5b2cG S V E μ hμ L hsep j).coeff α) = (l5b2cG S V E μ hμ L hsep j).coeff α) ∧
      (∀ y ∈ l5bGen S V E, MvPolynomial.eval (l5bVec hμ L j y)
        (l5b2cG S V E μ hμ L hsep j) = 0) ∧
      ∃ T : Finset (MvPolynomial (Fin (μ + 1)) (l5bOmega S V)),
        l5b2cG S V E μ hμ L hsep j = ∏ g ∈ T, g ∧ T.Nonempty ∧ (∀ g ∈ T, Prime g) ∧
        (∀ g ∈ T, ∀ g' ∈ T, Associated g g' → g = g') ∧
        MonomialOrder.degLex.leadingCoeff (l5b2cG S V E μ hμ L hsep j) = 1 ∧
        (∀ g ∈ T, ∀ h : MvPolynomial (Fin (μ + 1)) (l5bOmega S V),
          (∀ y ∈ l5bGen S V E, MvPolynomial.eval (l5bVec hμ L j y) h = 0) → g ∣ h) ∧
        ((∀ C ∈ Var.components (l5bGen S V E), ∀ C' ∈ Var.components (l5bGen S V E),
          ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
            (fun y : Fin S.D → l5bOmega S V => fun i => τ (y i)) '' C = C') →
          ∀ g ∈ T, ∀ g' ∈ T, ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
            MvPolynomial.map (τ : l5bOmega S V →+* l5bOmega S V) g = g') := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let R := l5bGen S V E
  let LΩ : Matrix (Fin S.D) (Fin S.D) Ω := L.map (algebraMap K Ω)
  have hRcl : Var.IsClosedOver Ω Ω R :=
    ⟨Ideal.span (Set.range (l5bGenEq S V E)), rfl⟩
  have hcompFin : (Var.components R).Finite := (Var.components_finite hRcl).1
  have hRunion : R = ⋃₀ Var.components R := (Var.components_finite hRcl).2
  let comps : Finset (Set (Fin S.D → Ω)) := hcompFin.toFinset
  have hmemcomps : ∀ C, C ∈ comps ↔ C ∈ Var.components R := fun C =>
    Set.Finite.mem_toFinset hcompFin
  let rawg : Set (Fin S.D → Ω) → MvPolynomial (Fin (μ + 1)) Ω :=
    fun C => l5b2cRawg S V E μ hμ L hsep j C
  have hrawg_spec : ∀ (C : Set (Fin S.D → Ω)) (hC : C ∈ Var.components R),
      (rawg C ≠ 0 ∧
        (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) (rawg C) = 0) ∧
        (∀ h, (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0) → rawg C ∣ h) ∧
        (∃ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y)
          (MvPolynomial.pderiv (l5bLast μ) (rawg C)) ≠ 0)) := by
    intro C hC
    dsimp only [rawg, l5b2cRawg]
    rw [dif_pos hC]
    exact Classical.choose_spec (hsep.2 C hC j)
  let mo : MonomialOrder (Fin (μ + 1)) := MonomialOrder.degLex
  let mg : Set (Fin S.D → Ω) → MvPolynomial (Fin (μ + 1)) Ω :=
    fun C => l5b2cMg S V E μ hμ L hsep j C
  have hraw_ne : ∀ C (hC : C ∈ Var.components R), rawg C ≠ 0 :=
    fun C hC => (hrawg_spec C hC).1
  have hlc_ne : ∀ C (hC : C ∈ Var.components R), mo.leadingCoeff (rawg C) ≠ 0 :=
    fun C hC => mo.leadingCoeff_ne_zero_iff.mpr (hraw_ne C hC)
  have hmg_def : ∀ C (hC : C ∈ Var.components R),
      mg C = MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹) * rawg C := by
    intro C hC
    dsimp only [mg, l5b2cMg]
    rw [dif_pos hC]
  have hmg_ne : ∀ C (hC : C ∈ Var.components R), mg C ≠ 0 := by
    intro C hC
    rw [hmg_def C hC]
    exact mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr (inv_ne_zero (hlc_ne C hC)))
      (hraw_ne C hC)
  have hmg_monic : ∀ C (hC : C ∈ Var.components R), mo.leadingCoeff (mg C) = 1 := by
    intro C hC
    rw [hmg_def C hC]
    rw [l5b2c_leadingCoeff_C_mul _ (inv_ne_zero (hlc_ne C hC))]
    field_simp [hlc_ne C hC]
  have hmg_van : ∀ C (hC : C ∈ Var.components R), ∀ y ∈ C,
      MvPolynomial.eval (l5bVec hμ LΩ j y) (mg C) = 0 := by
    intro C hC y hy
    rw [hmg_def C hC, map_mul]
    rw [(hrawg_spec C hC).2.1 y hy, mul_zero]
  have hmg_div : ∀ C (hC : C ∈ Var.components R) (h : MvPolynomial (Fin (μ + 1)) Ω),
      (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0) → mg C ∣ h := by
    intro C hC h hh
    obtain ⟨q, rfl⟩ := (hrawg_spec C hC).2.2.1 h hh
    refine ⟨MvPolynomial.C (mo.leadingCoeff (rawg C)) * q, ?_⟩
    rw [hmg_def C hC]
    symm
    calc MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹) * rawg C *
          (MvPolynomial.C (mo.leadingCoeff (rawg C)) * q)
        = (MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹) *
            MvPolynomial.C (mo.leadingCoeff (rawg C))) * (rawg C * q) := by ring
      _ = MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹ *
            mo.leadingCoeff (rawg C)) * (rawg C * q) := by rw [MvPolynomial.C_mul]
      _ = rawg C * q := by
            rw [inv_mul_cancel₀ (hlc_ne C hC)]; simp
  have hmg_dvd_iff : ∀ C (hC : C ∈ Var.components R) (h : MvPolynomial (Fin (μ + 1)) Ω),
      mg C ∣ h ↔ ∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0 := by
    intro C hC h
    constructor
    · rintro ⟨q, rfl⟩ y hy
      rw [map_mul, hmg_van C hC y hy, zero_mul]
    · intro hh
      exact hmg_div C hC h hh
  have hmg_deriv : ∀ C (hC : C ∈ Var.components R), ∃ y ∈ C,
      MvPolynomial.eval (l5bVec hμ LΩ j y)
        (MvPolynomial.pderiv (l5bLast μ) (mg C)) ≠ 0 := by
    intro C hC
    obtain ⟨y, hyC, hne⟩ := (hrawg_spec C hC).2.2.2
    refine ⟨y, hyC, ?_⟩
    rw [hmg_def C hC]
    have hp : MvPolynomial.pderiv (l5bLast μ)
        (MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹) * rawg C) =
        MvPolynomial.C ((mo.leadingCoeff (rawg C))⁻¹) *
          MvPolynomial.pderiv (l5bLast μ) (rawg C) := by
      rw [MvPolynomial.pderiv_C_mul]
    rw [hp, map_mul]
    refine mul_ne_zero ?_ hne
    rw [MvPolynomial.eval_C]
    exact inv_ne_zero (hlc_ne C hC)
  have hmg_deg1 : ∀ C (hC : C ∈ Var.components R), 1 ≤ (mg C).totalDegree := by
    intro C hC
    by_contra hlt
    have h0 : (mg C).totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    obtain ⟨y, -, hne⟩ := hmg_deriv C hC
    rw [hc, MvPolynomial.pderiv_C, map_zero] at hne
    exact hne rfl
  have hmg_prime : ∀ C (hC : C ∈ Var.components R), Prime (mg C) := by
    intro C hC
    have hne := hmg_ne C hC
    refine ⟨hne, ?_, ?_⟩
    · intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨y0, hy0, _⟩ := hmg_deriv C hC
      have h0 : MvPolynomial.eval (l5bVec hμ LΩ j y0) (u : MvPolynomial (Fin (μ + 1)) Ω) = 0 := by
        rw [hu_eq]
        exact hmg_van C hC y0 hy0
      have h1 := congrArg (MvPolynomial.eval (l5bVec hμ LΩ j y0)) (Units.mul_inv u)
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro f g hfg
      have hfgvan : ∀ y ∈ C,
          MvPolynomial.eval (l5bVec hμ LΩ j y) (f * g) = 0 :=
        (hmg_dvd_iff C hC (f * g)).mp hfg
      have hcomp_mem : l5bComp hμ LΩ j f * l5bComp hμ LΩ j g ∈
          vanishingIdeal Ω C := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        have h1 : MvPolynomial.aeval (R := Ω) y (l5bComp hμ LΩ j f * l5bComp hμ LΩ j g) =
            MvPolynomial.eval y (l5bComp hμ LΩ j f * l5bComp hμ LΩ j g) :=
          congrFun (MvPolynomial.aeval_eq_eval (f := y)) _
        rw [h1, map_mul, l5b2c5_eval_comp_same hμ LΩ j f y,
          l5b2c5_eval_comp_same hμ LΩ j g y, ← map_mul]
        exact hfgvan y hy
      have hIprime : (vanishingIdeal Ω C).IsPrime := hC.2.1.2.2
      rcases hIprime.mem_or_mem' hcomp_mem with hfmem | hgmem
      · left
        rw [hmg_dvd_iff C hC f]
        intro y hy
        have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hfmem) y hy
        rwa [MvPolynomial.aeval_eq_eval, l5b2c5_eval_comp_same hμ LΩ j f y] at h0
      · right
        rw [hmg_dvd_iff C hC g]
        intro y hy
        have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hgmem) y hy
        rwa [MvPolynomial.aeval_eq_eval, l5b2c5_eval_comp_same hμ LΩ j g y] at h0
  have hmg_aut : ∀ (τ : Ω ≃ₐ[K] Ω) (C : Set (Fin S.D → Ω)) (hC : C ∈ Var.components R),
      mg ((fun y : Fin S.D → Ω => fun i => τ (y i)) '' C) =
        MvPolynomial.map (τ : Ω →+* Ω) (mg C) := by
    intro τ C hC
    let C' : Set (Fin S.D → Ω) := (fun y : Fin S.D → Ω => fun i => τ (y i)) '' C
    have hC' : C' ∈ Var.components R := l5b2c_aut_component S V E τ hC
    have hvanL : ∀ x ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j x) (mg C) = 0 :=
      fun x hx => hmg_van C hC x hx
    have hvanh : ∀ y ∈ C', MvPolynomial.eval (l5bVec hμ LΩ j y)
          (MvPolynomial.map (τ : Ω →+* Ω) (mg C)) = 0 := by
      rintro y ⟨x, hx, rfl⟩
      have hlt : l5bVec hμ LΩ j (fun i => τ (x i)) =
          fun a => τ (l5bVec hμ LΩ j x a) := by
        rw [l5b2c_l5bVec_map hμ L j (fun i => τ (x i)),
          l5b2c_l5bVec_aut hμ τ L j x, (l5b2c_l5bVec_map hμ L j x).symm]
      rw [hlt, l5b2c_eval_map_aut τ (l5bVec hμ LΩ j x) (mg C), hvanL x hx, map_zero]
    have hdvd1 : mg C' ∣ MvPolynomial.map (τ : Ω →+* Ω) (mg C) :=
      (hmg_dvd_iff C' hC' _).mpr hvanh
    have hdvd2 : MvPolynomial.map (τ : Ω →+* Ω) (mg C) ∣ mg C' := by
      let q : MvPolynomial (Fin (μ + 1)) Ω :=
        MvPolynomial.map (τ.symm : Ω →+* Ω) (mg C')
      have hq_van : ∀ x ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j x) q = 0 := by
        intro x hx
        have hx' : (fun i => τ (x i)) ∈ C' := ⟨x, hx, rfl⟩
        have h0 := hmg_van C' hC' (fun i => τ (x i)) hx'
        have hlt : l5bVec hμ LΩ j (fun i => τ (x i)) =
            fun a => τ (l5bVec hμ LΩ j x a) := by
          rw [l5b2c_l5bVec_map hμ L j (fun i => τ (x i)),
            l5b2c_l5bVec_aut hμ τ L j x, (l5b2c_l5bVec_map hμ L j x).symm]
        rw [hlt] at h0
        have hsymm := l5b2c_eval_map_aut τ.symm
          (fun a => τ (l5bVec hμ LΩ j x a)) (mg C')
        have hfun : (fun i : Fin (μ + 1) => τ.symm (τ (l5bVec hμ LΩ j x i))) =
            l5bVec hμ LΩ j x := by funext a; simp
        rw [hfun] at hsymm
        dsimp only [q]
        rw [hsymm, h0, map_zero]
      have hdvdq : mg C ∣ q := hmg_div C hC q hq_van
      obtain ⟨r, hr⟩ := hdvdq
      have hmapq : MvPolynomial.map (τ : Ω →+* Ω) q = mg C' := by
        dsimp only [q]
        rw [MvPolynomial.map_map]
        have hcomp : (τ : Ω →+* Ω).comp (τ.symm : Ω →+* Ω) = RingHom.id Ω := by
          ext a; simp
        rw [hcomp, MvPolynomial.map_id]
      refine ⟨MvPolynomial.map (τ : Ω →+* Ω) r, ?_⟩
      rw [← map_mul, ← hr, hmapq]
    have hmonic_map : mo.leadingCoeff (MvPolynomial.map (τ : Ω →+* Ω) (mg C)) = 1 := by
      rw [l5b2c_leadingCoeff_map (τ : Ω →+* Ω) τ.injective, hmg_monic C hC]
      exact map_one (τ : Ω →+* Ω)
    exact l5b2c5_monic_assoc_eq mo (hmg_monic C' hC') hmonic_map hdvd1 hdvd2
  -- the product
  let img : Finset (MvPolynomial (Fin (μ + 1)) Ω) := comps.image mg
  have hGdef : l5b2cG S V E μ hμ L hsep j = ∏ g ∈ img, g := by
    unfold l5b2cG
    rfl
  have himg_spec : ∀ g, g ∈ img ↔ ∃ C ∈ Var.components R, mg C = g := by
    intro g
    dsimp only [img]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, (hmemcomps C).mp hC, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, (hmemcomps C).mpr hC, rfl⟩
  have himg_ne : ∀ g, g ∈ img → g ≠ 0 := by
    intro g hg
    obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
    exact hmg_ne C hC
  have hGne : (∏ g ∈ img, g) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact himg_ne
  have hlcG : mo.leadingCoeff (∏ g ∈ img, g) = 1 := by
    have hmon : ∀ g ∈ img, mo.leadingCoeff g = 1 := by
      intro g hg
      obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
      exact hmg_monic C hC
    have key : ∀ t : Finset (MvPolynomial (Fin (μ + 1)) Ω),
        (∀ g ∈ t, mo.leadingCoeff g = 1) → mo.leadingCoeff (∏ g ∈ t, g) = 1 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
          intro ht
          rw [Finset.prod_insert ha, MonomialOrder.leadingCoeff_mul,
            ht a (Finset.mem_insert_self a t),
            ih (fun g hg => ht g (Finset.mem_insert_of_mem hg)), one_mul]
    exact key img hmon
  rw [hGdef]
  refine ⟨hGne, ?_, ?_, ?_, img, rfl, ?_, ?_, ?_, hlcG, ?_, ?_⟩
  rotate_left 3
  · obtain ⟨y, hyR⟩ := hRne
    have hyU : y ∈ ⋃₀ Var.components R := by rw [← hRunion]; exact hyR
    obtain ⟨C, hC, -⟩ := Set.mem_sUnion.mp hyU
    exact ⟨mg C, (himg_spec (mg C)).mpr ⟨C, hC, rfl⟩⟩
  · intro g hg
    obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
    exact hmg_prime C hC
  · intro g hg g' hg' hassoc
    obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
    obtain ⟨C', hC', rfl⟩ := (himg_spec g').mp hg'
    exact l5b2c5_monic_assoc_eq mo (hmg_monic C hC) (hmg_monic C' hC') hassoc.dvd
      hassoc.symm.dvd
  · intro g hg h hh
    obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
    refine hmg_div C hC h fun y hy => ?_
    have hyR : y ∈ R := hRunion ▸ Set.mem_sUnion_of_mem hy hC
    rw [l5b2c_l5bVec_map hμ L j y]
    exact hh y hyR
  · intro htrans g hg g' hg'
    obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hg
    obtain ⟨C', hC', rfl⟩ := (himg_spec g').mp hg'
    obtain ⟨τ, hτ⟩ := htrans C hC C' hC'
    refine ⟨τ, ?_⟩
    rw [← hmg_aut τ C hC, hτ]
  · -- nonconstant
    obtain ⟨y, hyR⟩ := hRne
    have hyU : y ∈ ⋃₀ Var.components R := by rw [← hRunion]; exact hyR
    obtain ⟨C, hC, -⟩ := Set.mem_sUnion.mp hyU
    have hmem : mg C ∈ img := (himg_spec (mg C)).mpr ⟨C, hC, rfl⟩
    rw [← Finset.mul_prod_erase img (fun g => g) hmem]
    have hrest : (∏ g ∈ img.erase (mg C), g) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun g hg => himg_ne g (Finset.mem_of_mem_erase hg)
    rw [MvPolynomial.totalDegree_mul_of_isDomain (hmg_ne C hC) hrest]
    exact (hmg_deg1 C hC).trans (Nat.le_add_right _ _)
  · -- Aut-invariance of the coefficients
    intro τ α
    have hmapS : img.image (fun g => MvPolynomial.map (τ : Ω →+* Ω) g) = img := by
      ext h
      constructor
      · intro hh
        rw [Finset.mem_image] at hh
        obtain ⟨g, hgS, rfl⟩ := hh
        obtain ⟨C, hC, rfl⟩ := (himg_spec g).mp hgS
        have hC' : (fun y : Fin S.D → Ω => fun i => τ (y i)) '' C ∈ Var.components R :=
          l5b2c_aut_component S V E τ hC
        exact (himg_spec _).mpr ⟨_, hC', hmg_aut τ C hC⟩
      · intro hh
        obtain ⟨C, hC, rfl⟩ := (himg_spec h).mp hh
        let Ts : (Fin S.D → Ω) → (Fin S.D → Ω) := fun y i => τ.symm (y i)
        have hC' : Ts '' C ∈ Var.components R :=
          l5b2c_aut_component S V E τ.symm hC
        have hTT : (fun y : Fin S.D → Ω => fun i => τ (y i)) '' (Ts '' C) = C := by
          ext w
          constructor
          · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
            have hzy : (fun i => τ (τ.symm (y i))) = y := by funext i; simp
            change (fun i => τ (τ.symm (y i))) ∈ C
            rw [hzy]
            exact hy
          · intro hw
            refine ⟨Ts w, ⟨w, hw, rfl⟩, ?_⟩
            funext i; simp [Ts]
        have heq := hmg_aut τ (Ts '' C) hC'
        rw [hTT] at heq
        refine Finset.mem_image.mpr ⟨mg (Ts '' C), ?_, ?_⟩
        · exact (himg_spec _).mpr ⟨_, hC', rfl⟩
        · exact heq.symm
    have hinj : Set.InjOn (fun g : MvPolynomial (Fin (μ + 1)) Ω =>
          MvPolynomial.map (τ : Ω →+* Ω) g) (img : Set _) := by
      intro a _ b _ hab
      exact MvPolynomial.map_injective (f := (τ : Ω →+* Ω)) τ.injective hab
    have hGaut : MvPolynomial.map (τ : Ω →+* Ω) (∏ g ∈ img, g) = ∏ g ∈ img, g := by
      rw [map_prod]
      change (∏ g ∈ img, MvPolynomial.map (τ : Ω →+* Ω) g) = ∏ g ∈ img, g
      have hprod := Finset.prod_image (f := fun x : MvPolynomial (Fin (μ + 1)) Ω => x) hinj
      rw [← hprod, hmapS]
    have h := congrArg (fun q : MvPolynomial (Fin (μ + 1)) Ω => q.coeff α) hGaut
    rw [MvPolynomial.coeff_map] at h
    exact h
  · -- vanishing on the image of the generic fibre
    intro y hy
    rw [← l5b2c_l5bVec_map hμ L j y]
    have hyU : y ∈ ⋃₀ Var.components R := by rw [← hRunion]; exact hy
    obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp hyU
    rw [map_prod]
    have hmem : mg C ∈ img := (himg_spec (mg C)).mpr ⟨C, hC, rfl⟩
    exact Finset.prod_eq_zero hmem (hmg_van C hC y hyC)

/-- Helper (L5-b2c): a `p^k`-th power expands as a sum of monomials with scaled exponents
and powered coefficients (copy of `l5b2c_pow_eq_sum_monomial`, needed earlier in the file). -/
private lemma l5b2c5_pow_eq_sum_monomial {σ R : Type*} [CommRing R] [DecidableEq σ]
    (p k : ℕ) [ExpChar R p] (f : MvPolynomial σ R) :
    f ^ (p ^ k) =
      ∑ β ∈ f.support, MvPolynomial.monomial (p ^ k • β) (f.coeff β ^ (p ^ k)) := by
  classical
  rw [← MvPolynomial.map_iterateFrobenius_expand p f k]
  conv_lhs => rw [MvPolynomial.as_sum f]
  simp only [map_sum, MvPolynomial.expand_monomial, MvPolynomial.map_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1

/-- Helper (L5-b2c): scalar extension of a finite sum of monomials (copy of
`l5b2c_map_sum_monomial`, needed earlier in the file). -/
private lemma l5b2c5_map_sum_monomial {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [DecidableEq σ] (s : Finset (σ →₀ ℕ)) (e : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → K) :
    MvPolynomial.map (algebraMap K Ω)
        (∑ β ∈ s, MvPolynomial.monomial (e β) (c β)) =
      ∑ β ∈ s, MvPolynomial.monomial (e β) (algebraMap K Ω (c β)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, map_add, MvPolynomial.map_monomial, ih]

/-- L5-b2c helper (descent at the minimal exponent). If every coefficient of `G` is fixed by
all `F`-automorphisms of `Ω`, then `G ^ (p ^ l5b2cExp G)` has coefficients in `F`. -/
theorem l5b2c5_descend (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {n : ℕ} (G : MvPolynomial (Fin n) (l5bOmega S V))
    (hfix : ∀ (τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V) (α : Fin n →₀ ℕ),
      τ (G.coeff α) = G.coeff α) :
    ∃ Hj : MvPolynomial (Fin n) (l5bField S V),
      MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) Hj =
        G ^ (ringChar 𝔽 ^ l5b2cExp S V G) := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let p := ringChar 𝔽
  haveI : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  haveI hCharK : CharP K p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K) p).mp inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K Ω) p).mp hCharK
  haveI : ExpChar Ω p := ExpChar.prime (Fact.out : p.Prime)
  have hall : ∀ β ∈ G.support, ∃ k : ℕ, ∃ a : K,
      G.coeff β ^ (ringChar 𝔽 ^ k) = algebraMap K Ω a :=
    fun β _ => l5b2c_perfect_closure_pow S V _ (fun τ => hfix τ β)
  have hk : ∀ β ∈ G.support, ∃ a : K,
      algebraMap K Ω a = G.coeff β ^ (p ^ l5b2cExp S V G) := by
    intro β hβ
    have hk0 : ∃ k0, k0 ≤ l5b2cExp S V G ∧ ∃ a : K,
        G.coeff β ^ (ringChar 𝔽 ^ k0) = algebraMap K Ω a := by
      refine ⟨Nat.find (hall β hβ), ?_, Nat.find_spec (hall β hβ)⟩
      unfold l5b2cExp
      rw [dif_pos hall]
      calc Nat.find (hall β hβ) =
            (fun β => if hβ : β ∈ G.support then Nat.find (hall β hβ) else 0) β := by
              simp only [dif_pos hβ]
        _ ≤ _ := by
          convert Finset.le_sup (f := fun β => if hβ : β ∈ G.support then
            Nat.find (hall β hβ) else 0) hβ
    obtain ⟨k0, hle, a, ha⟩ := hk0
    refine ⟨a ^ (p ^ (l5b2cExp S V G - k0)), ?_⟩
    rw [map_pow, ← ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  let k := l5b2cExp S V G
  let b : (Fin n →₀ ℕ) → K := fun β =>
    if hβ : β ∈ G.support then Classical.choose (hk β hβ) else 0
  have hb : ∀ β ∈ G.support, algebraMap K Ω (b β) = G.coeff β ^ (p ^ k) := by
    intro β hβ
    simp only [b, dif_pos hβ]
    exact Classical.choose_spec (hk β hβ)
  refine ⟨∑ β ∈ G.support, MvPolynomial.monomial (p ^ k • β) (b β), ?_⟩
  have hpow : G ^ (p ^ k) =
      ∑ β ∈ G.support, MvPolynomial.monomial (p ^ k • β) (G.coeff β ^ (p ^ k)) := by
    exact l5b2c5_pow_eq_sum_monomial p k G
  change _ = G ^ (p ^ k)
  rw [hpow, l5b2c5_map_sum_monomial G.support (fun β => p ^ k • β) b]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [hb β hβ]

section l5tSection

variable {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Purely inseparable descent of powers of polynomials. -/
theorem l5t_pow_mem_range {E : Type*} [Field E] [Algebra E Ω] [IsPurelyInseparable E Ω]
    (q : ℕ) [ExpChar E q] [ExpChar Ω q] (f : MvPolynomial σ Ω) :
    ∃ N : ℕ, f ^ q ^ N ∈ (MvPolynomial.map (σ := σ) (algebraMap E Ω)).range := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, b, hb⟩ := IsPurelyInseparable.pow_mem E q a
    exact ⟨n, MvPolynomial.C b, by simp [hb]⟩
  | add f g hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨m + n, ?_⟩
    rw [add_pow_expChar_pow]
    refine add_mem ?_ ?_
    · rw [pow_add, pow_mul]; exact pow_mem hm _
    · rw [pow_add, mul_comm, pow_mul]; exact pow_mem hn _
  | mul_X f i hf =>
    obtain ⟨m, hm⟩ := hf
    refine ⟨m, ?_⟩
    rw [mul_pow]
    exact mul_mem hm ⟨X i ^ q ^ m, by simp⟩

/-- Primes of `Ω[σ]` are determined by their contraction to `E[σ]` when `Ω / E` is purely
inseparable. -/
theorem l5t_prime_eq_of_comap {E : Type*} [Field E] [Algebra E Ω] [IsPurelyInseparable E Ω]
    (Q Q' : Ideal (MvPolynomial σ Ω)) [Q.IsPrime] [hQ' : Q'.IsPrime]
    (h : Q.comap (MvPolynomial.map (algebraMap E Ω)) =
      Q'.comap (MvPolynomial.map (algebraMap E Ω))) : Q = Q' := by
  have key : ∀ (Q Q' : Ideal (MvPolynomial σ Ω)), Q'.IsPrime →
      Q.comap (MvPolynomial.map (algebraMap E Ω)) =
        Q'.comap (MvPolynomial.map (algebraMap E Ω)) → Q ≤ Q' := by
    intro Q Q' hQ' h f hf
    have : ExpChar Ω (ringExpChar E) :=
      expChar_of_injective_algebraMap (algebraMap E Ω).injective (ringExpChar E)
    obtain ⟨N, g, hg⟩ := l5t_pow_mem_range (σ := σ) (E := E) (ringExpChar E) f
    have h1 : g ∈ Q.comap (MvPolynomial.map (algebraMap E Ω)) := by
      rw [Ideal.mem_comap, hg]; exact Q.pow_mem_of_mem hf _ (pow_pos (expChar_pos E (ringExpChar E)) N)
    rw [h, Ideal.mem_comap, hg] at h1
    exact hQ'.mem_of_pow_mem _ h1
  exact le_antisymm (key Q Q' hQ' h) (key Q' Q inferInstance h.symm)

/-- A prime of `L[σ]` minimal over the extension of a prime `P` of `K[σ]` contracts to `P`
(going down for the flat extension `K[σ] → L[σ]`). -/
theorem l5t_comap_eq_of_minimal (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (Q : Ideal (MvPolynomial σ Ω)) [hQ : Q.IsPrime]
    (hPQ : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q)
    (hmin : ∀ Q' : Ideal (MvPolynomial σ Ω), Q'.IsPrime →
      P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q' → Q' ≤ Q → Q' = Q) :
    Q.comap (MvPolynomial.map (algebraMap K Ω)) = P := by
  let := l5a4PolyAlg K Ω σ
  have : Module.FaithfullyFlat (MvPolynomial σ K) (MvPolynomial σ Ω) :=
    Module.FaithfullyFlat.of_linearEquiv _ _ (l5a4TensorEquiv K Ω σ).symm
  have : Q.LiesOver (Q.under (MvPolynomial σ K)) := ⟨rfl⟩
  have hle : P ≤ Q.under (MvPolynomial σ K) := Ideal.map_le_iff_le_comap.1 hPQ
  obtain ⟨Q0, hQ0Q, hQ0, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := MvPolynomial σ K) (p := P) (q := Q.under (MvPolynomial σ K)) Q hle
  have hPQ0 : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q0 :=
    Ideal.map_le_iff_le_comap.2 hlies.over.le
  have := hmin Q0 hQ0 hPQ0 hQ0Q
  subst this
  exact hlies.over.symm


/-- Coefficientwise action of `Gal(L/k)` on `L[σ]` (local helper for `l5t_transitive`). -/
noncomputable def l5tAct (k R σ : Type*) [Field k] [Field R] [Algebra k R] :
    MulSemiringAction (R ≃ₐ[k] R) (MvPolynomial σ R) where
  smul g f := MvPolynomial.map (g : R →+* R) f
  one_smul f := by
    change MvPolynomial.map _ f = f
    rw [show ((1 : R ≃ₐ[k] R) : R →+* R) = RingHom.id R from rfl, MvPolynomial.map_id]
  mul_smul g h f := by
    change MvPolynomial.map _ f = MvPolynomial.map _ (MvPolynomial.map _ f)
    rw [MvPolynomial.map_map]
    rfl
  smul_zero g := map_zero (MvPolynomial.map (g : R →+* R))
  smul_add g f f' := map_add (MvPolynomial.map (g : R →+* R)) f f'
  smul_one g := map_one (MvPolynomial.map (g : R →+* R))
  smul_mul g f f' := map_mul (MvPolynomial.map (g : R →+* R)) f f'

lemma l5tAct_smul_def {k R σ : Type*} [Field k] [Field R] [Algebra k R] (g : R ≃ₐ[k] R)
    (f : MvPolynomial σ R) :
    (l5tAct k R σ).toSMul.smul g f = MvPolynomial.map (g : R →+* R) f := rfl

/-- Core of `l5t_transitive`, for an intermediate Galois extension `E` with `Ω / E` purely
inseparable. -/
theorem l5t_transitive_aux {E : Type*} [Field E] [Algebra K E] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsGalois K E] [IsPurelyInseparable E Ω] [Normal K Ω]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (Q₁ Q₂ : Ideal (MvPolynomial σ Ω)) [Q₁.IsPrime] [Q₂.IsPrime]
    (hPQ₁ : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q₁)
    (hmin₁ : ∀ Q' : Ideal (MvPolynomial σ Ω), Q'.IsPrime →
      P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q' → Q' ≤ Q₁ → Q' = Q₁)
    (hPQ₂ : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q₂)
    (hmin₂ : ∀ Q' : Ideal (MvPolynomial σ Ω), Q'.IsPrime →
      P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q' → Q' ≤ Q₂ → Q' = Q₂) :
    ∃ τ : Ω ≃ₐ[K] Ω, Q₂ = Q₁.comap (MvPolynomial.map (τ.symm : Ω →+* Ω)) := by
  classical
  letI : Algebra (MvPolynomial σ K) (MvPolynomial σ E) := l5a4PolyAlg K E σ
  letI : MulSemiringAction (E ≃ₐ[K] E) (MvPolynomial σ E) := l5tAct K E σ
  letI : MulAction (E ≃ₐ[K] E) (MvPolynomial σ E) := (l5tAct K E σ).toMulAction
  letI : SMul (E ≃ₐ[K] E) (MvPolynomial σ E) := (l5tAct K E σ).toSMul
  letI : TopologicalSpace (MvPolynomial σ E) := ⊥
  have : DiscreteTopology (MvPolynomial σ E) := ⟨rfl⟩
  have hsmul : ∀ (g : E ≃ₐ[K] E) (f : MvPolynomial σ E),
      g • f = MvPolynomial.map (g : E →+* E) f := fun _ _ => rfl
  have : SMulCommClass (E ≃ₐ[K] E) (MvPolynomial σ K) (MvPolynomial σ E) := ⟨fun g a b => by
    rw [hsmul, hsmul, Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    change MvPolynomial.map _ (MvPolynomial.map _ a) = MvPolynomial.map _ a
    rw [MvPolynomial.map_map,
      show (g : E →+* E).comp (algebraMap K E) = algebraMap K E from
        RingHom.ext fun x => g.commutes x]⟩
  have : Algebra.IsInvariant (MvPolynomial σ K) (MvPolynomial σ E) (E ≃ₐ[K] E) := ⟨fun b hb => by
    have hc : (b.coeffs : Set E) ⊆ Set.range (algebraMap K E) := by
      intro c hc
      obtain ⟨α, hα, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      have hfix : b.coeff α ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) := by
        rintro ⟨g, -⟩
        have := congrArg (fun f : MvPolynomial σ E => f.coeff α) (hb g)
        rw [hsmul, MvPolynomial.coeff_map] at this
        exact this
      rw [InfiniteGalois.fixedField_bot] at hfix
      exact IntermediateField.mem_bot.1 hfix
    obtain ⟨a, ha⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.2 hc
    exact ⟨a, ha⟩⟩
  have : ContinuousSMul (E ≃ₐ[K] E) (MvPolynomial σ E) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro f
    let U : Set (E ≃ₐ[K] E) :=
      ⋂ α ∈ f.support, (MulAction.stabilizer (E ≃ₐ[K] E) (f.coeff α) : Set (E ≃ₐ[K] E))
    have hU : IsOpen U := isOpen_biInter_finset fun α _ => stabilizer_isOpen_of_isIntegral _
    have h1 : (1 : E ≃ₐ[K] E) ∈ U := by simp [U]
    have hsub : U ⊆ (MulAction.stabilizer (E ≃ₐ[K] E) f : Set (E ≃ₐ[K] E)) := by
      intro g hg
      simp only [U, Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hg
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, hsmul]
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [MvPolynomial.coeff_map]
      by_cases hα : α ∈ f.support
      · exact hg α hα
      · rw [MvPolynomial.notMem_support_iff.1 hα, map_zero]
    exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds h1) hsub)
  have hunder : ∀ Q : Ideal (MvPolynomial σ Ω),
      (Q.comap (MvPolynomial.map (algebraMap E Ω))).under (MvPolynomial σ K) =
        Q.comap (MvPolynomial.map (algebraMap K Ω)) := by
    intro Q
    ext p
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
    change MvPolynomial.map _ (MvPolynomial.map _ p) ∈ Q ↔ _
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have : (Q₁.comap (MvPolynomial.map (algebraMap E Ω))).IsPrime := Ideal.comap_isPrime _ _
  have : (Q₂.comap (MvPolynomial.map (algebraMap E Ω))).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := MvPolynomial σ K) (G := E ≃ₐ[K] E)
    (Q₁.comap (MvPolynomial.map (algebraMap E Ω))) (Q₂.comap (MvPolynomial.map (algebraMap E Ω)))
    (by rw [hunder, hunder, l5t_comap_eq_of_minimal P Q₁ hPQ₁ hmin₁,
        l5t_comap_eq_of_minimal P Q₂ hPQ₂ hmin₂])
  let τ : Ω ≃ₐ[K] Ω := g.liftNormal Ω
  have hτ : ∀ x : E, τ.symm (algebraMap E Ω x) = algebraMap E Ω (g.symm x) := by
    intro x
    apply τ.injective
    rw [AlgEquiv.apply_symm_apply]
    simp [τ]
  refine ⟨τ, ?_⟩
  have : (Q₁.comap (MvPolynomial.map (τ.symm : Ω →+* Ω))).IsPrime := Ideal.comap_isPrime _ _
  refine l5t_prime_eq_of_comap (E := E) _ _ ?_
  rw [hg]
  ext f
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_comap, hsmul]
  change MvPolynomial.map _ (MvPolynomial.map _ _) ∈ Q₁ ↔
    MvPolynomial.map _ (MvPolynomial.map _ _) ∈ Q₁
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  have hcomp : (algebraMap E Ω).comp ((g⁻¹ : E ≃ₐ[K] E) : E →+* E) =
      (τ.symm : Ω →+* Ω).comp (algebraMap E Ω) := RingHom.ext fun x => (hτ x).symm
  rw [hcomp]

/-- Transitivity of `Aut(Ω/K)` on the primes of `Ω[σ]` minimal over the extension of a prime of
`K[σ]`, for `Ω / K` normal (Bourbaki, Alg. Comm. V §2.2, Thm. 2). Route: contract to the
separable closure `Ks` (Galois over `K`, so the profinite transitivity theorem
`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` applies, both contractions lying over
`P` by going down), lift the Galois element to `Ω` (`AlgEquiv.liftNormal`), and conclude since
`Ω / Ks` is purely inseparable (`l5t_prime_eq_of_comap`). -/
theorem l5t_transitive [Normal K Ω] (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (Q₁ Q₂ : Ideal (MvPolynomial σ Ω)) [Q₁.IsPrime] [Q₂.IsPrime]
    (hPQ₁ : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q₁)
    (hmin₁ : ∀ Q' : Ideal (MvPolynomial σ Ω), Q'.IsPrime →
      P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q' → Q' ≤ Q₁ → Q' = Q₁)
    (hPQ₂ : P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q₂)
    (hmin₂ : ∀ Q' : Ideal (MvPolynomial σ Ω), Q'.IsPrime →
      P.map (MvPolynomial.map (algebraMap K Ω)) ≤ Q' → Q' ≤ Q₂ → Q' = Q₂) :
    ∃ τ : Ω ≃ₐ[K] Ω, Q₂ = Q₁.comap (MvPolynomial.map (τ.symm : Ω →+* Ω)) :=
  l5t_transitive_aux (E := separableClosure K Ω) P Q₁ Q₂ hPQ₁ hmin₁ hPQ₂ hmin₂

end l5tSection

/-- Helper (L5-b2c): evaluation at a conjugated point. -/
private lemma l5t_eval_conj {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω] (ρ : Ω ≃ₐ[K] Ω)
    (x : σ → Ω) (h : MvPolynomial σ Ω) :
    MvPolynomial.eval (fun i => ρ (x i)) h =
      ρ (MvPolynomial.eval x (MvPolynomial.map (ρ.symm : Ω →+* Ω) h)) := by
  rw [MvPolynomial.eval_map]
  change _ = (ρ : Ω →+* Ω) (MvPolynomial.eval₂ _ x h)
  rw [MvPolynomial.eval₂_comp_left]
  have : (ρ : Ω →+* Ω).comp (ρ.symm : Ω →+* Ω) = RingHom.id Ω :=
    RingHom.ext fun a => ρ.apply_symm_apply a
  rw [this]
  rfl

/-- L5-b2c helper (transitivity; geometric). The `F`-automorphisms of `Ω` act
transitively on the components of the geometric generic fibre. Proof: the generic fibre
is `F`-irreducible (`l5b1a_generic_prime`: its ideal `P` over `F` is prime), the components of
`R` correspond to the minimal primes over `P Ω[Y]` (`l5b1a_comp_minimal`), and `Aut(Ω/F)`
permutes these transitively (`l5t_transitive`, Bourbaki, Alg. Comm. V §2.2, Thm. 2). -/
private theorem l5b2c5_aut_transitive (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    ∀ C ∈ Var.components (l5bGen S V E), ∀ C' ∈ Var.components (l5bGen S V E),
      ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
        (fun y : Fin S.D → l5bOmega S V => fun i => τ (y i)) '' C = C' := by
  classical
  intro C hC C' hC'
  obtain ⟨P, hP, hJP, hPJ⟩ :=
    l5b1a_generic_prime S hV hW hsub hdom hdim hH hEvan hEdeg hWzero
  have hspan : Ideal.span (Set.range (l5bGenEq S V E)) =
      (Ideal.span (Set.range fun i => l5bToK S V (E i))).map
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hconv : ∀ Q : Ideal (MvPolynomial (Fin S.D) (l5bOmega S V)), Q.IsPrime →
      Ideal.span (Set.range (l5bGenEq S V E)) ≤ Q →
      P.map (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) ≤ Q := by
    intro Q hQ hQJ
    refine Ideal.map_le_iff_le_comap.2 (fun p hp => ?_)
    obtain ⟨n, hn⟩ := hPJ hp
    have h2 : MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (p ^ n) ∈
        Ideal.span (Set.range (l5bGenEq S V E)) := by
      rw [hspan]
      exact Ideal.mem_map_of_mem _ hn
    rw [map_pow] at h2
    exact hQ.mem_of_pow_mem n (hQJ h2)
  have hconv' : ∀ Q : Ideal (MvPolynomial (Fin S.D) (l5bOmega S V)),
      P.map (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) ≤ Q →
      Ideal.span (Set.range (l5bGenEq S V E)) ≤ Q := by
    intro Q hQ
    rw [hspan]
    exact (Ideal.map_mono hJP).trans hQ
  obtain ⟨hp1, hs1, hm1⟩ := l5b1a_comp_minimal S hC
  obtain ⟨hp2, hs2, hm2⟩ := l5b1a_comp_minimal S hC'
  obtain ⟨τ, hτ⟩ := l5t_transitive P (MvPolynomial.vanishingIdeal (l5bOmega S V) C)
    (MvPolynomial.vanishingIdeal (l5bOmega S V) C') (hconv _ hp1 hs1)
    (fun Q' hQ' h1 h2 => hm1 Q' hQ' (hconv' Q' h1) h2) (hconv _ hp2 hs2)
    (fun Q' hQ' h1 h2 => hm2 Q' hQ' (hconv' Q' h1) h2)
  refine ⟨τ, ?_⟩
  have hCeq : MvPolynomial.zeroLocus (l5bOmega S V)
      (MvPolynomial.vanishingIdeal (l5bOmega S V) C) = C :=
    zeroLocus_vanishingIdeal_eq_of_isClosed hC.2.1.1
  have hC'eq : MvPolynomial.zeroLocus (l5bOmega S V)
      (MvPolynomial.vanishingIdeal (l5bOmega S V) C') = C' :=
    zeroLocus_vanishingIdeal_eq_of_isClosed hC'.2.1.1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hC'eq, MvPolynomial.mem_zeroLocus_iff]
    intro h hh
    rw [hτ, Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff] at hh
    have h0 := hh x hx
    change MvPolynomial.eval x _ = 0 at h0
    change MvPolynomial.eval _ h = 0
    rw [l5t_eval_conj τ x h, h0, map_zero]
  · intro hy
    refine ⟨fun i => τ.symm (y i), ?_, funext fun i => τ.apply_symm_apply (y i)⟩
    rw [← hCeq, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hh : MvPolynomial.map (τ : l5bOmega S V →+* l5bOmega S V) f ∈
        MvPolynomial.vanishingIdeal (l5bOmega S V) C' := by
      rw [hτ, Ideal.mem_comap, MvPolynomial.map_map]
      have : (τ.symm : l5bOmega S V →+* l5bOmega S V).comp (τ : l5bOmega S V →+* l5bOmega S V) =
          RingHom.id _ := RingHom.ext fun a => τ.symm_apply_apply a
      rw [this, MvPolynomial.map_id]
      exact hf
    rw [← hC'eq, MvPolynomial.mem_zeroLocus_iff] at hy
    have h0 := hy _ hh
    change MvPolynomial.eval y _ = 0 at h0
    change MvPolynomial.eval _ f = 0
    rw [l5t_eval_conj τ.symm y f, AlgEquiv.symm_symm, h0, map_zero]

/-- Helper (L5-b2c): divisibility of `MvPolynomial`s descends along a field extension (apply a
`K`-linear retraction `Ω → K` to the coefficients of the cofactor). -/
private theorem l5b2c5_dvd_of_map_dvd {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {f g : MvPolynomial σ K}
    (h : MvPolynomial.map (algebraMap K Ω) f ∣ MvPolynomial.map (algebraMap K Ω) g) :
    f ∣ g := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K Ω)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap K Ω).injective)
  have hφ1 : ∀ a : K, φ (algebraMap K Ω a) = a := fun a => by
    simpa using LinearMap.congr_fun hφ a
  obtain ⟨q, hq⟩ := h
  let q' : MvPolynomial σ K := ∑ b ∈ q.support, MvPolynomial.monomial b (φ (q.coeff b))
  have hq' : ∀ b, q'.coeff b = φ (q.coeff b) := by
    intro b
    simp only [q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hb, map_zero]
  refine ⟨q', ?_⟩
  ext α
  have h1 := congrArg (fun P : MvPolynomial σ Ω => φ (P.coeff α)) hq
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_mul, map_sum, hφ1] at h1
  rw [h1, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hq', ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

/-- Helper (L5-b2c): leading coefficients commute with an injective scalar map. -/
private lemma l5b2c5_leadingCoeff_map {n : ℕ} {K Ω : Type*} [Field K] [Field Ω]
    {m : MonomialOrder (Fin n)} (f : K →+* Ω) (hf : Function.Injective f)
    (P : MvPolynomial (Fin n) K) :
    m.leadingCoeff (MvPolynomial.map f P) = f (m.leadingCoeff P) := by
  have hsupp : (MvPolynomial.map f P).support = P.support :=
    MvPolynomial.support_map_of_injective P hf
  have hdeg : m.degree (MvPolynomial.map f P) = m.degree P := by
    simp only [MonomialOrder.degree, hsupp]
  change (MvPolynomial.map f P).coeff (m.degree (MvPolynomial.map f P)) =
    f (P.coeff (m.degree P))
  rw [hdeg, MvPolynomial.coeff_map]

/-- Helper (L5-b2c): a product of pairwise non-associated primes, each dividing `f`, divides
`f`. -/
private lemma l5b2c5_prod_primes_dvd {R : Type*} [CommRing R] [IsDomain R]
    (T : Finset R) (hprime : ∀ g ∈ T, Prime g)
    (hnassoc : ∀ g ∈ T, ∀ g' ∈ T, Associated g g' → g = g') (f : R)
    (hdvd : ∀ g ∈ T, g ∣ f) : (∏ g ∈ T, g) ∣ f := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have hT : ∀ g ∈ T, Prime g := fun g hg => hprime g (Finset.mem_insert_of_mem hg)
      have hnT : ∀ g ∈ T, ∀ g' ∈ T, Associated g g' → g = g' := fun g hg g' hg' =>
        hnassoc g (Finset.mem_insert_of_mem hg) g' (Finset.mem_insert_of_mem hg')
      obtain ⟨q, hq⟩ := ih hT hnT f (fun g hg => hdvd g (Finset.mem_insert_of_mem hg))
      have hpa : Prime a := hprime a (Finset.mem_insert_self a T)
      have hadvd : a ∣ (∏ g ∈ T, g) * q := hq ▸ hdvd a (Finset.mem_insert_self a T)
      rcases hpa.dvd_or_dvd hadvd with hP | hQ
      · exfalso
        obtain ⟨g, hg, hag⟩ := hpa.exists_mem_finset_dvd hP
        have hassoc : Associated a g :=
          hpa.associated_of_dvd (hprime g (Finset.mem_insert_of_mem hg)) hag
        have := hnassoc a (Finset.mem_insert_self a T) g (Finset.mem_insert_of_mem hg) hassoc
        exact ha (this ▸ hg)
      · obtain ⟨q', rfl⟩ := hQ
        exact ⟨q', by rw [hq]; ring⟩

/-- Helper (L5-b2c): the set of exponents `e` with `G ^ e` defined over `F` is closed under
`gcd`. -/
private lemma l5b2c5_pow_range_gcd {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    (G : MvPolynomial (Fin n) Ω) (hG : G ≠ 0) (a b : ℕ)
    (ha : ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.map (algebraMap K Ω) Q = G ^ a)
    (hb : ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.map (algebraMap K Ω) Q = G ^ b) :
    ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.map (algebraMap K Ω) Q = G ^ Nat.gcd a b := by
  classical
  let P : ℕ → Prop := fun e => ∃ Q : MvPolynomial (Fin n) K,
    MvPolynomial.map (algebraMap K Ω) Q = G ^ e
  have hsub : ∀ m e, m ≤ e → P m → P e → P (e - m) := by
    rintro m e hme ⟨Qm, hQm⟩ ⟨Qe, hQe⟩
    have hdvd : MvPolynomial.map (algebraMap K Ω) Qm ∣ MvPolynomial.map (algebraMap K Ω) Qe := by
      rw [hQm, hQe]
      exact pow_dvd_pow G hme
    obtain ⟨Q, hQ⟩ := l5b2c5_dvd_of_map_dvd hdvd
    refine ⟨Q, ?_⟩
    have h1 : G ^ m * MvPolynomial.map (algebraMap K Ω) Q = G ^ m * G ^ (e - m) := by
      calc G ^ m * MvPolynomial.map (algebraMap K Ω) Q
          = MvPolynomial.map (algebraMap K Ω) Qm * MvPolynomial.map (algebraMap K Ω) Q := by
            rw [hQm]
        _ = MvPolynomial.map (algebraMap K Ω) Qe := by rw [← map_mul, ← hQ]
        _ = G ^ m * G ^ (e - m) := by rw [hQe, ← pow_add, Nat.add_sub_of_le hme]
    exact mul_left_cancel₀ (pow_ne_zero m hG) h1
  have hmul : ∀ m q, P m → P (q * m) := by
    rintro m q ⟨Qm, hQm⟩
    exact ⟨Qm ^ q, by rw [map_pow, hQm, ← pow_mul, mul_comm]⟩
  have key : ∀ m e, P m → P e → P (Nat.gcd m e) := by
    intro m e
    induction m, e using Nat.gcd.induction with
    | H0 e => intro _ he; simpa using he
    | H1 m e hm ih =>
        intro hPm hPe
        rw [Nat.gcd_rec]
        refine ih ?_ hPm
        have hle : (e / m) * m ≤ e := Nat.div_mul_le_self e m
        have h := hsub _ _ hle (hmul m (e / m) hPm) hPe
        have hmod : e - e / m * m = e % m := by
          have := Nat.div_add_mod e m
          rw [mul_comm] at this
          omega
        rwa [hmod] at h
  exact key a b ha hb

/-- L5-b2c helper (the `F`-prime case of `l5b2c5_Gpow_dvd`). Let `G` be the monic product of
pairwise non-associated primes `T`, with `Aut(Ω/F)`-fixed coefficients and `Aut(Ω/F)` transitive
on `T`. If an `F`-prime `ρ` is divisible over `Ω` by every element of `T`, then
`G ^ (p ^ l5b2cExp G)` divides `ρ` over `Ω`. -/
theorem l5b2c5_Gpow_dvd_prime (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {n : ℕ} (G : MvPolynomial (Fin n) (l5bOmega S V))
    (T : Finset (MvPolynomial (Fin n) (l5bOmega S V)))
    (hG : G = ∏ g ∈ T, g) (hTne : T.Nonempty)
    (hprime : ∀ g ∈ T, Prime g)
    (hnassoc : ∀ g ∈ T, ∀ g' ∈ T, Associated g g' → g = g')
    (hmonic : MonomialOrder.degLex.leadingCoeff G = 1)
    (hfix : ∀ (τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V) (α : Fin n →₀ ℕ),
      τ (G.coeff α) = G.coeff α)
    (horbit : ∀ g ∈ T, ∀ g' ∈ T, ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
      MvPolynomial.map (τ : l5bOmega S V →+* l5bOmega S V) g = g')
    (ρ : MvPolynomial (Fin n) (l5bField S V)) (hρ : Prime ρ)
    (hdvd : ∀ g ∈ T, g ∣ MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) ρ) :
    G ^ (ringChar 𝔽 ^ l5b2cExp S V G) ∣
      MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) ρ := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let p := ringChar 𝔽
  haveI : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  haveI hCharK : CharP K p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K) p).mp inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K Ω) p).mp hCharK
  haveI : ExpChar Ω p := ExpChar.prime (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let f : MvPolynomial (Fin n) Ω := MvPolynomial.map (algebraMap K Ω) ρ
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap K Ω)) :=
    MvPolynomial.map_injective _ (algebraMap K Ω).injective
  have hf0 : f ≠ 0 := by
    intro h0
    apply hρ.ne_zero
    apply hinj
    rw [map_zero]
    exact h0
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0] at hmonic
    simp at hmonic
  obtain ⟨g0, hg0⟩ := hTne
  have hg0G : g0 ∣ G := hG ▸ Finset.dvd_prod_of_mem _ hg0
  have hGnu : ¬ IsUnit G := fun hu => (hprime g0 hg0).not_unit (isUnit_of_dvd_unit hg0G hu)
  have hGdeg : 1 ≤ G.totalDegree := by
    by_contra hlt
    have h0 : G.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    apply hGnu
    rw [hc]
    refine (isUnit_iff_ne_zero.mpr ?_).map MvPolynomial.C
    intro hc0
    apply hG0
    rw [hc, hc0, map_zero]
  -- `G` is `Aut`-invariant
  have hGaut : ∀ τ : Ω ≃ₐ[K] Ω, MvPolynomial.map (τ : Ω →+* Ω) G = G := by
    intro τ
    ext α
    rw [MvPolynomial.coeff_map]
    exact hfix τ α
  have hmapaut : ∀ (τ : Ω ≃ₐ[K] Ω) (Q : MvPolynomial (Fin n) K),
      MvPolynomial.map (τ : Ω →+* Ω) (MvPolynomial.map (algebraMap K Ω) Q) =
        MvPolynomial.map (algebraMap K Ω) Q := by
    intro τ Q
    rw [MvPolynomial.map_map, show (τ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω from
      RingHom.ext fun a => τ.commutes a]
  -- `G ∣ f`
  have hGf : G ∣ f := hG ▸ l5b2c5_prod_primes_dvd T hprime hnassoc f hdvd
  -- maximal power
  have hdegdvd : ∀ e, G ^ e ∣ f → e ≤ f.totalDegree := by
    rintro e ⟨q, hq⟩
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hf0 hq
    have hpowdeg : ∀ m : ℕ, (G ^ m).totalDegree = m * G.totalDegree := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero m hG0) hG0,
            ih, Nat.succ_mul]
    have h1 : f.totalDegree = e * G.totalDegree + q.totalDegree := by
      rw [hq, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero e hG0) hq0, hpowdeg]
    nlinarith
  have hex : ∃ b : ℕ, ¬ G ^ (b + 1) ∣ f :=
    ⟨f.totalDegree, fun h => by have := hdegdvd _ h; omega⟩
  let b := Nat.find hex
  have hb_not : ¬ G ^ (b + 1) ∣ f := Nat.find_spec hex
  have hb_dvd : G ^ b ∣ f := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd f
    · have := Nat.find_min hex (show b - 1 < b by omega)
      push_neg at this
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨r, hr⟩ := hb_dvd
  have hr_aut : ∀ τ : Ω ≃ₐ[K] Ω, MvPolynomial.map (τ : Ω →+* Ω) r = r := by
    intro τ
    have h1 := hmapaut τ ρ
    change MvPolynomial.map (τ : Ω →+* Ω) f = f at h1
    rw [hr, map_mul, map_pow, hGaut τ] at h1
    exact mul_left_cancel₀ (pow_ne_zero b hG0) h1
  -- no element of `T` divides `r`
  have hr_nodvd : ¬ g0 ∣ r := by
    intro hg0r
    apply hb_not
    have hall : ∀ g ∈ T, g ∣ r := by
      intro g hg
      obtain ⟨τ, hτ⟩ := horbit g0 hg0 g hg
      rw [← hτ, ← hr_aut τ]
      exact map_dvd (MvPolynomial.map (τ : Ω →+* Ω)) hg0r
    have hGr : G ∣ r := hG ▸ l5b2c5_prod_primes_dvd T hprime hnassoc r hall
    rw [hr, pow_succ]
    exact mul_dvd_mul_left _ hGr
  -- `r` is a unit
  have hr_unit : IsUnit r := by
    have hrfix : ∀ (τ : Ω ≃ₐ[K] Ω) (α : Fin n →₀ ℕ), τ (r.coeff α) = r.coeff α := by
      intro τ α
      have h := congrArg (fun q : MvPolynomial (Fin n) Ω => q.coeff α) (hr_aut τ)
      simpa [MvPolynomial.coeff_map] using h
    obtain ⟨R', hR'⟩ := l5b2c5_descend S V r hrfix
    set t := l5b2cExp S V r
    have hdvd' : MvPolynomial.map (algebraMap K Ω) R' ∣
        MvPolynomial.map (algebraMap K Ω) (ρ ^ (p ^ t)) := by
      rw [hR', map_pow]
      change r ^ (p ^ t) ∣ f ^ (p ^ t)
      exact pow_dvd_pow_of_dvd ⟨G ^ b, by rw [hr, mul_comm]⟩ _
    obtain ⟨i, -, hassoc⟩ := (dvd_prime_pow hρ _).mp (l5b2c5_dvd_of_map_dvd hdvd')
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi, pow_zero] at hassoc
      have hu : IsUnit (MvPolynomial.map (algebraMap K Ω) R') :=
        (associated_one_iff_isUnit.mp hassoc).map _
      rw [hR'] at hu
      exact (isUnit_pow_iff (pow_ne_zero t hp0)).mp hu
    · exfalso
      apply hr_nodvd
      have hρR : ρ ∣ R' := (dvd_pow_self ρ hi.ne').trans hassoc.symm.dvd
      have h1 : f ∣ r ^ (p ^ t) := by
        rw [← hR']
        exact map_dvd (MvPolynomial.map (algebraMap K Ω)) hρR
      exact (hprime g0 hg0).dvd_of_dvd_pow ((hdvd g0 hg0).trans h1)
  -- hence `G ^ b` is defined over `F`
  obtain ⟨c, hc_unit, hrc⟩ :=
    (MvPolynomial.isUnit_iff_eq_C_of_isReduced (R := Ω) (σ := Fin n)).mp hr_unit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  have hlcG : MonomialOrder.degLex.leadingCoeff (G ^ b) = 1 := by
    induction b with
    | zero => simp
    | succ e ih => rw [pow_succ, MonomialOrder.leadingCoeff_mul, ih, hmonic, one_mul]
  have hlcf : MonomialOrder.degLex.leadingCoeff f = c := by
    rw [hr, hrc, MonomialOrder.leadingCoeff_mul, hlcG, one_mul]
    simp [MonomialOrder.leadingCoeff]
  have hc_mem : algebraMap K Ω (MonomialOrder.degLex.leadingCoeff ρ) = c := by
    rw [← hlcf]
    exact (l5b2c5_leadingCoeff_map (algebraMap K Ω) (algebraMap K Ω).injective ρ).symm
  have hPb : ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.map (algebraMap K Ω) Q = G ^ b := by
    refine ⟨MvPolynomial.C (MonomialOrder.degLex.leadingCoeff ρ)⁻¹ * ρ, ?_⟩
    rw [map_mul, MvPolynomial.map_C, map_inv₀, hc_mem]
    change MvPolynomial.C c⁻¹ * f = G ^ b
    rw [hr, hrc, mul_comm, mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0,
      MvPolynomial.C_1, mul_one]
  -- the exponent set contains `gcd(b, p^k)`, a power of `p`
  set k := l5b2cExp S V G
  have hPk : ∃ Q : MvPolynomial (Fin n) K, MvPolynomial.map (algebraMap K Ω) Q = G ^ (p ^ k) :=
    l5b2c5_descend S V G hfix
  obtain ⟨Qg, hQg⟩ := l5b2c5_pow_range_gcd G hG0 b (p ^ k) hPb hPk
  obtain ⟨s, hsk, hs⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (Nat.gcd_dvd_right b (p ^ k))
  rw [hs] at hQg
  -- minimality of `k`
  have hks : k ≤ s := by
    have hall : ∀ β ∈ G.support, ∃ k : ℕ, ∃ a : K,
        G.coeff β ^ (ringChar 𝔽 ^ k) = algebraMap K Ω a :=
      fun β _ => l5b2c_perfect_closure_pow S V _ (fun τ => hfix τ β)
    have hcoef : ∀ β ∈ G.support, ∃ a : K, G.coeff β ^ (ringChar 𝔽 ^ s) = algebraMap K Ω a := by
      intro β hβ
      refine ⟨Qg.coeff (p ^ s • β), ?_⟩
      have h1 := congrArg (fun q : MvPolynomial (Fin n) Ω => q.coeff (p ^ s • β)) hQg
      simp only [MvPolynomial.coeff_map] at h1
      rw [h1, l5b2c5_pow_eq_sum_monomial p s G, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hγ
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hγβ
        apply hγ
        have hps : p ^ s ≠ 0 := pow_ne_zero s hp0
        ext i
        have := congrArg (fun x => x i) hγβ
        simp only [Finsupp.smul_apply, smul_eq_mul] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hps) this
      · intro hβ'
        exact absurd hβ hβ'
    change l5b2cExp S V G ≤ s
    unfold l5b2cExp
    rw [dif_pos hall]
    refine Finset.sup_le fun β hβ => ?_
    simp only [dif_pos hβ]
    exact Nat.find_min' _ (hcoef β hβ)
  have hsk' : s = k := le_antisymm hsk hks
  have hpk_dvd : p ^ k ∣ b := by
    rw [← hsk', ← hs]
    exact Nat.gcd_dvd_left b (p ^ k)
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · exfalso
      apply hb_not
      rw [h0, zero_add, pow_one]
      exact hGf
    · exact h0
  calc G ^ (p ^ k) ∣ G ^ b := pow_dvd_pow G (Nat.le_of_dvd hbpos hpk_dvd)
    _ ∣ f := ⟨r, hr⟩

/-- L5-b2c helper (multiplicity of `G` in an `F`-polynomial). If
`Aut(Ω/F)` is transitive on the components of `R`, every `F`-polynomial `h` vanishing on the
image `l5bVec L j '' R` is divisible over `Ω` by `G ^ (p ^ k)`, `k = l5b2cExp G`.
Proof: some `F`-prime factor `ρ` of `h` is divisible by a component equation, hence by all of
them (transitivity), and `l5b2c5_Gpow_dvd_prime` applies to `ρ`.
Without transitivity the statement fails (`G = G₁G₂` from two orbits with different minimal
exponents). -/
theorem l5b2c5_Gpow_dvd (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) (hRne : (l5bGen S V E).Nonempty)
    (htrans : ∀ C ∈ Var.components (l5bGen S V E), ∀ C' ∈ Var.components (l5bGen S V E),
      ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
        (fun y : Fin S.D → l5bOmega S V => fun i => τ (y i)) '' C = C')
    (h : MvPolynomial (Fin (μ + 1)) (l5bField S V))
    (hh : ∀ y ∈ l5bGen S V E, MvPolynomial.eval (l5bVec hμ L j y)
      (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) h) = 0) :
    (l5b2cG S V E μ hμ L hsep j) ^
        (ringChar 𝔽 ^ l5b2cExp S V (l5b2cG S V E μ hμ L hsep j)) ∣
      MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) h := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  obtain ⟨-, -, hfix, -, T, hGT, hTne, hprime, hnassoc, hmonic, hdivT, horbitT⟩ :=
    l5b2c5_G_props S V E μ hμ L hsep j hRne
  have horbit := horbitT htrans
  by_cases h0 : h = 0
  · rw [h0, map_zero]; exact dvd_zero _
  obtain ⟨g0, hg0⟩ := hTne
  have hg0h : g0 ∣ MvPolynomial.map (algebraMap K Ω) h := hdivT g0 hg0 _ hh
  have hfac := UniqueFactorizationMonoid.factors_prod h0
  have hmapfac : MvPolynomial.map (algebraMap K Ω) h ∣
      ((UniqueFactorizationMonoid.factors h).map (MvPolynomial.map (algebraMap K Ω))).prod := by
    rw [← map_multiset_prod]
    exact map_dvd _ hfac.symm.dvd
  obtain ⟨a, ha, hga⟩ := (hprime g0 hg0).exists_mem_multiset_dvd (hg0h.trans hmapfac)
  obtain ⟨ρ, hρmem, rfl⟩ := Multiset.mem_map.mp ha
  have hρ : Prime ρ := UniqueFactorizationMonoid.prime_of_factor ρ hρmem
  have hρh : ρ ∣ h := UniqueFactorizationMonoid.dvd_of_mem_factors hρmem
  have hmapaut : ∀ τ : Ω ≃ₐ[K] Ω,
      MvPolynomial.map (τ : Ω →+* Ω) (MvPolynomial.map (algebraMap K Ω) ρ) =
        MvPolynomial.map (algebraMap K Ω) ρ := by
    intro τ
    rw [MvPolynomial.map_map, show (τ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω from
      RingHom.ext fun a => τ.commutes a]
  have hdvdT : ∀ g ∈ T, g ∣ MvPolynomial.map (algebraMap K Ω) ρ := by
    intro g hg
    obtain ⟨τ, hτ⟩ := horbit g0 hg0 g hg
    rw [← hτ, ← hmapaut τ]
    exact map_dvd (MvPolynomial.map (τ : Ω →+* Ω)) hga
  exact (l5b2c5_Gpow_dvd_prime S V _ T hGT ⟨g0, hg0⟩ hprime hnassoc hmonic hfix
    horbit ρ hρ hdvdT).trans (map_dvd _ hρh)

/-- L5-b2c helper (kernel of the image equation). If `Aut(Ω/F)` is transitive on the
components of `R`, the `F`-polynomial `Hj` with `Hj = G ^ (p ^ k)` over `Ω`, `k = l5b2cExp G`,
divides every `F`-polynomial vanishing on the image `l5bVec L j '' R` of the generic fibre. -/
theorem l5b2c5_kernel_dvd (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) (μ : ℕ) (hμ : μ ≤ S.D)
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) (hRne : (l5bGen S V E).Nonempty)
    (htrans : ∀ C ∈ Var.components (l5bGen S V E), ∀ C' ∈ Var.components (l5bGen S V E),
      ∃ τ : l5bOmega S V ≃ₐ[l5bField S V] l5bOmega S V,
        (fun y : Fin S.D → l5bOmega S V => fun i => τ (y i)) '' C = C')
    (Hj : MvPolynomial (Fin (μ + 1)) (l5bField S V))
    (hHj : MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) Hj =
        (l5b2cG S V E μ hμ L hsep j) ^
          (ringChar 𝔽 ^ l5b2cExp S V (l5b2cG S V E μ hμ L hsep j)))
    (h : MvPolynomial (Fin (μ + 1)) (l5bField S V))
    (hh : ∀ y ∈ l5bGen S V E, MvPolynomial.eval (l5bVec hμ L j y)
      (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) h) = 0) :
    Hj ∣ h := by
  apply l5b2c5_dvd_of_map_dvd (Ω := l5bOmega S V)
  rw [hHj]
  exact l5b2c5_Gpow_dvd S V E μ hμ L hsep j hRne htrans h hh

section L5dGeneric

/-- Rank-nullity for the image of a finite-dimensional submodule. -/
private lemma l5d_finrank_map_add {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (R : Submodule K V) [FiniteDimensional K R] (f : V →ₗ[K] W) :
    Module.finrank K (R.map f) + Module.finrank K (LinearMap.ker (f.comp R.subtype)) =
      Module.finrank K R := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp R.subtype)
  rwa [LinearMap.range_comp, Submodule.range_subtype] at h

/-- Kernel of the restricted quotient map, pushed into the ambient space. -/
private lemma l5d_ker_map_subtype {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (R : Submodule K V) (f : V →ₗ[K] W) :
    (LinearMap.ker (f.comp R.subtype)).map R.subtype = LinearMap.ker f ⊓ R := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.mem_inf]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, r.2⟩
  · rintro ⟨hv, hvR⟩
    exact ⟨⟨v, hvR⟩, hv, rfl⟩

private lemma l5d_finrank_ker_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (R : Submodule K V) (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.ker (f.comp R.subtype)) =
      Module.finrank K ↥(LinearMap.ker f ⊓ R) := by
  rw [← l5d_ker_map_subtype R f]
  exact (Submodule.equivMapOfInjective R.subtype R.injective_subtype _).finrank_eq

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {m : ℕ}

/-- `HF_F(Z) ≤ HF_Ω(Z)` for perfect `F` and `F`-closed `Z`. -/
lemma l5d_HF_le_HF [PerfectField F] [IsAlgClosed Ω] {Z : Set (Fin m → Ω)}
    (hZ : Var.IsClosedOver F Ω Z) (n : ℕ) : Var.HF F Z n ≤ Var.HF Ω Z n := by
  classical
  let RF := restrictTotalDegree (Fin m) F n
  let RΩ := restrictTotalDegree (Fin m) Ω n
  let fF := (Ideal.Quotient.mkₐ F (vanishingIdeal F Z)).toLinearMap
  let fΩ := (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap
  have h1 := l5d_finrank_map_add RF fF
  have h2 := l5d_finrank_map_add RΩ fΩ
  rw [l5d_finrank_ker_eq] at h1 h2
  have hRF : Module.finrank F RF = (n + m).choose m := Var.finrank_restrictTotalDegree m n
  have hRΩ : Module.finrank Ω RΩ = (n + m).choose m := Var.finrank_restrictTotalDegree m n
  -- kernel comparison
  have hkerF : LinearMap.ker fF = (vanishingIdeal F Z).restrictScalars F := by
    ext p; simp [fF, Ideal.Quotient.eq_zero_iff_mem]
  have hkerΩ : LinearMap.ker fΩ = (vanishingIdeal Ω Z).restrictScalars Ω := by
    ext p; simp [fΩ, Ideal.Quotient.eq_zero_iff_mem]
  have hspan := Var.span_vanishing_le_of_perfect hZ n
  let U : Submodule F (MvPolynomial (Fin m) F) := LinearMap.ker fF ⊓ RF
  have hUset : ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩
      restrictTotalDegree (Fin m) F n) = (U : Set _) := by
    ext p; simp [U, hkerF, RF]
  let bU := Module.finBasis F U
  let φ := MvPolynomial.map (σ := Fin m) (algebraMap F Ω)
  have hle : (LinearMap.ker fΩ ⊓ RΩ) ≤
      Submodule.span Ω (Set.range fun i => φ (bU i : MvPolynomial (Fin m) F)) := by
    rw [hkerΩ]
    change (vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω n ≤ _
    rw [← hspan, hUset]
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : (⟨p, hp⟩ : U) ∈ Submodule.span F (Set.range bU) := by
      rw [bU.span_eq]; trivial
    have key : ∀ q : U, q ∈ Submodule.span F (Set.range bU) →
        φ (q : MvPolynomial (Fin m) F) ∈
          Submodule.span Ω (Set.range fun i => φ (bU i : MvPolynomial (Fin m) F)) := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have : φ ((a • x : U) : MvPolynomial (Fin m) F) =
            (algebraMap F Ω a) • φ (x : MvPolynomial (Fin m) F) := by
          change φ (a • (x : MvPolynomial (Fin m) F)) = _
          rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul]
          simp [φ]
        rw [this]
        exact Submodule.smul_mem _ _ hx
    exact key _ hp'
  have : FiniteDimensional Ω (Submodule.span Ω
      (Set.range fun i => φ (bU i : MvPolynomial (Fin m) F))) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range _)
  have hfr : Module.finrank Ω ↥(LinearMap.ker fΩ ⊓ RΩ) ≤ Module.finrank F U := by
    calc Module.finrank Ω ↥(LinearMap.ker fΩ ⊓ RΩ)
        ≤ Module.finrank Ω (Submodule.span Ω
            (Set.range fun i => φ (bU i : MvPolynomial (Fin m) F))) :=
          Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin (Module.finrank F U)) := finrank_range_le_card _
      _ = Module.finrank F U := Fintype.card_fin _
  have hU : Module.finrank F U = Module.finrank F ↥(LinearMap.ker fF ⊓ RF) := rfl
  change Module.finrank F (RF.map fF) ≤ Module.finrank Ω (RΩ.map fΩ)
  omega


/-- `HF_Z(n) + dim (I(Z) ∩ Ω[x]_{≤n}) = dim Ω[x]_{≤n}`. -/
private lemma l5d_HF_add_ker (Z : Set (Fin m → Ω)) (n : ℕ) :
    Var.HF Ω Z n + Module.finrank Ω
      ↥((vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω n) =
      (n + m).choose m := by
  have h := l5d_finrank_map_add (restrictTotalDegree (Fin m) Ω n)
    (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap
  rw [l5d_finrank_ker_eq, Var.finrank_restrictTotalDegree] at h
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω Z)).toLinearMap =
      (vanishingIdeal Ω Z).restrictScalars Ω := by
    ext p; simp [Ideal.Quotient.eq_zero_iff_mem]
  rw [hker] at h
  exact h

/-- Subadditivity of the Hilbert function under unions. -/
private lemma l5d_HF_union_le (A B : Set (Fin m → Ω)) (n : ℕ) :
    Var.HF Ω (A ∪ B) n ≤ Var.HF Ω A n + Var.HF Ω B n := by
  classical
  let R := restrictTotalDegree (Fin m) Ω n
  let UA := (vanishingIdeal Ω A).restrictScalars Ω ⊓ R
  let UB := (vanishingIdeal Ω B).restrictScalars Ω ⊓ R
  have hAB : (vanishingIdeal Ω (A ∪ B)).restrictScalars Ω ⊓ R = UA ⊓ UB := by
    ext p
    simp only [UA, UB, Submodule.mem_inf, Submodule.restrictScalars_mem,
      MvPolynomial.mem_vanishingIdeal_iff, Set.mem_union]
    constructor
    · rintro ⟨h, hR⟩
      exact ⟨⟨fun x hx => h x (Or.inl hx), hR⟩, ⟨fun x hx => h x (Or.inr hx), hR⟩⟩
    · rintro ⟨⟨hA, hR⟩, ⟨hB, -⟩⟩
      exact ⟨fun x hx => hx.elim (hA x) (hB x), hR⟩
  have h1 := l5d_HF_add_ker A n
  have h2 := l5d_HF_add_ker B n
  have h3 := l5d_HF_add_ker (A ∪ B) n
  rw [hAB] at h3
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq UA UB
  have h5 : Module.finrank Ω ↥(UA ⊔ UB) ≤ Module.finrank Ω R :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  rw [Var.finrank_restrictTotalDegree] at h5
  change Var.HF Ω A n + Module.finrank Ω UA = _ at h1
  change Var.HF Ω B n + Module.finrank Ω UB = _ at h2
  omega

private lemma l5d_HF_empty (n : ℕ) : Var.HF Ω (∅ : Set (Fin m → Ω)) n = 0 := by
  have h := l5d_HF_add_ker (∅ : Set (Fin m → Ω)) n
  have htop : (vanishingIdeal Ω (∅ : Set (Fin m → Ω))).restrictScalars Ω ⊓
      restrictTotalDegree (Fin m) Ω n = restrictTotalDegree (Fin m) Ω n := by
    rw [inf_eq_right]
    intro p _
    simp [MvPolynomial.mem_vanishingIdeal_iff]
  rw [htop, Var.finrank_restrictTotalDegree] at h
  omega

private lemma l5d_HF_biUnion_le {ι : Type*} (T : Finset ι) (A : ι → Set (Fin m → Ω)) (n : ℕ) :
    Var.HF Ω (⋃ i ∈ T, A i) n ≤ ∑ i ∈ T, Var.HF Ω (A i) n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [l5d_HF_empty]
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (l5d_HF_union_le _ _ n).trans (Nat.add_le_add_left ih _)

private lemma l5d_dim_eq_nat [IsAlgClosed Ω] {V : Set (Fin m → Ω)} (hV : Var.IsIrredOver Ω Ω V) :
    ∃ e : ℕ, Var.dim V = e := by
  have : (vanishingIdeal Ω V).IsPrime := hV.2.2
  let A := MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω V
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  let e : ℕ := (Algebra.trdeg Ω A).toNat
  have hcard : Algebra.trdeg Ω A = (e : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 e hfin).mp rfl
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [Var.ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e]
  exact hcard

/-- One component's contribution to the normalised Hilbert function. -/
private lemma l5d_tendsto_comp [IsAlgClosed Ω] {C : Set (Fin m → Ω)} (hC : Var.IsIrredOver Ω Ω C)
    {e : ℕ} (hdim : Var.dim C ≤ e) : ∃ L : ℝ, L ≤ ((Var.degIrr C).toNat : ℝ) ∧
      Tendsto (fun n : ℕ => (Var.HF Ω C n : ℝ) * e.factorial / (n : ℝ) ^ e) atTop (nhds L) := by
  obtain ⟨eC, heC⟩ := l5d_dim_eq_nat hC
  have hle : eC ≤ e := by
    rw [heC] at hdim
    exact_mod_cast hdim
  obtain ⟨-, hlim⟩ := Var.tendsto_HF_degIrr hC heC
  rcases Nat.eq_or_lt_of_le hle with h | h
  · subst h
    exact ⟨_, le_rfl, hlim⟩
  · refine ⟨0, Nat.cast_nonneg _, ?_⟩
    have hk : 0 < e - eC := by omega
    have h0 : Tendsto (fun n : ℕ => ((e.factorial : ℝ) / eC.factorial) / (n : ℝ) ^ (e - eC))
        atTop (nhds 0) := by
      apply Tendsto.const_div_atTop
      exact (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
    have hprod := hlim.mul h0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hf0 : (eC.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have hpow : (n : ℝ) ^ e = (n : ℝ) ^ eC * (n : ℝ) ^ (e - eC) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp

/-- Sharp asymptotic upper bound for the Hilbert function of an `Ω`-closed set whose
components have dimension at most `e`. -/
lemma l5d_HF_upper [IsAlgClosed Ω] {Z : Set (Fin m → Ω)} (hZ : Var.IsClosedOver Ω Ω Z)
    {e H : ℕ} (hdim : ∀ C ∈ Var.components Z, Var.dim C ≤ e) (hdeg : Var.deg Z ≤ H)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Var.HF Ω Z n : ℝ) * e.factorial ≤ (H + ε) * (n : ℝ) ^ e := by
  classical
  obtain ⟨hfin, hcover⟩ := Var.components_finite hZ
  let T := hfin.toFinset
  have hmemT : ∀ C, C ∈ T ↔ C ∈ Var.components Z := fun C => Set.Finite.mem_toFinset hfin
  have hlimC : ∀ C ∈ T, ∃ L : ℝ, L ≤ ((Var.degIrr C).toNat : ℝ) ∧
      Tendsto (fun n : ℕ => (Var.HF Ω C n : ℝ) * e.factorial / (n : ℝ) ^ e) atTop (nhds L) :=
    fun C hC => l5d_tendsto_comp ((hmemT C).1 hC).2.1 (hdim C ((hmemT C).1 hC))
  choose! Lf hLf hLim using hlimC
  have hsumlim := tendsto_finsetSum T hLim
  have hneC : ∀ C ∈ T, Var.degIrr C ≠ ⊤ := fun C hC =>
    (Var.tendsto_HF_degIrr ((hmemT C).1 hC).2.1 (l5d_dim_eq_nat ((hmemT C).1 hC).2.1).choose_spec).1
  have hdegsum : (∑ C ∈ T, (Var.degIrr C).toNat : ℕ) ≤ H := by
    have h1 : ((∑ C ∈ T, (Var.degIrr C).toNat : ℕ) : ℕ∞) = Var.deg Z := by
      unfold Var.deg
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
      refine Finset.sum_congr rfl fun C hC => ENat.natCast_toNat (hneC C hC)
    exact_mod_cast h1.trans_le hdeg
  have hLsum : ∑ C ∈ T, Lf C ≤ H := by
    calc ∑ C ∈ T, Lf C ≤ ∑ C ∈ T, ((Var.degIrr C).toNat : ℝ) := Finset.sum_le_sum hLf
      _ = ((∑ C ∈ T, (Var.degIrr C).toNat : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ H := by exact_mod_cast hdegsum
  have hev := (tendsto_order.1 hsumlim).2 (H + ε) (by linarith)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) ^ e := by positivity
  have hHF : Var.HF Ω Z n ≤ ∑ C ∈ T, Var.HF Ω C n := by
    have hZeq : Z = ⋃ C ∈ T, C := by
      conv_lhs => rw [hcover]
      ext x; simp [hmemT]
    rw [hZeq]
    exact l5d_HF_biUnion_le T id n
  have hsum_eq : ∑ C ∈ T, (Var.HF Ω C n : ℝ) * e.factorial / (n : ℝ) ^ e =
      ((∑ C ∈ T, Var.HF Ω C n : ℕ) : ℝ) * e.factorial / (n : ℝ) ^ e := by
    rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  rw [hsum_eq, div_lt_iff₀ hnpos] at hn
  have hcast : (Var.HF Ω Z n : ℝ) ≤ ((∑ C ∈ T, Var.HF Ω C n : ℕ) : ℝ) := by exact_mod_cast hHF
  have hfac : (0 : ℝ) ≤ e.factorial := Nat.cast_nonneg _
  nlinarith

/-- Comparing the lower bound `d · binom(n-d+e, e) ≤ f n` with the sharp upper bound
`f n · e! ≤ (H + ε) n^e` gives `d ≤ H`. -/
lemma l5d_le_of_HF_bounds {d e H : ℕ} (f : ℕ → ℕ)
    (hlow : ∀ n, d ≤ n → d * (n - d + e).choose e ≤ f n)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (f n : ℝ) * e.factorial ≤ (H + ε) * (n : ℝ) ^ e) :
    d ≤ H := by
  by_contra hlt
  rw [not_le] at hlt
  have hdH : (H : ℝ) + 1 ≤ d := by exact_mod_cast hlt
  -- `d · ((n - d) / n)^e → d`
  have hratio : Tendsto (fun n : ℕ => (1 - (d : ℝ) / n)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (nhds 0) :=
      Tendsto.const_div_atTop tendsto_natCast_atTop_atTop _
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) * (1 - (d : ℝ) / n) ^ e) atTop (nhds d) := by
    simpa using (tendsto_const_nhds (x := (d : ℝ))).mul (hratio.pow e)
  have hev1 := (tendsto_order.1 hlim).1 ((H : ℝ) + 1 / 2) (by linarith)
  have hev2 := hup (1 / 2) (by norm_num)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (hev1.and hev2).and (eventually_ge_atTop (d + 1)) |>.exists
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdn : d ≤ n := by omega
  -- `(n - d)^e ≤ e! · binom(n-d+e, e)`
  have hnat : (n - d) ^ e ≤ e.factorial * (n - d + e).choose e := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) e).trans (Nat.pow_succ_le_ascFactorial _ e)
  have hlow' := hlow n hdn
  have hreal : (d : ℝ) * ((n : ℝ) - d) ^ e ≤ (f n : ℝ) * e.factorial := by
    have hc : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := by push_cast [Nat.cast_sub hdn]; ring
    have h1 : (d : ℝ) * ((n - d : ℕ) : ℝ) ^ e ≤ (d : ℝ) * (e.factorial * (n - d + e).choose e) := by
      have := Nat.mul_le_mul_left d hnat
      exact_mod_cast this
    have h2 : (d : ℝ) * (e.factorial * (n - d + e).choose e) ≤ (f n : ℝ) * e.factorial := by
      have := Nat.mul_le_mul_right e.factorial hlow'
      have h' : ((d * (n - d + e).choose e * e.factorial : ℕ) : ℝ) ≤ (f n * e.factorial : ℕ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    rw [hc] at h1
    linarith
  have hpow : (d : ℝ) * (1 - (d : ℝ) / n) ^ e * (n : ℝ) ^ e = (d : ℝ) * ((n : ℝ) - d) ^ e := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hnepos : (0 : ℝ) < (n : ℝ) ^ e := by positivity
  have : ((H : ℝ) + 1 / 2) * (n : ℝ) ^ e < (d : ℝ) * ((n : ℝ) - d) ^ e := by
    rw [← hpow]
    exact mul_lt_mul_of_pos_right hn1 hnepos
  linarith

/-- A nested family of linearly independent sets spanning an increasing family of sets. -/
private lemma l5d_nested_indep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : ℕ → Set V) (hG : Monotone G) :
    ∃ s : ℕ → Set V, (∀ i, s i ⊆ G i) ∧ (∀ i, LinearIndepOn K id (s i)) ∧
      (∀ i, G i ⊆ Submodule.span K (s i)) ∧ Monotone s := by
  have step : ∀ (i : ℕ) (t : {t : Set V // LinearIndepOn K id t}),
      ∃ t' : {t : Set V // LinearIndepOn K id t},
        t.1 ⊆ t'.1 ∧ t'.1 ⊆ t.1 ∪ G i ∧ G i ⊆ Submodule.span K t'.1 := by
    intro i t
    obtain ⟨b, hb, htb, hspan, hli⟩ :=
      exists_linearIndepOn_id_extension t.2 (Set.subset_union_left (t := G i))
    exact ⟨⟨b, hli⟩, htb, hb, fun x hx => hspan (Or.inr hx)⟩
  choose nxt hnxt using step
  let seq : ℕ → {t : Set V // LinearIndepOn K id t} := fun i =>
    Nat.rec (nxt 0 ⟨∅, linearIndepOn_empty K id⟩) (fun i t => nxt (i + 1) t) i
  have hseq0 : seq 0 = nxt 0 ⟨∅, linearIndepOn_empty K id⟩ := rfl
  have hseqS : ∀ i, seq (i + 1) = nxt (i + 1) (seq i) := fun i => rfl
  refine ⟨fun i => (seq i).1, ?_, fun i => (seq i).2, ?_, ?_⟩
  · intro i
    induction i with
    | zero =>
      show (seq 0).1 ⊆ G 0
      rw [hseq0]
      intro x hx
      rcases (hnxt 0 _).2.1 hx with h | h
      · exact absurd h (Set.notMem_empty x)
      · exact h
    | succ i ih =>
      show (seq (i + 1)).1 ⊆ G (i + 1)
      rw [hseqS]
      intro x hx
      rcases (hnxt (i + 1) _).2.1 hx with h | h
      · exact hG (Nat.le_succ i) (ih (by exact h))
      · exact h
  · intro i
    cases i with
    | zero => show G 0 ⊆ Submodule.span K (seq 0).1; rw [hseq0]; exact (hnxt 0 _).2.2
    | succ i =>
      show G (i + 1) ⊆ Submodule.span K (seq (i + 1)).1
      rw [hseqS]; exact (hnxt (i + 1) _).2.2
  · refine monotone_nat_of_le_succ fun i => ?_
    change (seq i).1 ⊆ (seq (i + 1)).1
    rw [hseqS]
    exact (hnxt (i + 1) _).1

private lemma l5d_choose_diff (j μ : ℕ) : ∀ d : ℕ,
    (j + μ + 1).choose (μ + 1) + d * (j + μ).choose μ ≤ (j + d + μ + 1).choose (μ + 1)
  | 0 => by simp
  | d + 1 => by
    have ih := l5d_choose_diff j μ d
    have hpas : (j + (d + 1) + μ + 1).choose (μ + 1) =
        (j + d + μ + 1).choose μ + (j + d + μ + 1).choose (μ + 1) := by
      rw [show j + (d + 1) + μ + 1 = (j + d + μ + 1) + 1 by ring, Nat.choose_succ_succ]
    have hmono : (j + μ).choose μ ≤ (j + d + μ + 1).choose μ :=
      Nat.choose_le_choose μ (by omega)
    rw [hpas, Nat.succ_mul]
    omega

/-- `F`-side Hilbert function lower bound: if every `h` whose pull-back lies in `P` is divisible
by `Q`, then `dim (K[Y]_{≤ i} mod P) ≥ deg Q · binom(i - deg Q + μ, μ)`. -/
lemma l5d_K_lower {K : Type*} [Field K] {D μ : ℕ} (P : Ideal (MvPolynomial (Fin D) K))
    (comp : MvPolynomial (Fin (μ + 1)) K →ₐ[K] MvPolynomial (Fin D) K)
    (hcomp : ∀ h, (comp h).totalDegree ≤ h.totalDegree)
    (Q : MvPolynomial (Fin (μ + 1)) K) (hQ0 : Q ≠ 0) (hQ : ∀ h, comp h ∈ P → Q ∣ h)
    (i : ℕ) (hi : Q.totalDegree ≤ i) :
    Q.totalDegree * (i - Q.totalDegree + μ).choose μ ≤
      Module.finrank K ((restrictTotalDegree (Fin D) K i).map (Ideal.Quotient.mkₐ K P).toLinearMap) := by
  classical
  set d := Q.totalDegree with hd
  let A := restrictTotalDegree (Fin (μ + 1)) K i
  let B := (restrictTotalDegree (Fin D) K i).map (Ideal.Quotient.mkₐ K P).toLinearMap
  let g := (Ideal.Quotient.mkₐ K P).toLinearMap ∘ₗ comp.toLinearMap
  have hAB : A.map g ≤ B := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨comp h, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hh ⊢
    exact (hcomp h).trans hh
  have h1 : Module.finrank K (A.map g) ≤ Module.finrank K B := Submodule.finrank_mono hAB
  have h2 := l5d_finrank_map_add A g
  rw [l5d_finrank_ker_eq, Var.finrank_restrictTotalDegree] at h2
  have hker : LinearMap.ker g ⊓ A ≤
      (restrictTotalDegree (Fin (μ + 1)) K (i - d)).map (LinearMap.mulLeft K Q) := by
    rintro h ⟨hh, hA⟩
    have hmem : comp h ∈ P := by
      have hh' : g h = 0 := hh
      exact Ideal.Quotient.eq_zero_iff_mem.mp hh'
    obtain ⟨q, rfl⟩ := hQ h hmem
    refine ⟨q, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hA ⊢
    by_cases hq : q = 0
    · simp [hq]
    · rw [MvPolynomial.totalDegree_mul_of_isDomain hQ0 hq] at hA
      omega
  have h3 : Module.finrank K ↥(LinearMap.ker g ⊓ A) ≤ (i - d + (μ + 1)).choose (μ + 1) := by
    calc Module.finrank K ↥(LinearMap.ker g ⊓ A)
        ≤ Module.finrank K ((restrictTotalDegree (Fin (μ + 1)) K (i - d)).map
            (LinearMap.mulLeft K Q)) := Submodule.finrank_mono hker
      _ ≤ Module.finrank K (restrictTotalDegree (Fin (μ + 1)) K (i - d)) :=
          Submodule.finrank_map_le _ _
      _ = _ := Var.finrank_restrictTotalDegree _ _
  have h4 := l5d_choose_diff (i - d) μ d
  rw [show i - d + d + μ + 1 = i + (μ + 1) by omega,
    show i - d + μ + 1 = i - d + (μ + 1) by omega] at h4
  change Module.finrank K B ≥ _
  omega

/-- Finset of exponent vectors `α : Fin b → ℕ` with `∑ α ≤ m`. -/
private noncomputable def l5dSimplex (b m : ℕ) : Finset (Fin b → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (m + 1)).filter fun α => ∑ i, α i ≤ m

private lemma l5d_mem_simplex {b m : ℕ} {α : Fin b → ℕ} :
    α ∈ l5dSimplex b m ↔ ∑ i, α i ≤ m := by
  classical
  unfold l5dSimplex
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
    omega

private lemma l5d_card_simplex (b m : ℕ) : (l5dSimplex b m).card = (m + b).choose b := by
  classical
  rw [← Var.card_simplex b m, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun α => l5d_mem_simplex)

/-- `∑_{α ∈ Δ_b(m)} #Δ_μ(m - |α|) = #Δ_{b+μ}(m)`. -/
private lemma l5d_sum_simplex (b μ m : ℕ) :
    ∑ α ∈ l5dSimplex b m, (l5dSimplex μ (m - ∑ i, α i)).card = (l5dSimplex (b + μ) m).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_nbij' (fun p => Fin.append p.1 p.2)
    (fun γ => ⟨fun i => γ (Fin.castAdd μ i), fun j => γ (Fin.natAdd b j)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨α, β⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, l5d_mem_simplex] at h ⊢
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    omega
  · intro γ h
    simp only [Finset.mem_coe, Finset.mem_sigma, l5d_mem_simplex] at h ⊢
    rw [Fin.sum_univ_add] at h
    omega
  · rintro ⟨α, β⟩ _
    simp
  · intro γ _
    exact Fin.append_castAdd_natAdd

private lemma l5d_totalDegree_prod_le {ι R σ : Type*} [CommSemiring R] (t : Finset ι)
    (f : ι → MvPolynomial σ R) : (∏ i ∈ t, f i).totalDegree ≤ ∑ i ∈ t, (f i).totalDegree := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- `𝔽`-side Hilbert function lower bound (Vandermonde count). -/
lemma l5d_F_lower {k K : Type*} [Field k] [Field K] [Algebra k K] {N D b μ d : ℕ}
    (φ : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin D) K)
    (I : Ideal (MvPolynomial (Fin N) k)) (P : Ideal (MvPolynomial (Fin D) K))
    (hIP : ∀ f ∈ I, φ f ∈ P)
    (c : Fin b → Fin N) (u : Fin b → K) (hc : ∀ i, φ (X (c i)) = C (u i))
    (hu : AlgebraicIndependent k u)
    (iY : Fin D → Fin N) (hY : ∀ j, φ (X (iY j)) = X j)
    (hK : ∀ i, d ≤ i → d * (i - d + μ).choose μ ≤
      Module.finrank K ((restrictTotalDegree (Fin D) K i).map (Ideal.Quotient.mkₐ K P).toLinearMap))
    (n : ℕ) (hn : d ≤ n) :
    d * (n - d + (b + μ)).choose (b + μ) ≤
      Module.finrank k ((restrictTotalDegree (Fin N) k n).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  classical
  let Bk := MvPolynomial (Fin D) K ⧸ P
  let mkP := Ideal.Quotient.mkₐ K P
  let Tm : ℕ → Set (Fin D →₀ ℕ) := fun i => {γ | (γ.sum fun _ e => e) ≤ i}
  let Gs : ℕ → Set Bk := fun i => (fun γ => mkP (monomial γ 1)) '' Tm i
  have hGmono : Monotone Gs := by
    intro i j hij
    exact Set.image_mono fun γ (hγ : _ ≤ i) => (show _ ≤ j from hγ.trans hij)
  have hTfin : ∀ i, (Tm i).Finite := fun i =>
    (Finsupp.finite_of_degree_le (σ := Fin D) i).subset fun γ (hγ : _ ≤ i) => by
      simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hγ
  obtain ⟨s, hsG, hsli, hspan, hsmono⟩ := l5d_nested_indep (K := K) Gs hGmono
  -- `dim B_i = #s_i`
  have hBspan : ∀ i, (restrictTotalDegree (Fin D) K i).map mkP.toLinearMap =
      Submodule.span K (Gs i) := by
    intro i
    rw [restrictTotalDegree, MvPolynomial.restrictSupport_eq_span, Submodule.map_span]
    congr 1
    ext z
    simp [Gs, Tm]
  have hcard : ∀ i, (s i).ncard =
      Module.finrank K ((restrictTotalDegree (Fin D) K i).map mkP.toLinearMap) := by
    intro i
    have heq : Submodule.span K (s i) = Submodule.span K (Gs i) :=
      le_antisymm (Submodule.span_mono (hsG i)) (Submodule.span_le.mpr (hspan i))
    rw [hBspan, ← heq, finrank_span_set_eq_ncard (hsli i)]
  have hsfin : ∀ i, (s i).Finite := fun i => ((hTfin i).image _).subset (hsG i)
  -- levels
  let lev : Bk → ℕ := fun v => if h : ∃ i, v ∈ s i then Nat.find h else 0
  have hlev_mem : ∀ v, (∃ i, v ∈ s i) → v ∈ s (lev v) := by
    intro v h
    simp only [lev, dite_eq_left h]
    exact Nat.find_spec h
  have hlev_iff : ∀ v ∈ s n, ∀ i, v ∈ s i ↔ lev v ≤ i := by
    intro v hv i
    constructor
    · intro hi
      simp only [lev, dite_eq_left (⟨n, hv⟩ : ∃ i, v ∈ s i)]
      exact Nat.find_min' _ hi
    · intro hi
      exact hsmono hi (hlev_mem v ⟨n, hv⟩)
  -- monomial representatives
  have hrep : ∀ v ∈ s n, ∃ γ : Fin D →₀ ℕ, (∑ j, γ j) ≤ lev v ∧ mkP (monomial γ 1) = v := by
    intro v hv
    obtain ⟨γ, hγ, hγv⟩ := hsG _ (hlev_mem v ⟨n, hv⟩)
    refine ⟨γ, ?_, hγv⟩
    have : (γ.sum fun _ e => e) ≤ lev v := hγ
    simpa [Finsupp.sum_fintype] using this
  choose! γf hγdeg hγv using hrep
  let S : Finset Bk := (hsfin n).toFinset
  have hmemS : ∀ v, v ∈ S ↔ v ∈ s n := fun v => (hsfin n).mem_toFinset
  let J : Finset ((Fin b → ℕ) × Bk) :=
    (l5dSimplex b n ×ˢ S).filter (fun p => ∑ i, p.1 i + lev p.2 ≤ n)
  have hmemJ : ∀ p, p ∈ J ↔ p.2 ∈ s n ∧ ∑ i, p.1 i + lev p.2 ≤ n := by
    intro p
    simp only [J, Finset.mem_filter, Finset.mem_product, l5d_mem_simplex, hmemS]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  let w : (Fin b → ℕ) → K := fun α => ∏ i, u i ^ α i
  let fam : (Fin b → ℕ) × Bk → MvPolynomial (Fin N) k :=
    fun p => (∏ i, X (c i) ^ p.1 i) * ∏ j, X (iY j) ^ (γf p.2 j)
  have hfam_deg : ∀ p ∈ J, (fam p).totalDegree ≤ n := by
    intro p hp
    obtain ⟨hp2, hp3⟩ := (hmemJ p).1 hp
    have h1 : (∏ i, (X (c i) : MvPolynomial (Fin N) k) ^ p.1 i).totalDegree ≤ ∑ i, p.1 i := by
      refine (l5d_totalDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, mul_one]
    have h2 : (∏ j, (X (iY j) : MvPolynomial (Fin N) k) ^ (γf p.2 j)).totalDegree ≤
        ∑ j, γf p.2 j := by
      refine (l5d_totalDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, mul_one]
    have h3 := hγdeg p.2 hp2
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hfam_img : ∀ p ∈ J, mkP (φ (fam p)) = w p.1 • p.2 := by
    intro p hp
    obtain ⟨hp2, -⟩ := (hmemJ p).1 hp
    have hA : φ (∏ i, X (c i) ^ p.1 i) = C (w p.1) := by
      rw [map_prod, map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hc, map_pow]
    have hB : φ (∏ j, X (iY j) ^ (γf p.2 j)) = monomial (γf p.2) 1 := by
      simp only [map_prod, map_pow, hY]
      rw [MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
      intro j; simp
    simp only [fam, map_mul, hA, hB]
    rw [← map_mul, ← smul_eq_C_mul, map_smul, hγv p.2 hp2]
  -- linear independence of the products `w α • v`
  have hw : LinearIndependent k w := by
    have hmon : LinearIndependent k (fun α : Fin b → ℕ =>
        (monomial (Finsupp.equivFunOnFinite.symm α) (1 : k) : MvPolynomial (Fin b) k)) :=
      (MvPolynomial.basisMonomials (Fin b) k).linearIndependent.comp _
        Finsupp.equivFunOnFinite.symm.injective
    have hker : LinearMap.ker (MvPolynomial.aeval u : MvPolynomial (Fin b) k →ₐ[k] K).toLinearMap
        = ⊥ := LinearMap.ker_eq_bot.mpr hu
    have h := hmon.map' _ hker
    convert h using 1
    funext α
    simp [w, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  have hSli : LinearIndependent K (fun v : s n => (v : Bk)) := hsli n
  have hprod := linearIndependent_smul hw hSli
  let ι : J → (Fin b → ℕ) × s n := fun p => (p.1.1, ⟨p.1.2, ((hmemJ p.1).1 p.2).1⟩)
  have hι : Function.Injective ι := by
    rintro ⟨⟨α, v⟩, hp⟩ ⟨⟨α', v'⟩, hp'⟩ h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hJli : LinearIndependent k (fun p : J => w p.1.1 • p.1.2) := hprod.comp ι hι
  let ψ : (MvPolynomial (Fin N) k ⧸ I) →ₐ[k] Bk :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k P).comp φ) (fun f hf => by
      simp only [AlgHom.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIP f hf))
  let mkI := Ideal.Quotient.mkₐ k I
  have hψ : ∀ p : J, ψ (mkI (fam p.1)) = w p.1.1 • p.1.2 := by
    intro p
    rw [← hfam_img p.1 p.2]
    rfl
  have hli1 : LinearIndependent k (fun p : J => mkI (fam p.1)) := by
    apply LinearIndependent.of_comp ψ.toLinearMap
    convert hJli using 1
    funext p
    exact hψ p
  let Wn := (restrictTotalDegree (Fin N) k n).map mkI.toLinearMap
  have hmemW : ∀ p : J, mkI (fam p.1) ∈ Wn := fun p =>
    ⟨fam p.1, (mem_restrictTotalDegree _ _ _).mpr (hfam_deg p.1 p.2), rfl⟩
  have hli2 : LinearIndependent k (fun p : J => (⟨mkI (fam p.1), hmemW p⟩ : Wn)) :=
    LinearIndependent.of_comp Wn.subtype hli1
  have hJcard : J.card ≤ Module.finrank k Wn := by
    have := hli2.fintype_card_le_finrank
    simpa using this
  -- counting
  have hJsum : J.card = ∑ α ∈ l5dSimplex b n, (S.filter fun v => ∑ i, α i + lev v ≤ n).card := by
    simp only [J, Finset.card_filter, Finset.sum_product]
  have hfilt : ∀ α ∈ l5dSimplex b n, (S.filter fun v => ∑ i, α i + lev v ≤ n).card =
      Module.finrank K ((restrictTotalDegree (Fin D) K (n - ∑ i, α i)).map mkP.toLinearMap) := by
    intro α hα
    rw [← hcard, Set.ncard_eq_toFinset_card _ (hsfin _)]
    congr 1
    ext v
    rw [Finset.mem_filter, hmemS, Set.Finite.mem_toFinset]
    rw [l5d_mem_simplex] at hα
    constructor
    · rintro ⟨hv, hl⟩
      exact (hlev_iff v hv _).2 (by omega)
    · intro hv
      have hvn : v ∈ s n := hsmono (Nat.sub_le _ _) hv
      exact ⟨hvn, by have := (hlev_iff v hvn _).1 hv; omega⟩
  have hsub : l5dSimplex b (n - d) ⊆ l5dSimplex b n := by
    intro α hα
    rw [l5d_mem_simplex] at hα ⊢
    omega
  have hlow : d * (n - d + (b + μ)).choose (b + μ) ≤ J.card := by
    rw [← l5d_card_simplex, ← l5d_sum_simplex, Finset.mul_sum, hJsum]
    calc ∑ α ∈ l5dSimplex b (n - d), d * (l5dSimplex μ (n - d - ∑ i, α i)).card
        ≤ ∑ α ∈ l5dSimplex b (n - d),
            (S.filter fun v => ∑ i, α i + lev v ≤ n).card := by
          refine Finset.sum_le_sum fun α hα => ?_
          rw [hfilt α (hsub hα), l5d_card_simplex]
          have hα' := l5d_mem_simplex.mp hα
          have h := hK (n - ∑ i, α i) (by omega)
          rwa [show n - ∑ i, α i - d = n - d - ∑ i, α i by omega] at h
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  exact hlow.trans hJcard

private lemma l5d_dim_mono {Ω : Type*} [Field Ω] {m : ℕ} {A B : Set (Fin m → Ω)} (h : A ⊆ B) :
    Var.dim A ≤ Var.dim B :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor (MvPolynomial.vanishingIdeal_anti_mono h))
    (Ideal.Quotient.factor_surjective _)

end L5dGeneric

/-- Coordinates of `V` that are algebraically independent over `𝔽` in `𝔽[V]` (helper for
`l5b2c5_divisor_degree_le`; same argument as `dimension_d_coordinate_independent` in `Chain`). -/
private lemma l5d_coord_indep {k v : ℕ} {V : Set (Fin k → M)} (hV : Var.IsIrredOver 𝔽 M V)
    (hv : Var.dim V = v) : ∃ coord : Fin v → Fin k,
      AlgebraicIndependent 𝔽 (fun i => (Ideal.Quotient.mk (vanishingIdeal 𝔽 V)
        (MvPolynomial.X (coord i)) : MvPolynomial (Fin k) 𝔽 ⧸ vanishingIdeal 𝔽 V)) := by
  classical
  obtain ⟨C, hC, hCdim⟩ :=
    Var.exists_component_dim_eq (l5a1c_isClosedOver_baseChange hV.1) hV.2.1
  have hCirr : Var.IsIrredOver M M C := hC.2.1
  have hCdim' : Var.dim C = v := hCdim.trans hv
  let I : Ideal (MvPolynomial (Fin k) M) := vanishingIdeal M C
  haveI : I.IsPrime := hCirr.2.2
  let A := MvPolynomial (Fin k) M ⧸ I
  have hdim : ringKrullDim A = (v : WithBot ℕ∞) := by
    simpa [Var.dim, I, A] using hCdim'
  have htrdeg : Algebra.trdeg M A = (v : Cardinal) :=
    (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := A) v).mp hdim
  let qm : MvPolynomial (Fin k) M →ₐ[M] A := Ideal.Quotient.mkₐ M I
  let Xbar : Fin k → A := fun i => qm (MvPolynomial.X i)
  have hspan : Algebra.adjoin M (Set.range Xbar) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have hqae : MvPolynomial.aeval Xbar = qm := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [Xbar]
    rw [hqae]
    refine (AlgHom.range_eq_top qm).mpr ?_
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    exact ⟨p, rfl⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range Xbar)) A :=
    ⟨fun x => by
      let S' := Algebra.adjoin M (Set.range Xbar)
      have hS : S' = ⊤ := hspan
      let x' : S' := ⟨x, by change x ∈ S'; rw [hS]; exact Set.mem_univ _⟩
      refine ⟨Polynomial.X - Polynomial.C x', ?_, ?_⟩
      · exact Polynomial.X_sub_C_ne_zero x'
      · simp [x']⟩
  letI : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range Xbar)) A := hAlg
  obtain ⟨t, htSub, htBasis⟩ :=
    exists_isTranscendenceBasis_subset (R := M) (s := Set.range Xbar)
  have htFinite : t.Finite := (Set.finite_range Xbar).subset htSub
  letI : Finite t := htFinite
  letI : Fintype t := Fintype.ofFinite t
  have htcard : Fintype.card t = v := by
    simpa [htrdeg] using htBasis.cardinalMk_eq_trdeg
  let e : Fin v ≃ t := (Fintype.equivFinOfCardEq htcard).symm
  have hmem : ∀ z : t, ∃ i : Fin k, Xbar i = z.1 := by
    intro z
    obtain ⟨i, hi⟩ := htSub z.2
    exact ⟨i, hi⟩
  let coord : Fin v → Fin k := fun j => Classical.choose (hmem (e j))
  have hcoord : ∀ j, Xbar (coord j) = (e j).1 := fun j => Classical.choose_spec (hmem (e j))
  have hbasis : AlgebraicIndependent M (fun j : Fin v => Xbar (coord j)) := by
    have hrepr : (fun j : Fin v => Xbar (coord j)) = fun j => (e j).1 := by
      funext j
      exact hcoord j
    rw [hrepr]
    exact htBasis.1.comp e e.injective
  refine ⟨coord, ?_⟩
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hbasis ⊢
  intro f hf
  have hfV : MvPolynomial.rename coord f ∈ vanishingIdeal 𝔽 V := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hf]
    have hr : MvPolynomial.rename coord f =
        MvPolynomial.aeval (fun i => (MvPolynomial.X (coord i) : MvPolynomial (Fin k) 𝔽)) f := by
      rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.rename coord f),
        MvPolynomial.aeval_rename]
      rfl
    rw [hr]
    exact MvPolynomial.comp_aeval_apply
      (f := fun i => (MvPolynomial.X (coord i) : MvPolynomial (Fin k) 𝔽))
      (Ideal.Quotient.mkₐ 𝔽 (vanishingIdeal 𝔽 V)) f
  have hzero : MvPolynomial.map (algebraMap 𝔽 M) f = 0 := by
    apply hbasis
    have h1 := MvPolynomial.comp_aeval_apply
      (f := fun i => (MvPolynomial.X (coord i) : MvPolynomial (Fin k) M)) qm
      (MvPolynomial.map (algebraMap 𝔽 M) f)
    change MvPolynomial.aeval (fun j => qm (MvPolynomial.X (coord j))) _ = 0
    rw [← h1]
    have hr : MvPolynomial.aeval (fun i => (MvPolynomial.X (coord i) : MvPolynomial (Fin k) M))
        (MvPolynomial.map (algebraMap 𝔽 M) f) =
        MvPolynomial.rename coord (MvPolynomial.map (algebraMap 𝔽 M) f) := by
      rw [← MvPolynomial.aeval_X_left_apply
        (MvPolynomial.rename coord (MvPolynomial.map (algebraMap 𝔽 M) f)),
        MvPolynomial.aeval_rename]
      rfl
    rw [hr]
    rw [← MvPolynomial.map_rename]
    change Ideal.Quotient.mk I _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro x hx
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hfV x (hC.1 hx)
  exact MvPolynomial.map_injective _ (algebraMap 𝔽 M).injective (by simpa using hzero)

/-- Algebraic independence of the chosen base coordinates in `F = 𝔽(V)(t,z)` (helper for
`l5b2c5_divisor_degree_le`). -/
private lemma l5d_base_indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {v : ℕ} (coord : Fin v → Fin S.m)
    (hcoord : AlgebraicIndependent 𝔽 (fun i => (Ideal.Quotient.mk (vanishingIdeal 𝔽 V)
        (MvPolynomial.X (coord i)) : MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V))) :
    AlgebraicIndependent 𝔽 (fun i : Fin (v + (S.h + 1)) =>
      algebraMap (l5bBaseCoord S V) (l5bField S V) (l5a1e_baseMap S V (MvPolynomial.X
        (Fin.append (fun i => Fin.castAdd (S.h + 1) (coord i)) (fun j => Fin.natAdd S.m j) i)))) := by
  classical
  let A := MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V
  let a : Fin v → A := fun i => Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.X (coord i))
  let g : Fin (v + (S.h + 1)) → l5bBaseCoord S V := Fin.append
    (fun i => MvPolynomial.C (a i)) (fun j => MvPolynomial.X j)
  have hg : ∀ i, l5a1e_baseMap S V (MvPolynomial.X
      (Fin.append (fun i => Fin.castAdd (S.h + 1) (coord i)) (fun j => Fin.natAdd S.m j) i)) =
      g i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [g, a, l5a1e_baseMap, Fin.append_left]
    · simp [g, l5a1e_baseMap, Fin.append_right]
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom 𝔽 (l5bBaseCoord S V) (l5bField S V)) :=
    IsFractionRing.injective (l5bBaseCoord S V) (l5bField S V)
  have hgind : AlgebraicIndependent 𝔽 g := by
    rw [algebraicIndependent_iff_injective_aeval]
    let T : MvPolynomial (Fin (v + (S.h + 1))) 𝔽 →ₐ[𝔽] l5bBaseCoord S V :=
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval a)).comp
        ((MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1)) (Fin v)).toAlgHom.comp
          (MvPolynomial.rename fun i => (finSumFinEquiv.symm i).swap))
    have hT : MvPolynomial.aeval g = T := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp [T, g, a, Fin.append_left, MvPolynomial.sumAlgEquiv_X_inr]
      · simp [T, g, Fin.append_right, MvPolynomial.sumAlgEquiv_X_inl]
    rw [hT]
    have ha : Function.Injective (MvPolynomial.aeval a) :=
      (algebraicIndependent_iff_injective_aeval).mp hcoord
    refine (MvPolynomial.map_injective _ ha).comp
      ((MvPolynomial.sumAlgEquiv 𝔽 (Fin (S.h + 1)) (Fin v)).injective.comp
        (MvPolynomial.rename_injective _ ?_))
    intro i j hij
    have := congrArg Sum.swap hij
    simp only [Sum.swap_swap] at this
    exact finSumFinEquiv.symm.injective this
  have h := hgind.map' hinj
  convert h using 1
  funext i
  simp only [Function.comp_apply, IsScalarTower.coe_toAlgHom', hg]

private lemma l5d_linPoly_deg {K : Type*} [Field K] {D : ℕ} (L : Matrix (Fin D) (Fin D) K)
    (i : Fin D) : (l5bLinPoly L i).totalDegree ≤ 1 := by
  unfold l5bLinPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- L5-b2c helper (degree of the `F`-image equation; geometric core, proved). A nonzero
`F`-polynomial `Q` dividing every `F`-polynomial that vanishes on the image `l5bVec L j '' R`
of the generic fibre has total degree at most `H`.
This is a multiplicity-sensitive bound: it is not implied by `Var.deg R ≤ H` (example
`W = {y^p = x}`: `R` is one point, while the `F`-equation `y^p - x` has degree `p = deg W`).
Intended proof (Hilbert functions): the kernel of `F[y] → F[Y]/P` (`P` the prime ideal of the
generic fibre over `F`) is `(Q₀)` with `Q ∣ Q₀`, so `F[Y]_{≤ i}/P` has `F`-dimension at least
`HF_hyp(deg Q, i) = C(i+μ+1, μ+1) - C(i-deg Q+μ+1, μ+1)` (the forms `ℓ` are an invertible linear
change of coordinates). Choose nested `F`-bases of these filtered pieces made of `Y`-monomials
and a transcendence basis `u` of the base among the coordinates (`b = dim V + h + 1` elements).
The products `u^α · Y^γ` are `𝔽`-linearly independent modulo `I_𝔽(W)`, and a Vandermonde
convolution gives `HF_𝔽(W)(n) ≥ C(n+b+μ+1, b+μ+1) - C(n-deg Q+b+μ+1, b+μ+1)`, whose leading
coefficient is `deg Q / (b+μ)!`. Comparing with `HF_𝔽(W)(n) ≤ (deg W + ε) n^{dim W}/(dim W)!`
(subadditivity over the `M`-components) gives `deg Q ≤ deg W ≤ H`.
Formal proof: `l5d_K_lower` (F-side), `l5d_F_lower` (Vandermonde count over 𝔽), `l5d_HF_upper` and
`l5d_HF_le_HF` (sharp upper bound), combined by `l5d_le_of_HF_bounds`. -/
theorem l5b2c5_divisor_degree_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hL : Matrix.det L ≠ 0) (j : Fin (S.D - μ))
    (Q : MvPolynomial (Fin (μ + 1)) (l5bField S V)) (hQ : Q ≠ 0)
    (hQdvd : ∀ h : MvPolynomial (Fin (μ + 1)) (l5bField S V),
      (∀ y ∈ l5bGen S V E, MvPolynomial.eval (l5bVec hμ L j y)
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) h) = 0) → Q ∣ h) :
    Q.totalDegree ≤ H := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  -- dimensions: `dim V = v`, `dim W = e = b + μ` with `b = v + h + 1`
  obtain ⟨v, hv⟩ : ∃ v : ℕ, Var.dim V = v := by
    obtain ⟨C, hC, hCdim⟩ :=
      Var.exists_component_dim_eq (l5a1c_isClosedOver_baseChange hV.1) hV.2.1
    obtain ⟨v, hv⟩ := l5d_dim_eq_nat hC.2.1
    exact ⟨v, hCdim.symm.trans hv⟩
  have hdimW : Var.dim W = ((v + (S.h + 1) + μ : ℕ) : WithBot ℕ∞) := by
    rw [hdim, hv]
    rw [show v + (S.h + 1) + μ = v + (S.h + 1 + μ) by ring]
    norm_cast
  obtain ⟨coord, hcoord⟩ := l5d_coord_indep hV hv
  let bidx : Fin (v + (S.h + 1)) → Fin (S.m + (S.h + 1)) :=
    Fin.append (fun i => Fin.castAdd (S.h + 1) (coord i)) (fun j => Fin.natAdd S.m j)
  let u : Fin (v + (S.h + 1)) → K := fun i =>
    algebraMap (l5bBaseCoord S V) K (l5a1e_baseMap S V (MvPolynomial.X (bidx i)))
  have hu : AlgebraicIndependent 𝔽 u := l5d_base_indep S V coord hcoord
  have hc : ∀ i, l5bToK S V (MvPolynomial.X (Fin.castAdd S.D (bidx i))) =
      MvPolynomial.C (u i) := fun i => l5a1e_toK_X_base S V (bidx i)
  have hY : ∀ k, l5bToK S V (MvPolynomial.X (S.iY k)) = MvPolynomial.X k :=
    fun k => l5a1e_toK_X_Y S V k
  -- the `F`-ideal of the generic fibre
  let P : Ideal (MvPolynomial (Fin S.D) K) :=
    (vanishingIdeal Ω (l5bGen S V E)).comap (MvPolynomial.map (algebraMap K Ω))
  have hIP : ∀ f ∈ vanishingIdeal 𝔽 W, l5bToK S V f ∈ P := by
    intro f hf
    have hrad : vanishingIdeal 𝔽 W = (Ideal.span (Set.range E)).radical := by
      rw [hWzero, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    rw [hrad] at hf
    obtain ⟨k, hk⟩ := hf
    let g : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.D) Ω :=
      (MvPolynomial.map (algebraMap K Ω)).comp (l5bToK S V).toRingHom
    have hle : Ideal.span (Set.range E) ≤
        (Ideal.span (Set.range (l5bGenEq S V E))).comap g := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    have hgk := hle hk
    rw [Ideal.mem_comap, map_pow] at hgk
    change ∀ y ∈ l5bGen S V E, _ = 0
    intro y hy
    have h0 := hy _ hgk
    rw [map_pow] at h0
    by_contra hne
    exact pow_ne_zero k hne h0
  -- the pull-back along the linear forms
  let comp : MvPolynomial (Fin (μ + 1)) K →ₐ[K] MvPolynomial (Fin S.D) K :=
    MvPolynomial.aeval (Fin.append (fun a : Fin μ => l5bLinPoly L (l5bII hμ a))
      (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j)))
  have hcompdeg : ∀ h, (comp h).totalDegree ≤ h.totalDegree := by
    intro h
    refine Var.totalDegree_aeval_le_one _ (fun i => ?_) h
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact l5d_linPoly_deg _ _
    · rw [Fin.append_right]; exact l5d_linPoly_deg _ _
  have hQ' : ∀ h, comp h ∈ P → Q ∣ h := by
    intro h hh
    apply hQdvd
    intro y hy
    have h1 : MvPolynomial.aeval y (MvPolynomial.map (algebraMap K Ω) (comp h)) = 0 := hh y hy
    have h2 := l5b_eval_comp (Ω := Ω) hμ L j h y
    change MvPolynomial.aeval y (MvPolynomial.map (algebraMap K Ω) (comp h)) = _ at h2
    rw [h1] at h2
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h2.symm
  have hK := fun i hi => l5d_K_lower P comp hcompdeg Q hQ hQ' i hi
  have hlow : ∀ n, Q.totalDegree ≤ n →
      Q.totalDegree * (n - Q.totalDegree + (v + (S.h + 1) + μ)).choose (v + (S.h + 1) + μ) ≤
        Var.HF 𝔽 W n := fun n hn =>
    l5d_F_lower (l5bToK S V) (vanishingIdeal 𝔽 W) P hIP (fun i => Fin.castAdd S.D (bidx i)) u hc
      hu S.iY hY hK n hn
  have hWM : Var.IsClosedOver M M W := l5a1c_isClosedOver_baseChange hW.1
  have hcompdim : ∀ C ∈ Var.components W, Var.dim C ≤ ((v + (S.h + 1) + μ : ℕ) : WithBot ℕ∞) :=
    fun C hC => (l5d_dim_mono hC.1).trans hdimW.le
  refine l5d_le_of_HF_bounds (Var.HF 𝔽 W) hlow fun ε hε => ?_
  filter_upwards [l5d_HF_upper hWM hcompdim hH ε hε] with n hn
  have h1 : (Var.HF 𝔽 W n : ℝ) ≤ Var.HF M W n := by exact_mod_cast l5d_HF_le_HF hW.1 n
  have h2 : (0 : ℝ) ≤ ((v + (S.h + 1) + μ).factorial : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- L5-b2c helper (image of an `F`-scheme of degree `≤ H` has `F`-equation of degree `≤ H`).
Assembled from `l5b2c5_G_props`, `l5b2c5_descend`, `l5b2c5_kernel_dvd` and
`l5b2c5_divisor_degree_le`. For each projection `l5bVec hμ L j`, the minimal `p`-power equation over `F` of the
image of the generic fibre has total degree at most `H`, and the `Ω`-equation `l5b2cG` has
degree at least `1` (its derivative is nonzero by `hsep`). Intended proof: the degree of the
`F`-equation is the multiplicity-counted degree of the image cycle of the generic fibre, bounded
by the degree of the source, hence by `deg W ≤ H`. -/
private theorem l5b2c_imageF_degree_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (hRdeg : Var.deg (l5bGen S V E) ≤ (H : ℕ∞))
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V))))
    (j : Fin (S.D - μ)) :
    ∃ Hj : MvPolynomial (Fin (μ + 1)) (l5bField S V),
      MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) Hj =
        (l5b2cG S V E μ hμ L hsep j) ^
          (ringChar 𝔽 ^ l5b2cExp S V (l5b2cG S V E μ hμ L hsep j)) ∧
      Hj.totalDegree ≤ H ∧
      1 ≤ (l5b2cG S V E μ hμ L hsep j).totalDegree ∧
      (l5b2cG S V E μ hμ L hsep j) ≠ 0 := by
  obtain ⟨hGne, hG1, hfix, -, -⟩ := l5b2c5_G_props S V E μ hμ L hsep j hRne
  obtain ⟨Hj, hmap⟩ := l5b2c5_descend S V (l5b2cG S V E μ hμ L hsep j) hfix
  have hHj0 : Hj ≠ 0 := by
    rintro rfl
    rw [map_zero] at hmap
    exact pow_ne_zero _ hGne hmap.symm
  have hL : Matrix.det L ≠ 0 := by
    intro h0
    apply hsep.1
    rw [show L.map (algebraMap (l5bField S V) (l5bOmega S V)) =
      (algebraMap (l5bField S V) (l5bOmega S V)).mapMatrix L from rfl, ← RingHom.map_det, h0,
      map_zero]
  refine ⟨Hj, hmap, ?_, hG1, hGne⟩
  exact l5b2c5_divisor_degree_le S hV hW hsub hdom hdim hμ hμlt hH hEvan hEdeg hWzero hRne
    hRdim L hL j Hj hHj0
    (fun h hh => l5b2c5_kernel_dvd S V E μ hμ L hsep j hRne
      (l5b2c5_aut_transitive S hV hW hsub hdom hdim hH hEvan hEdeg hWzero) Hj hmap h hh)


/-- L5-b2c (exponent bound row, sorried). The minimal common `p`-power exponent of the
component image equations is at most `H`; intended proof via the multiplicity-counted degree
of the image cycle of the generic fibre, bounded by `deg W ≤ H`. -/
private theorem l5b2c_pexp_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (hRdeg : Var.deg (l5bGen S V E) ≤ (H : ℕ∞))
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V)))) :
    ringChar 𝔽 ^ (Finset.univ.sup (fun j : Fin (S.D - μ) =>
      l5b2cExp S V (l5b2cG S V E μ hμ L hsep j))) ≤ H := by
  classical
  have hp_pos : 0 < ringChar 𝔽 :=
    Nat.Prime.pos (CharP.char_is_prime 𝔽 (ringChar 𝔽))
  have hbound : ∀ j : Fin (S.D - μ),
      ringChar 𝔽 ^ (l5b2cExp S V (l5b2cG S V E μ hμ L hsep j)) ≤ H := by
    intro j
    obtain ⟨Hj, hmap, hdegH, hdegG1, hGne⟩ :=
      l5b2c_imageF_degree_le S hV hW hsub hdom hdim hμ hμlt hH hcore hJH
        hEvan hEdeg hWzero hRne hRdim hRdeg L hsep j
    let K := l5bField S V
    let Ω := l5bOmega S V
    let G := l5b2cG S V E μ hμ L hsep j
    let k := l5b2cExp S V G
    have hsupp : (MvPolynomial.map (algebraMap K Ω) Hj).support = Hj.support :=
      MvPolynomial.support_map_of_injective Hj (RingHom.injective (algebraMap K Ω))
    have hdegmap : (MvPolynomial.map (algebraMap K Ω) Hj).totalDegree = Hj.totalDegree := by
      unfold MvPolynomial.totalDegree
      rw [hsupp]
    have hpowdeg : ∀ m : ℕ, (G ^ m).totalDegree = m * G.totalDegree := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero m hGne) hGne,
            ih, Nat.succ_mul]
    have hdeg_eq : Hj.totalDegree =
        ((ringChar 𝔽 ^ k) * G.totalDegree) := by
      rw [← hdegmap, hmap, hpowdeg]
    have hdegbound : (ringChar 𝔽 ^ k) * G.totalDegree ≤ H := by
      rw [← hdeg_eq]
      exact hdegH
    have hle_mul : ringChar 𝔽 ^ k ≤ (ringChar 𝔽 ^ k) * G.totalDegree :=
      Nat.le_mul_of_pos_right _ (by
        change 0 < (l5b2cG S V E μ hμ L hsep j).totalDegree
        omega)
    exact hle_mul.trans hdegbound
  haveI : Nonempty (Fin (S.D - μ)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (S.D - μ))))
    Finset.univ_nonempty (fun j => l5b2cExp S V (l5b2cG S V E μ hμ L hsep j))
  rw [hj0]
  exact hbound j0


/-- Helper (L5-b2c): sum over an image of a finset is bounded by the sum over the source. -/
private lemma l5b2c_sum_image_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (g : α → β) (h : β → ℕ) :
    ∑ b ∈ s.image g, h b ≤ ∑ a ∈ s, h (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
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
        rw [himg, Finset.sum_insert ha]
        exact ih.trans (le_add_of_nonneg_left (Nat.zero_le _))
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
        have hlhs : ∑ b ∈ (insert a s).image g, h b =
            h (g a) + ∑ x ∈ s.image g, h x := by
          rw [himg, Finset.sum_insert hmem]
        have hrhs : ∑ x ∈ insert a s, h (g x) =
            h (g a) + ∑ x ∈ s, h (g x) := Finset.sum_insert ha
        calc ∑ b ∈ (insert a s).image g, h b
            = h (g a) + ∑ x ∈ s.image g, h x := hlhs
          _ ≤ h (g a) + ∑ x ∈ s, h (g x) := add_le_add le_rfl ih
          _ = ∑ x ∈ insert a s, h (g x) := hrhs.symm

/-- Helper (L5-b2c): `∑ᶠ` over a finite set is a `Finset` sum. -/
private lemma l5b2c_finsum_mem_eq_finset_sum {α M : Type*} [AddCommMonoid M] {S : Set α}
    (hS : S.Finite) (f : α → M) :
    (∑ᶠ a ∈ S, f a) = ∑ a ∈ hS.toFinset, f a := by
  classical
  have hf : (S ∩ Function.support f).Finite := hS.subset Set.inter_subset_left
  rw [finsum_mem_eq_sum f (hf := hf)]
  apply Finset.sum_subset
  · intro x hx
    have hx1 := (Set.Finite.mem_toFinset hf).mp hx
    exact (Set.Finite.mem_toFinset hS).mpr hx1.1
  · intro x hxS hxnot
    have hxS' : x ∈ S := (Set.Finite.mem_toFinset hS).mp hxS
    have hnotsupp : x ∉ Function.support f := by
      intro hs
      exact hxnot ((Set.Finite.mem_toFinset hf).mpr ⟨hxS', hs⟩)
    exact Function.notMem_support.mp hnotsupp

/-- Helper (L5-b2c): evaluation of a pulled-back polynomial agrees with evaluation at
`l5bVec`. -/
lemma l5b2c_eval_comp_same {Ω : Type*} [Field Ω] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) Ω) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) Ω) (y : Fin D → Ω) :
    MvPolynomial.eval y (l5bComp hμ L j h) =
      MvPolynomial.eval (l5bVec hμ L j y) h := by
  have h1 := l5b_eval_comp (K := Ω) (Ω := Ω) hμ L j h y
  simpa using h1

/-- Helper (L5-b2c): two monic polynomials dividing each other are equal. -/
lemma l5b2c_monic_assoc_eq {n : ℕ} {Ω : Type*} [Field Ω]
    (m : MonomialOrder (Fin n)) {f g : MvPolynomial (Fin n) Ω}
    (hf : m.leadingCoeff f = 1) (hg : m.leadingCoeff g = 1)
    (hfg : f ∣ g) (hgf : g ∣ f) : f = g := by
  classical
  have hzero : m.leadingCoeff (0 : MvPolynomial (Fin n) Ω) = 0 :=
    m.leadingCoeff_eq_zero_iff.mpr rfl
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, hzero] at hf
    exact one_ne_zero hf.symm
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, hzero] at hg
    exact one_ne_zero hg.symm
  obtain ⟨q, hq⟩ := hfg
  obtain ⟨r, hr⟩ := hgf
  have hqr : q * r = 1 := by
    apply mul_left_cancel₀ hf0
    calc f * (q * r) = f * q * r := by ring
      _ = g * r := by rw [← hq]
      _ = f := hr.symm
      _ = f * 1 := (mul_one f).symm
  have hq_unit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨r, hqr⟩
  obtain ⟨c, hc_unit, hqc⟩ :=
    (MvPolynomial.isUnit_iff_eq_C_of_isReduced (R := Ω) (σ := Fin n)).mp hq_unit
  have hc0 : c ≠ 0 := by
    intro h0
    have hq0' : q = 0 := by rw [hqc, h0, map_zero]
    rw [hq0', zero_mul] at hqr
    exact zero_ne_one hqr
  have hc1 : c = 1 := by
    have h1 := hg
    rw [hq, hqc, mul_comm, l5b2c_leadingCoeff_C_mul c hc0 f, hf, mul_one] at h1
    exact h1
  rw [hq, hqc, hc1]
  simp

/-- Helper (L5-b2c): total degree of a nonzero finite product is the sum of total degrees. -/
private lemma l5b2c_totalDegree_prod {n : ℕ} {Ω : Type*} [Field Ω] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) Ω)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hprod : (∏ i ∈ s, f i) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        exact hs
      rw [MvPolynomial.totalDegree_mul_of_isDomain hfa hprod, ih hs]

/-- Helper (L5-b2c): a product of elements outside a prime ideal lies outside it. -/
private lemma l5b2c_prod_not_mem_prime {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I.IsPrime) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∉ I) : (∏ i ∈ s, f i) ∉ I := by
  classical
  haveI := hI
  rw [Ideal.IsPrime.prod_mem_iff]
  rintro ⟨i, hi, hmem⟩
  exact hf i hi hmem

/-- Helper (L5-b2c): product rule for `pderiv`. -/
private lemma l5b2c_pderiv_prod {σ R : Type*} [CommRing R] [DecidableEq σ] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → MvPolynomial σ R) (i : σ) :
    MvPolynomial.pderiv i (∏ a ∈ s, f a) =
      ∑ a ∈ s, MvPolynomial.pderiv i (f a) * ∏ b ∈ s.erase a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
        Finset.mul_sum]
      have herase : (insert a s).erase a = s := Finset.erase_insert ha
      rw [herase]
      have hcongr : ∑ b ∈ s, MvPolynomial.pderiv i (f b) * ∏ c ∈ (insert a s).erase b, f c
          = ∑ b ∈ s, f a * (MvPolynomial.pderiv i (f b) * ∏ c ∈ s.erase b, f c) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        have hins : (insert a s).erase b = insert a (s.erase b) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxb, rfl | hx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxb, hx⟩
          · rintro (rfl | ⟨hxb, hx⟩)
            · exact ⟨fun h => hba h.symm, Or.inl rfl⟩
            · exact ⟨hxb, Or.inr hx⟩
        rw [hins, Finset.prod_insert (by simp [Finset.mem_erase, ha])]
        ring
      rw [hcongr]

/-- Helper (L5-b2c): scalar extension of a finite sum of monomials. -/
lemma l5b2c_map_sum_monomial {K Ω σ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [DecidableEq σ] (s : Finset (σ →₀ ℕ)) (e : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → K) :
    MvPolynomial.map (algebraMap K Ω)
        (∑ β ∈ s, MvPolynomial.monomial (e β) (c β)) =
      ∑ β ∈ s, MvPolynomial.monomial (e β) (algebraMap K Ω (c β)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, map_add, MvPolynomial.map_monomial, ih]

/-- Helper (L5-b2c): a `p^k`-th power expands as a sum of monomials with scaled exponents
and powered coefficients. -/
lemma l5b2c_pow_eq_sum_monomial {σ R : Type*} [CommRing R] [DecidableEq σ]
    (p k : ℕ) [ExpChar R p] (f : MvPolynomial σ R) :
    f ^ (p ^ k) =
      ∑ β ∈ f.support, MvPolynomial.monomial (p ^ k • β) (f.coeff β ^ (p ^ k)) := by
  classical
  rw [← MvPolynomial.map_iterateFrobenius_expand p f k]
  conv_lhs => rw [MvPolynomial.as_sum f]
  simp only [map_sum, MvPolynomial.expand_monomial, MvPolynomial.map_monomial]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1

set_option maxHeartbeats 4000000 in
/-- L5-b2c (descent of the image hypersurface). Given `F`-rational separating coordinates,
Aut-stability of the image over `Ω/F` gives an `F`-equation for a `p^e`-th power of each
`Ω`-equation, with degree bounded by `H`, and a common point `Y` with nonzero last derivative. -/
theorem l5b2_descent (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (hRdeg : Var.deg (l5bGen S V E) ≤ (H : ℕ∞))
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (hsep : l5b2Separating S V E μ hμ
      (L.map (algebraMap (l5bField S V) (l5bOmega S V)))) :
    ∃ (pexp : ℕ)
      (Hj : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bField S V))
      (G : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bOmega S V)),
      0 < pexp ∧ (∃ k : ℕ, pexp = ringChar 𝔽 ^ k) ∧ pexp ≤ H ∧
      (∀ j, (Hj j).totalDegree ≤ pexp * H) ∧
      (∀ j, MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j) =
        (G j) ^ pexp) ∧
      (∀ j, ∀ y ∈ l5bGen S V E,
        MvPolynomial.eval (l5bVec hμ L j y)
          (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j)) = 0) ∧
      ∃ Y ∈ l5bGen S V E, ∀ j,
        MvPolynomial.eval (l5bVec hμ L j Y)
          (MvPolynomial.pderiv (l5bLast μ) (G j)) ≠ 0 := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let R := l5bGen S V E
  let LΩ : Matrix (Fin S.D) (Fin S.D) Ω := L.map (algebraMap K Ω)
  let p := ringChar 𝔽
  haveI : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  haveI hCharK : CharP K p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K) p).mp inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K Ω) p).mp hCharK
  have hRcl : Var.IsClosedOver Ω Ω R :=
    ⟨Ideal.span (Set.range (l5bGenEq S V E)), rfl⟩
  have hcompFin : (Var.components R).Finite := (Var.components_finite hRcl).1
  have hRunion : R = ⋃₀ Var.components R := (Var.components_finite hRcl).2
  let comps : Finset (Set (Fin S.D → Ω)) := hcompFin.toFinset
  have hmemcomps : ∀ C, C ∈ comps ↔ C ∈ Var.components R := fun C =>
    Set.Finite.mem_toFinset hcompFin
  have hcompsNe : comps.Nonempty := by
    obtain ⟨y, hyR⟩ := hRne
    have hy : y ∈ ⋃₀ Var.components R := hRunion ▸ hyR
    obtain ⟨C, hC, -⟩ := hy
    exact ⟨C, (hmemcomps C).2 hC⟩
  -- selected equations of the images of components
  let rawg : Fin (S.D - μ) → Set (Fin S.D → Ω) → MvPolynomial (Fin (μ + 1)) Ω :=
    fun j C => if hC : C ∈ Var.components R then
      Classical.choose (hsep.2 C hC j) else 0
  have hrawg_spec : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R),
      (rawg j C ≠ 0 ∧
        (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) (rawg j C) = 0) ∧
        (∀ h, (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0) → rawg j C ∣ h) ∧
        (∃ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y)
          (MvPolynomial.pderiv (l5bLast μ) (rawg j C)) ≠ 0)) := by
    intro j C hC
    dsimp only [rawg]
    rw [dif_pos hC]
    exact Classical.choose_spec (hsep.2 C hC j)
  let mo : MonomialOrder (Fin (μ + 1)) := MonomialOrder.degLex
  let mg : Fin (S.D - μ) → Set (Fin S.D → Ω) → MvPolynomial (Fin (μ + 1)) Ω :=
    fun j C => if hC : C ∈ Var.components R then
      MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) * rawg j C else 0
  have hraw_ne : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), rawg j C ≠ 0 :=
    fun j C hC => (hrawg_spec j C hC).1
  have hlc_ne : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), mo.leadingCoeff (rawg j C) ≠ 0 :=
    fun j C hC => mo.leadingCoeff_ne_zero_iff.mpr (hraw_ne j C hC)
  have hmg_def : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R),
      mg j C = MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) * rawg j C := by
    intro j C hC
    dsimp only [mg]
    rw [dif_pos hC]
  have hmg_ne : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), mg j C ≠ 0 := by
    intro j C hC
    rw [hmg_def j C hC]
    exact mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr (inv_ne_zero (hlc_ne j C hC)))
      (hraw_ne j C hC)
  have hmg_monic : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), mo.leadingCoeff (mg j C) = 1 := by
    intro j C hC
    rw [hmg_def j C hC]
    rw [l5b2c_leadingCoeff_C_mul _ (inv_ne_zero (hlc_ne j C hC))]
    field_simp [hlc_ne j C hC]
  have hmg_van : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), ∀ y ∈ C,
      MvPolynomial.eval (l5bVec hμ LΩ j y) (mg j C) = 0 := by
    intro j C hC y hy
    rw [hmg_def j C hC, map_mul]
    rw [(hrawg_spec j C hC).2.1 y hy, mul_zero]
  have hmg_div : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R) (h : MvPolynomial (Fin (μ + 1)) Ω),
      (∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0) → mg j C ∣ h := by
    intro j C hC h hh
    obtain ⟨q, rfl⟩ := (hrawg_spec j C hC).2.2.1 h hh
    refine ⟨MvPolynomial.C (mo.leadingCoeff (rawg j C)) * q, ?_⟩
    rw [hmg_def j C hC]
    symm
    calc MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) * rawg j C *
          (MvPolynomial.C (mo.leadingCoeff (rawg j C)) * q)
        = (MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) *
            MvPolynomial.C (mo.leadingCoeff (rawg j C))) * (rawg j C * q) := by ring
      _ = MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹ *
            mo.leadingCoeff (rawg j C)) * (rawg j C * q) := by rw [MvPolynomial.C_mul]
      _ = rawg j C * q := by
            rw [inv_mul_cancel₀ (hlc_ne j C hC)]; simp
  have hmg_dvd_iff : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R) (h : MvPolynomial (Fin (μ + 1)) Ω),
      mg j C ∣ h ↔ ∀ y ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j y) h = 0 := by
    intro j C hC h
    constructor
    · rintro ⟨q, rfl⟩ y hy
      rw [map_mul, hmg_van j C hC y hy, zero_mul]
    · intro hh
      exact hmg_div j C hC h hh
  have hmg_deriv : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), ∃ y ∈ C,
      MvPolynomial.eval (l5bVec hμ LΩ j y)
        (MvPolynomial.pderiv (l5bLast μ) (mg j C)) ≠ 0 := by
    intro j C hC
    obtain ⟨y, hyC, hne⟩ := (hrawg_spec j C hC).2.2.2
    refine ⟨y, hyC, ?_⟩
    rw [hmg_def j C hC]
    have hp : MvPolynomial.pderiv (l5bLast μ)
        (MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) * rawg j C) =
        MvPolynomial.C ((mo.leadingCoeff (rawg j C))⁻¹) *
          MvPolynomial.pderiv (l5bLast μ) (rawg j C) := by
      rw [MvPolynomial.pderiv_C_mul]
    rw [hp, map_mul]
    refine mul_ne_zero ?_ hne
    rw [MvPolynomial.eval_C]
    exact inv_ne_zero (hlc_ne j C hC)
  -- primeness of the normalized component image equations
  have hmg_prime : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), Prime (mg j C) := by
    intro j C hC
    have hne := hmg_ne j C hC
    refine ⟨hne, ?_, ?_⟩
    · intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨y0, hy0, _⟩ := hmg_deriv j C hC
      have h0 : MvPolynomial.eval (l5bVec hμ LΩ j y0) (u : MvPolynomial (Fin (μ + 1)) Ω) = 0 := by
        rw [hu_eq]
        exact hmg_van j C hC y0 hy0
      have h1 := congrArg (MvPolynomial.eval (l5bVec hμ LΩ j y0)) (Units.mul_inv u)
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro f g hfg
      have hfgvan : ∀ y ∈ C,
          MvPolynomial.eval (l5bVec hμ LΩ j y) (f * g) = 0 :=
        (hmg_dvd_iff j C hC (f * g)).mp hfg
      have hcomp_mem : l5bComp hμ LΩ j f * l5bComp hμ LΩ j g ∈
          vanishingIdeal Ω C := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        have h1 : MvPolynomial.aeval (R := Ω) y (l5bComp hμ LΩ j f * l5bComp hμ LΩ j g) =
            MvPolynomial.eval y (l5bComp hμ LΩ j f * l5bComp hμ LΩ j g) :=
          congrFun (MvPolynomial.aeval_eq_eval (f := y)) _
        rw [h1, map_mul, l5b2c_eval_comp_same hμ LΩ j f y,
          l5b2c_eval_comp_same hμ LΩ j g y, ← map_mul]
        exact hfgvan y hy
      have hIprime : (vanishingIdeal Ω C).IsPrime := hC.2.1.2.2
      rcases hIprime.mem_or_mem' hcomp_mem with hfmem | hgmem
      · left
        rw [hmg_dvd_iff j C hC f]
        intro y hy
        have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hfmem) y hy
        rwa [MvPolynomial.aeval_eq_eval, l5b2c_eval_comp_same hμ LΩ j f y] at h0
      · right
        rw [hmg_dvd_iff j C hC g]
        intro y hy
        have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hgmem) y hy
        rwa [MvPolynomial.aeval_eq_eval, l5b2c_eval_comp_same hμ LΩ j g y] at h0
  -- degree bound for each normalized component equation
  have hRsum : Var.deg R = ∑ C ∈ comps, Var.degIrr C := by
    unfold Var.deg
    exact l5b2c_finsum_mem_eq_finset_sum hcompFin (fun C => Var.degIrr C)
  have hleR : ∀ C, C ∈ Var.components R → Var.degIrr C ≤ Var.deg R := by
    intro C hC
    rw [hRsum]
    exact Finset.single_le_sum (f := fun C => Var.degIrr C)
      (fun C _ => zero_le) ((hmemcomps C).2 hC)
  have hmg_degIrr : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R),
      ((mg j C).totalDegree : ℕ∞) ≤ Var.degIrr C := by
    intro j C hC
    have hZeq : MvPolynomial.vanishingIdeal Ω (l5bVec hμ LΩ j '' C) =
        Ideal.span {mg j C} := by
      apply le_antisymm
      · intro h hh
        rw [Ideal.mem_span_singleton]
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hh
        apply hmg_div j C hC h
        intro y hy
        have h0 := hh (l5bVec hμ LΩ j y) ⟨y, hy, rfl⟩
        rwa [MvPolynomial.aeval_eq_eval] at h0
      · apply Ideal.span_le.mpr
        rintro h rfl
        exact (MvPolynomial.mem_vanishingIdeal_iff).mpr (by
          rintro z ⟨y, hy, rfl⟩
          rw [MvPolynomial.aeval_eq_eval]
          exact hmg_van j C hC y hy)
    let A : (Fin S.D → Ω) →ᵃ[Ω] (Fin (μ + 1) → Ω) :=
      (l5b2c_lin Ω Ω hμ LΩ j).toAffineMap
    have hA_img : A '' C = l5bVec hμ LΩ j '' C := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [A, l5b2c_lin]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [A, l5b2c_lin]⟩
    have hdegW := Var.deg_closure_image_le (hC.2.1.1) A
    rw [hA_img, hZeq] at hdegW
    have hirr : Irreducible (mg j C) := (hmg_prime j C hC).irreducible
    have hspec := Var.degIrr_zeroLocus_irreducible (mg j C) hirr
    have hZirr : Var.IsIrredOver Ω Ω (MvPolynomial.zeroLocus Ω (Ideal.span {mg j C})) :=
      hspec.1
    have hdegZ_degIrr :
        Var.deg (MvPolynomial.zeroLocus Ω (Ideal.span {mg j C})) = Var.degIrr _ :=
      l5b2c_deg_eq_degIrr hZirr
    have hdegC_degIrr : Var.deg C = Var.degIrr C := l5b2c_deg_eq_degIrr hC.2.1
    calc ((mg j C).totalDegree : ℕ∞)
        = Var.degIrr (MvPolynomial.zeroLocus Ω (Ideal.span {mg j C})) := hspec.2.symm
      _ = Var.deg (MvPolynomial.zeroLocus Ω (Ideal.span {mg j C})) := hdegZ_degIrr.symm
      _ ≤ Var.deg C := hdegW
      _ = Var.degIrr C := hdegC_degIrr
  have hmg_degH : ∀ (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R), (mg j C).totalDegree ≤ H := by
    intro j C hC
    exact WithTop.coe_le_coe.mp ((hmg_degIrr j C hC).trans ((hleR C hC).trans hRdeg))
  -- product of distinct normalized component equations
  let img : Fin (S.D - μ) → Finset (MvPolynomial (Fin (μ + 1)) Ω) :=
    fun j => comps.image (mg j)
  let Gj : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) Ω :=
    fun j => ∏ g ∈ img j, g
  have himg_spec : ∀ j g, g ∈ img j ↔ ∃ C ∈ Var.components R, mg j C = g := by
    intro j g
    dsimp only [img]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, (hmemcomps C).mp hC, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨C, (hmemcomps C).mpr hC, rfl⟩
  have himg_ne : ∀ j g, g ∈ img j → g ≠ 0 := by
    intro j g hg
    obtain ⟨C, hC, rfl⟩ := (himg_spec j g).mp hg
    exact hmg_ne j C hC
  have hGj_ne : ∀ j, Gj j ≠ 0 := by
    intro j
    dsimp only [Gj]
    rw [Finset.prod_ne_zero_iff]
    intro g hg
    exact himg_ne j g hg
  have hGj_deg : ∀ j, (Gj j).totalDegree = ∑ g ∈ img j, g.totalDegree := by
    intro j
    dsimp only [Gj]
    exact l5b2c_totalDegree_prod (img j) id (fun g hg => himg_ne j g hg)
  have hGj_deg_le_H : ∀ j, (Gj j).totalDegree ≤ H := by
    intro j
    rw [hGj_deg j]
    have h1 : (∑ g ∈ img j, g.totalDegree) ≤
        ∑ C ∈ comps, (mg j C).totalDegree := by
      dsimp only [img]
      exact l5b2c_sum_image_le comps (mg j) (fun g => g.totalDegree)
    have h2 : (∑ C ∈ comps, (mg j C).totalDegree) ≤ H := by
      have h2inf : ((∑ C ∈ comps, (mg j C).totalDegree : ℕ) : ℕ∞) ≤ (H : ℕ∞) := by
        rw [Nat.cast_sum]
        refine (Finset.sum_le_sum fun C hCmem =>
          hmg_degIrr j C ((hmemcomps C).mp hCmem)).trans ?_
        rw [← hRsum]
        exact hRdeg
      exact WithTop.coe_le_coe.mp h2inf
    exact h1.trans h2
  -- automorphism equivariance of the normalized equations
  have hmg_aut : ∀ (τ : Ω ≃ₐ[K] Ω) (j : Fin (S.D - μ)) (C : Set (Fin S.D → Ω))
      (hC : C ∈ Var.components R),
      mg j ((fun y : Fin S.D → Ω => fun i => τ (y i)) '' C) =
        MvPolynomial.map (τ : Ω →+* Ω) (mg j C) := by
    intro τ j C hC
    let C' : Set (Fin S.D → Ω) := (fun y : Fin S.D → Ω => fun i => τ (y i)) '' C
    have hC' : C' ∈ Var.components R := l5b2c_aut_component S V E τ hC
    have hvanL : ∀ x ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j x) (mg j C) = 0 :=
      fun x hx => hmg_van j C hC x hx
    have hvanh : ∀ y ∈ C', MvPolynomial.eval (l5bVec hμ LΩ j y)
          (MvPolynomial.map (τ : Ω →+* Ω) (mg j C)) = 0 := by
      rintro y ⟨x, hx, rfl⟩
      have hlt : l5bVec hμ LΩ j (fun i => τ (x i)) =
          fun a => τ (l5bVec hμ LΩ j x a) := by
        rw [l5b2c_l5bVec_map hμ L j (fun i => τ (x i)),
          l5b2c_l5bVec_aut hμ τ L j x, (l5b2c_l5bVec_map hμ L j x).symm]
      rw [hlt, l5b2c_eval_map_aut τ (l5bVec hμ LΩ j x) (mg j C), hvanL x hx, map_zero]
    have hdvd1 : mg j C' ∣ MvPolynomial.map (τ : Ω →+* Ω) (mg j C) :=
      (hmg_dvd_iff j C' hC' _).mpr hvanh
    have hdvd2 : MvPolynomial.map (τ : Ω →+* Ω) (mg j C) ∣ mg j C' := by
      let q : MvPolynomial (Fin (μ + 1)) Ω :=
        MvPolynomial.map (τ.symm : Ω →+* Ω) (mg j C')
      have hq_van : ∀ x ∈ C, MvPolynomial.eval (l5bVec hμ LΩ j x) q = 0 := by
        intro x hx
        have hx' : (fun i => τ (x i)) ∈ C' := ⟨x, hx, rfl⟩
        have h0 := hmg_van j C' hC' (fun i => τ (x i)) hx'
        have hlt : l5bVec hμ LΩ j (fun i => τ (x i)) =
            fun a => τ (l5bVec hμ LΩ j x a) := by
          rw [l5b2c_l5bVec_map hμ L j (fun i => τ (x i)),
            l5b2c_l5bVec_aut hμ τ L j x, (l5b2c_l5bVec_map hμ L j x).symm]
        rw [hlt] at h0
        have hsymm := l5b2c_eval_map_aut τ.symm
          (fun a => τ (l5bVec hμ LΩ j x a)) (mg j C')
        have hfun : (fun i : Fin (μ + 1) => τ.symm (τ (l5bVec hμ LΩ j x i))) =
            l5bVec hμ LΩ j x := by funext a; simp
        rw [hfun] at hsymm
        dsimp only [q]
        rw [hsymm, h0, map_zero]
      have hdvdq : mg j C ∣ q := hmg_div j C hC q hq_van
      obtain ⟨r, hr⟩ := hdvdq
      have hmapq : MvPolynomial.map (τ : Ω →+* Ω) q = mg j C' := by
        dsimp only [q]
        rw [MvPolynomial.map_map]
        have hcomp : (τ : Ω →+* Ω).comp (τ.symm : Ω →+* Ω) = RingHom.id Ω := by
          ext a; simp
        rw [hcomp, MvPolynomial.map_id]
      refine ⟨MvPolynomial.map (τ : Ω →+* Ω) r, ?_⟩
      rw [← map_mul, ← hr, hmapq]
    have hmonic_map : mo.leadingCoeff (MvPolynomial.map (τ : Ω →+* Ω) (mg j C)) = 1 := by
      rw [l5b2c_leadingCoeff_map (τ : Ω →+* Ω) τ.injective, hmg_monic j C hC]
      exact map_one (τ : Ω →+* Ω)
    exact l5b2c_monic_assoc_eq mo (hmg_monic j C' hC') hmonic_map hdvd1 hdvd2
  -- product invariance under all K-automorphisms of Ω
  have hGj_aut : ∀ (τ : Ω ≃ₐ[K] Ω) (j : Fin (S.D - μ)),
      MvPolynomial.map (τ : Ω →+* Ω) (Gj j) = Gj j := by
    intro τ j
    have hmapS : (img j).image (fun g => MvPolynomial.map (τ : Ω →+* Ω) g) = img j := by
      ext h
      constructor
      · intro hh
        rw [Finset.mem_image] at hh
        obtain ⟨g, hgS, rfl⟩ := hh
        obtain ⟨C, hC, rfl⟩ := (himg_spec j g).mp hgS
        have hC' : (fun y : Fin S.D → Ω => fun i => τ (y i)) '' C ∈ Var.components R :=
          l5b2c_aut_component S V E τ hC
        exact (himg_spec j _).mpr ⟨_, hC', hmg_aut τ j C hC⟩
      · intro hh
        obtain ⟨C, hC, rfl⟩ := (himg_spec j h).mp hh
        let Ts : (Fin S.D → Ω) → (Fin S.D → Ω) := fun y i => τ.symm (y i)
        have hC' : Ts '' C ∈ Var.components R :=
          l5b2c_aut_component S V E τ.symm hC
        have hTT : (fun y : Fin S.D → Ω => fun i => τ (y i)) '' (Ts '' C) = C := by
          ext w
          constructor
          · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
            have hzy : (fun i => τ (τ.symm (y i))) = y := by funext i; simp
            change (fun i => τ (τ.symm (y i))) ∈ C
            rw [hzy]
            exact hy
          · intro hw
            refine ⟨Ts w, ⟨w, hw, rfl⟩, ?_⟩
            funext i; simp [Ts]
        have heq := hmg_aut τ j (Ts '' C) hC'
        rw [hTT] at heq
        refine Finset.mem_image.mpr ⟨mg j (Ts '' C), ?_, ?_⟩
        · exact (himg_spec j _).mpr ⟨_, hC', rfl⟩
        · exact heq.symm
    have hinj : Set.InjOn (fun g : MvPolynomial (Fin (μ + 1)) Ω =>
          MvPolynomial.map (τ : Ω →+* Ω) g) (img j : Set _) := by
      intro a _ b _ hab
      exact MvPolynomial.map_injective (f := (τ : Ω →+* Ω)) τ.injective hab
    dsimp only [Gj]
    rw [map_prod]
    change (∏ g ∈ img j, MvPolynomial.map (τ : Ω →+* Ω) g) = ∏ g ∈ img j, g
    have hprod := Finset.prod_image (f := fun x : MvPolynomial (Fin (μ + 1)) Ω => x) hinj
    rw [← hprod, hmapS]
  have hGj_coeff_fix : ∀ (j : Fin (S.D - μ)) (τ : Ω ≃ₐ[K] Ω)
      (α : Fin (μ + 1) →₀ ℕ),
      τ ((Gj j).coeff α) = (Gj j).coeff α := by
    intro j τ α
    have h := congrArg (fun q : MvPolynomial (Fin (μ + 1)) Ω => q.coeff α) (hGj_aut τ j)
    rw [MvPolynomial.coeff_map] at h
    exact h
  -- uniform p-power exponent for the coefficients of all Gj
  have hpowT : ∀ t : Fin (S.D - μ) × (Fin (μ + 1) →₀ ℕ),
      ∃ k : ℕ, ∃ a : K,
        ((Gj t.1).coeff t.2) ^ (p ^ k) = algebraMap K Ω a := by
    intro t
    have h := l5b2c_perfect_closure_pow S V ((Gj t.1).coeff t.2)
      (fun τ => hGj_coeff_fix t.1 τ t.2)
    simpa [p] using h
  let T : Finset (Fin (S.D - μ) × (Fin (μ + 1) →₀ ℕ)) :=
    Finset.univ.biUnion fun j =>
      (Gj j).support.image (fun α => (j, α))
  let kv : Fin (S.D - μ) × (Fin (μ + 1) →₀ ℕ) → ℕ :=
    fun t => Nat.find (hpowT t)
  have hkv_spec : ∀ t, ∃ a : K,
      ((Gj t.1).coeff t.2) ^ (p ^ kv t) = algebraMap K Ω a := fun t =>
    Nat.find_spec (hpowT t)
  let av : Fin (S.D - μ) × (Fin (μ + 1) →₀ ℕ) → K :=
    fun t => Classical.choose (hkv_spec t)
  have hav_spec : ∀ t,
      ((Gj t.1).coeff t.2) ^ (p ^ kv t) = algebraMap K Ω (av t) := fun t =>
    Classical.choose_spec (hkv_spec t)
  let Kmax : ℕ := T.sup kv
  have hsuppT : ∀ (j : Fin (S.D - μ)) (β), β ∈ (Gj j).support → (j, β) ∈ T := by
    intro j β hβ
    dsimp only [T]
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    exact ⟨β, hβ, rfl⟩
  have hb_spec : ∀ (j : Fin (S.D - μ)) (β), β ∈ (Gj j).support →
      ∃ b : K, algebraMap K Ω b = (Gj j).coeff β ^ (p ^ Kmax) := by
    intro j β hβ
    have hmemT := hsuppT j β hβ
    have hle : kv (j, β) ≤ Kmax := Finset.le_sup (f := kv) hmemT
    refine ⟨av (j, β) ^ (p ^ (Kmax - kv (j, β))), ?_⟩
    calc algebraMap K Ω (av (j, β) ^ (p ^ (Kmax - kv (j, β))))
        = (algebraMap K Ω (av (j, β))) ^ (p ^ (Kmax - kv (j, β))) := by rw [map_pow]
      _ = ((Gj j).coeff β ^ (p ^ kv (j, β))) ^ (p ^ (Kmax - kv (j, β))) := by
            rw [hav_spec (j, β)]
      _ = (Gj j).coeff β ^ (p ^ Kmax) := by
            rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  let bcoef : (j : Fin (S.D - μ)) → (Fin (μ + 1) →₀ ℕ) → K :=
    fun j β => if hβ : β ∈ (Gj j).support then
      Classical.choose (hb_spec j β hβ) else 0
  have hbcoef_spec : ∀ j β (hβ : β ∈ (Gj j).support),
      algebraMap K Ω (bcoef j β) = (Gj j).coeff β ^ (p ^ Kmax) := by
    intro j β hβ
    dsimp only [bcoef]
    rw [dif_pos hβ]
    exact Classical.choose_spec (hb_spec j β hβ)
  let Hj : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) K :=
    fun j => ∑ β ∈ (Gj j).support,
      MvPolynomial.monomial (p ^ Kmax • β) (bcoef j β)
  have hHj_map : ∀ j, MvPolynomial.map (algebraMap K Ω) (Hj j) =
      (Gj j) ^ (p ^ Kmax) := by
    intro j
    dsimp only [Hj]
    rw [l5b2c_map_sum_monomial (Gj j).support (fun β => p ^ Kmax • β) (bcoef j)]
    rw [l5b2c_pow_eq_sum_monomial p Kmax (Gj j)]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hbcoef_spec j β hβ]
  have hHj_deg : ∀ j, (Hj j).totalDegree ≤ (p ^ Kmax) * H := by
    intro j
    dsimp only [Hj]
    have hbound : ∀ β ∈ (Gj j).support,
        (MvPolynomial.monomial (p ^ Kmax • β) (bcoef j β)).totalDegree ≤
          (p ^ Kmax) * H := by
      intro β hβ
      have hbne : bcoef j β ≠ 0 := by
        intro h0
        have hmap0 : algebraMap K Ω (bcoef j β) = 0 := by rw [h0, map_zero]
        rw [hbcoef_spec j β hβ] at hmap0
        exact pow_ne_zero _ (MvPolynomial.mem_support_iff.mp hβ) hmap0
      rw [MvPolynomial.totalDegree_monomial (p ^ Kmax • β) hbne]
      have hsum : ((p ^ Kmax) • β).sum (fun _ e => e) =
          (p ^ Kmax) * β.sum (fun _ e => e) := by
        rw [Finsupp.sum_smul_index (fun _ => rfl)]
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      rw [hsum]
      exact Nat.mul_le_mul_left _ ((MvPolynomial.le_totalDegree hβ).trans (hGj_deg_le_H j))
    exact MvPolynomial.totalDegree_finsetSum_le hbound
  have hHj_van : ∀ j, ∀ y ∈ R,
      MvPolynomial.eval (l5bVec hμ L j y)
        (MvPolynomial.map (algebraMap K Ω) (Hj j)) = 0 := by
    intro j y hy
    rw [← l5b2c_l5bVec_map hμ L j y, hHj_map j]
    have hevalG : MvPolynomial.eval (l5bVec hμ LΩ j y) (Gj j) = 0 := by
      obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp (hRunion ▸ hy)
      dsimp only [Gj]
      rw [map_prod]
      have hmem : mg j C ∈ img j := (himg_spec j (mg j C)).mpr ⟨C, hC, rfl⟩
      exact Finset.prod_eq_zero hmem (hmg_van j C hC y hyC)
    rw [map_pow, hevalG, zero_pow (pow_ne_zero Kmax (Fact.out : p.Prime).ne_zero)]
  -- a common point where all image equations are smooth
  let C0 : Set (Fin S.D → Ω) := Classical.choose hcompsNe
  have hC0 : C0 ∈ Var.components R := (hmemcomps C0).mp (Classical.choose_spec hcompsNe)
  let g0 : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) Ω := fun j => mg j C0
  have hg0_mem : ∀ j, g0 j ∈ img j := fun j =>
    (himg_spec j (mg j C0)).mpr ⟨C0, hC0, rfl⟩
  have hIprime : (vanishingIdeal Ω C0).IsPrime := hC0.2.1.2.2
  have hder_not_mem : ∀ j, l5bComp hμ LΩ j (MvPolynomial.pderiv (l5bLast μ) (g0 j)) ∉
      vanishingIdeal Ω C0 := by
    intro j hmem
    obtain ⟨y, hyC0, hder⟩ := hmg_deriv j C0 hC0
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hyC0
    rw [MvPolynomial.aeval_eq_eval, l5b2c_eval_comp_same hμ LΩ j _ y] at h0
    exact hder h0
  have hother_not_mem : ∀ j g, g ∈ (img j).erase (g0 j) →
      l5bComp hμ LΩ j g ∉ vanishingIdeal Ω C0 := by
    intro j g hg hmem
    have hgS : g ∈ img j := Finset.mem_of_mem_erase hg
    have hgne : g ≠ g0 j := Finset.ne_of_mem_erase hg
    have hg_van : ∀ y ∈ C0, MvPolynomial.eval (l5bVec hμ LΩ j y) g = 0 := by
      intro y hy
      have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hy
      rwa [MvPolynomial.aeval_eq_eval, l5b2c_eval_comp_same hμ LΩ j g y] at h0
    have hdvd : g0 j ∣ g := hmg_div j C0 hC0 g hg_van
    obtain ⟨C, hC, rfl⟩ := (himg_spec j g).mp hgS
    have hdvd' : mg j C0 ∣ mg j C := hdvd
    have hassoc : Associated (mg j C0) (mg j C) :=
      (hmg_prime j C0 hC0).irreducible.associated_of_dvd
        (hmg_prime j C hC).irreducible hdvd'
    have heq : mg j C0 = mg j C :=
      l5b2c_monic_assoc_eq mo (hmg_monic j C0 hC0) (hmg_monic j C hC)
        hassoc.dvd hassoc.symm.dvd
    exact hgne (heq.symm)
  have hinner_not_mem : ∀ j,
      (l5bComp hμ LΩ j (MvPolynomial.pderiv (l5bLast μ) (g0 j)) *
        ∏ g ∈ (img j).erase (g0 j), l5bComp hμ LΩ j g) ∉ vanishingIdeal Ω C0 := by
    intro j hmem
    rcases hIprime.mem_or_mem' hmem with hd | hp
    · exact hder_not_mem j hd
    · exact l5b2c_prod_not_mem_prime hIprime ((img j).erase (g0 j))
        (fun g => l5bComp hμ LΩ j g) (fun g hg => hother_not_mem j g hg) hp
  let inner : Fin (S.D - μ) → MvPolynomial (Fin S.D) Ω := fun j =>
    l5bComp hμ LΩ j (MvPolynomial.pderiv (l5bLast μ) (g0 j)) *
      ∏ g ∈ (img j).erase (g0 j), l5bComp hμ LΩ j g
  let Ppull : MvPolynomial (Fin S.D) Ω := ∏ j, inner j
  have hPpull_not_mem : Ppull ∉ vanishingIdeal Ω C0 := by
    intro hmem
    have h := l5b2c_prod_not_mem_prime hIprime (Finset.univ : Finset (Fin (S.D - μ)))
      inner (fun j _ => hinner_not_mem j)
    exact h (by simpa [Ppull] using hmem)
  have hexY : ∃ Y ∈ C0, MvPolynomial.aeval (R := Ω) Y Ppull ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hPpull_not_mem ((MvPolynomial.mem_vanishingIdeal_iff).mpr hno)
  obtain ⟨Y, hYC0, hYP⟩ := hexY
  have hYR : Y ∈ R := hC0.1 hYC0
  have hinner_eval_ne : ∀ j, MvPolynomial.eval Y (inner j) ≠ 0 := by
    intro j h0
    apply hYP
    dsimp only [Ppull]
    rw [MvPolynomial.aeval_eq_eval, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      dsimp only [inner] at h0
      exact h0)
  have hYder : ∀ j,
      MvPolynomial.eval (l5bVec hμ L j Y)
        (MvPolynomial.pderiv (l5bLast μ) (Gj j)) ≠ 0 := by
    intro j
    let z : Fin (μ + 1) → Ω := l5bVec hμ LΩ j Y
    have hzL : l5bVec hμ L j Y = z := by
      dsimp only [z]
      exact (l5b2c_l5bVec_map hμ L j Y).symm
    rw [hzL]
    have hmul : MvPolynomial.eval Y (inner j) =
        MvPolynomial.eval Y (l5bComp hμ LΩ j (MvPolynomial.pderiv (l5bLast μ) (g0 j))) *
          ∏ g ∈ (img j).erase (g0 j), MvPolynomial.eval Y (l5bComp hμ LΩ j g) := by
      dsimp only [inner]
      rw [map_mul, map_prod]
    have hderY : MvPolynomial.eval z
        (MvPolynomial.pderiv (l5bLast μ) (g0 j)) ≠ 0 := by
      have hm := hinner_eval_ne j
      rw [hmul] at hm
      have h1 := (mul_ne_zero_iff.mp hm).1
      rwa [l5b2c_eval_comp_same hμ LΩ j _ Y] at h1
    have hotherY : ∀ g ∈ (img j).erase (g0 j),
        MvPolynomial.eval z g ≠ 0 := by
      intro g hg
      have hm := hinner_eval_ne j
      rw [hmul] at hm
      have h2 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hm).2) g hg
      rwa [l5b2c_eval_comp_same hμ LΩ j g Y] at h2
    have hsum_eval : MvPolynomial.eval z (MvPolynomial.pderiv (l5bLast μ) (Gj j)) =
        ∑ g ∈ img j, MvPolynomial.eval z (MvPolynomial.pderiv (l5bLast μ) g) *
          ∏ h ∈ (img j).erase g, MvPolynomial.eval z h := by
      dsimp only [Gj]
      change MvPolynomial.eval z (MvPolynomial.pderiv (l5bLast μ)
        (∏ a ∈ img j, (fun x : MvPolynomial (Fin (μ + 1)) Ω => x) a)) =
        ∑ g ∈ img j, MvPolynomial.eval z (MvPolynomial.pderiv (l5bLast μ) g) *
          ∏ h ∈ (img j).erase g, MvPolynomial.eval z h
      rw [l5b2c_pderiv_prod (img j) (fun x : MvPolynomial (Fin (μ + 1)) Ω => x)
        (l5bLast μ)]
      rw [MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_prod]
    rw [hsum_eval]
    have hsingle := Finset.sum_eq_single (s := img j)
      (f := fun g => MvPolynomial.eval z (MvPolynomial.pderiv (l5bLast μ) g) *
        ∏ h ∈ (img j).erase g, MvPolynomial.eval z h) (g0 j)
      (fun g hg hgne => by
        have hmem0 : g0 j ∈ (img j).erase g :=
          Finset.mem_erase.mpr ⟨fun h => hgne h.symm, hg0_mem j⟩
        have hprod0 : (∏ h ∈ (img j).erase g, MvPolynomial.eval z h) = 0 :=
          Finset.prod_eq_zero hmem0 (by simpa [z, g0] using hmg_van j C0 hC0 Y hYC0)
        rw [hprod0, mul_zero])
      (fun hnot => absurd (hg0_mem j) hnot)
    rw [hsingle]
    refine mul_ne_zero hderY ?_
    rw [Finset.prod_ne_zero_iff]
    intro g hg
    exact hotherY g hg
  have hpexp_pos : 0 < p ^ Kmax := pow_pos hp_pos Kmax
  have hpowy : ∃ k : ℕ, p ^ Kmax = ringChar 𝔽 ^ k := ⟨Kmax, rfl⟩
  have hpexp_le : p ^ Kmax ≤ H := by
    have hGj_eq : ∀ j, l5b2cG S V E μ hμ L hsep j = Gj j := fun j => rfl
    have hExp_def : ∀ j, l5b2cExp S V (Gj j) =
        (Gj j).support.sup (fun β => Nat.find (hpowT (j, β))) := by
      intro j
      have hcond : ∀ β ∈ (Gj j).support, ∃ k : ℕ, ∃ a : K,
          (Gj j).coeff β ^ (ringChar 𝔽 ^ k) = algebraMap K Ω a := by
        intro β hβ
        exact hpowT (j, β)
      have hunfold : l5b2cExp S V (Gj j) =
          (Gj j).support.sup (fun β =>
            if hβ : β ∈ (Gj j).support then Nat.find (hcond β hβ) else 0) := by
        dsimp only [l5b2cExp]
        rw [dif_pos hcond]
      rw [hunfold]
      refine Finset.sup_congr rfl fun β hβ => ?_
      rw [dif_pos hβ]
    have hKmax_eq : Kmax = (Finset.univ : Finset (Fin (S.D - μ))).sup
        (fun j : Fin (S.D - μ) => l5b2cExp S V (Gj j)) := by
      have hT : T.sup kv = (Finset.univ : Finset (Fin (S.D - μ))).sup
          (fun j : Fin (S.D - μ) =>
            (Gj j).support.sup (fun β => Nat.find (hpowT (j, β)))) := by
        apply le_antisymm
        · apply Finset.sup_le
          intro t ht
          dsimp only [T] at ht
          rw [Finset.mem_biUnion] at ht
          obtain ⟨j, -, ht⟩ := ht
          rw [Finset.mem_image] at ht
          obtain ⟨β, hβ, rfl⟩ := ht
          have h1 : kv (j, β) ≤ (Gj j).support.sup (fun β => Nat.find (hpowT (j, β))) := by
            dsimp only [kv]
            exact Finset.le_sup (f := fun β => Nat.find (hpowT (j, β))) hβ
          exact h1.trans (Finset.le_sup
            (f := fun j => (Gj j).support.sup (fun β => Nat.find (hpowT (j, β))))
            (Finset.mem_univ j))
        · apply Finset.sup_le
          intro j _
          apply Finset.sup_le
          intro β hβ
          exact Finset.le_sup (f := kv) (hsuppT j β hβ)
      rw [show Kmax = T.sup kv from rfl, hT]
      refine Finset.sup_congr rfl fun j _ => ?_
      exact (hExp_def j).symm
    rw [hKmax_eq]
    have hfun : (fun j : Fin (S.D - μ) => l5b2cExp S V (Gj j)) =
        (fun j => l5b2cExp S V (l5b2cG S V E μ hμ L hsep j)) := by
      funext j
      rw [hGj_eq j]
    rw [hfun]
    simpa [p] using l5b2c_pexp_le S hV hW hsub hdom hdim hμ hμlt hH hcore hJH
      hEvan hEdeg hWzero hRne hRdim hRdeg L hsep
  refine ⟨p ^ Kmax, Hj, Gj, hpexp_pos, hpowy, hpexp_le, hHj_deg, hHj_map, hHj_van,
    Y, hYR, hYder⟩

/-- L5-b1 (separating linear forms and image hypersurfaces). Over `F = 𝔽(V)(t,z)` there are
invertible linear coordinates `L` on `𝔸^D` and a point `Y ∈ R` such that, for each of the
`c = D - μ` complementary coordinates, the image hypersurface equation `Hj j` in
`(ℓ_1,…,ℓ_μ,ℓ_j)` has degree `≤ H`, vanishes on `R`, and is a `p^e`-th power over `Ω` of a
polynomial `G j` whose partial derivative in the last variable is nonzero at `ℓ(Y)`. -/
theorem l5b_generic_forms (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (hRne : (l5bGen S V E).Nonempty)
    (hRdim : ∀ C ∈ Var.components (l5bGen S V E), Var.dim C = (μ : WithBot ℕ∞))
    (hRdeg : Var.deg (l5bGen S V E) ≤ (H : ℕ∞)) :
    ∃ (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
      (Y : Fin S.D → l5bOmega S V) (pexp : ℕ)
      (Hj : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bField S V))
      (G : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bOmega S V)),
      Matrix.det L ≠ 0 ∧ Y ∈ l5bGen S V E ∧
      0 < pexp ∧ (∃ k : ℕ, pexp = ringChar 𝔽 ^ k) ∧ pexp ≤ H ∧
      (∀ j, (Hj j).totalDegree ≤ pexp * H) ∧
      (∀ j, MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j) =
        (G j) ^ pexp) ∧
      (∀ j, ∀ y ∈ l5bGen S V E,
        MvPolynomial.eval (l5bVec hμ L j y)
          (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j)) = 0) ∧
      (∀ j, MvPolynomial.eval (l5bVec hμ L j Y)
          (MvPolynomial.pderiv (l5bLast μ) (G j)) ≠ 0) := by
  classical
  obtain ⟨B, hB0, hgood⟩ := l5b2_bad_locus S hV hW hsub hdom hdim hμ hμlt hH hcore hJH
    hEvan hEdeg hWzero hRne hRdim hRdeg
  obtain ⟨L, hL⟩ := l5b2_rational_point S V B hB0
  have hsep := hgood (L.map (algebraMap (l5bField S V) (l5bOmega S V))) hL
  obtain ⟨pexp, Hj, G, hpos, hpowy, hple, hdeg, hmap, hvan, Y, hYR, hYder⟩ :=
    l5b2_descent S hV hW hsub hdom hdim hμ hμlt hH hcore hJH hEvan hEdeg hWzero
      hRne hRdim hRdeg L hsep
  have hdetL : Matrix.det L ≠ 0 := by
    intro h0
    have hmapdet := RingHom.map_det
      (algebraMap (l5bField S V) (l5bOmega S V)) L
    rw [RingHom.mapMatrix_apply] at hmapdet
    apply hsep.1
    rw [← hmapdet, h0, map_zero]
  exact ⟨L, Y, pexp, Hj, G, hdetL, hYR, hpos, hpowy, hple, hdeg, hmap, hvan, hYder⟩

/-- L5-b2 (p-power descent and full Jacobian rank). Raising the coefficients of the `p^e`-th
roots `G j` (pulled back to the original `Z`-coordinates) to the `J`-th power gives polynomials
`Q j ∈ F[Z]` of degree `≤ H` with `Q j(Y^{[J]}) = 0` on `R` whose Jacobian in the original
`Z`-coordinates has rank `c` at `Y^{[J]}`. -/
private lemma l5b_expand_coeff_smul {K : Type*} [CommSemiring K] {σ : Type*} [DecidableEq σ]
    (p : ℕ) (hp : 0 < p) (P : MvPolynomial σ K) (μ : σ →₀ ℕ) :
    (MvPolynomial.expand p P).coeff (p • μ) = P.coeff μ := by
  classical
  have hexp : MvPolynomial.expand p P =
      ∑ ν ∈ P.support, MvPolynomial.monomial (p • ν) (P.coeff ν) := by
    conv_lhs => rw [P.as_sum]
    change (MvPolynomial.expand p).toRingHom
      (∑ ν ∈ P.support, MvPolynomial.monomial ν (P.coeff ν)) = _
    rw [l5b_ringHom_sum (MvPolynomial.expand p).toRingHom P.support
      (fun ν => MvPolynomial.monomial ν (P.coeff ν))]
    refine Finset.sum_congr rfl fun ν _ => ?_
    change MvPolynomial.expand p (MvPolynomial.monomial ν (P.coeff ν)) = _
    rw [MvPolynomial.expand_monomial]
  rw [hexp, MvPolynomial.coeff_sum]
  by_cases hpμ : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro ν hν hνμ
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      apply hνμ
      ext k
      have hk := congrArg (fun f : σ →₀ ℕ => f k) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at hk
      exact Nat.mul_left_cancel hp hk
    · intro h; exact absurd hpμ h
  · rw [Finsupp.notMem_support_iff.mp hpμ]
    refine Finset.sum_eq_zero fun ν hν => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    apply hpμ
    have hνμ : ν = μ := by
      ext k
      have hk := congrArg (fun f : σ →₀ ℕ => f k) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at hk
      exact Nat.mul_left_cancel hp hk
    simpa [hνμ] using hν

private lemma l5b_eval_map_frob {K : Type*} [CommSemiring K] {σ : Type*} (J : ℕ)
    (σJ : K →+* K) (hσJ : ∀ a, σJ a = a ^ J)
    (P : MvPolynomial σ K) (y : σ → K) :
    MvPolynomial.eval (fun i => y i ^ J) (MvPolynomial.map σJ P) =
      σJ (MvPolynomial.eval y P) := by
  let lhs : MvPolynomial σ K →+* K :=
    (MvPolynomial.eval (fun i => y i ^ J)).comp (MvPolynomial.map σJ)
  let rhs : MvPolynomial σ K →+* K := σJ.comp (MvPolynomial.eval y)
  have h : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhs, rhs, hσJ]
    · intro i
      simp [lhs, rhs, hσJ]
  exact DFunLike.congr_fun h P

private lemma l5b_pderiv_linPoly {K : Type*} [CommSemiring K] {D : ℕ}
    (L : Matrix (Fin D) (Fin D) K) (i k : Fin D) :
    MvPolynomial.pderiv k (l5bLinPoly L i) = MvPolynomial.C (L i k) := by
  classical
  change MvPolynomial.pderiv k
    (∑ t : Fin D, MvPolynomial.C (L i t) * MvPolynomial.X t) = _
  change ((MvPolynomial.pderiv k).toLinearMap)
    (∑ t ∈ Finset.univ, MvPolynomial.C (L i t) * MvPolynomial.X t) = _
  rw [l5b_linearMap_sum (MvPolynomial.pderiv k).toLinearMap Finset.univ
    (fun t : Fin D => MvPolynomial.C (L i t) * MvPolynomial.X t)]
  rw [Finset.sum_eq_single k]
  · change MvPolynomial.pderiv k (MvPolynomial.C (L i k) * MvPolynomial.X k) = _
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
  · intro t _ htk
    change MvPolynomial.pderiv k (MvPolynomial.C (L i t) * MvPolynomial.X t) = 0
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne]
    · simp
    · exact htk
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem l5b_equations (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (L : Matrix (Fin S.D) (Fin S.D) (l5bField S V))
    (Y : Fin S.D → l5bOmega S V) (pexp : ℕ)
    (Hj : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bField S V))
    (G : Fin (S.D - μ) → MvPolynomial (Fin (μ + 1)) (l5bOmega S V))
    (hL : Matrix.det L ≠ 0) (hYmem : Y ∈ l5bGen S V E)
    (hpexp_pos : 0 < pexp) (hpexp_pow : ∃ k : ℕ, pexp = ringChar 𝔽 ^ k)
    (hpexp_le : pexp ≤ H)
    (hHjdeg : ∀ j, (Hj j).totalDegree ≤ pexp * H)
    (hHjmap : ∀ j, MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j) =
      (G j) ^ pexp)
    (hHjvan : ∀ j, ∀ y ∈ l5bGen S V E,
      MvPolynomial.eval (l5bVec hμ L j y)
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j)) = 0)
    (hGderiv : ∀ j, MvPolynomial.eval (l5bVec hμ L j Y)
      (MvPolynomial.pderiv (l5bLast μ) (G j)) ≠ 0) :
    ∃ Q : Fin (S.D - μ) → MvPolynomial (Fin S.D) (l5bField S V),
      (∀ j, (Q j).totalDegree ≤ H) ∧
      (∀ j, ∀ y ∈ l5bGen S V E,
        MvPolynomial.eval (fun i => (y i) ^ J) (l5bToOmega S V (Q j)) = 0) ∧
      ∃ cols : Fin (S.D - μ) ↪ Fin S.D,
        Matrix.det (fun a b =>
          MvPolynomial.eval (fun i => (Y i) ^ J)
            (MvPolynomial.pderiv (cols b) (l5bToOmega S V (Q a)))) ≠ 0 := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let mapΩ := l5bToOmega S V
  let p := ringChar 𝔽
  haveI hFactp : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  have hp2 : 2 ≤ p := hFactp.out.two_le
  haveI hCharF : CharP 𝔽 p := inferInstance
  haveI hCharK : CharP K p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K) p).mp inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K Ω) p).mp hCharK
  obtain ⟨e, hepow⟩ := hpexp_pow
  obtain ⟨k, hJpow⟩ := hcore.powJ
  have hJpow' : J = p ^ k := by simpa [p] using hJpow
  have hpexp_eq : pexp = p ^ e := by simpa [p] using hepow
  have hp1 : 1 < p := by omega
  have hleJ : pexp ≤ J := hpexp_le.trans hJH
  have he_le_k : e ≤ k := by
    by_contra hnot
    have hklt : k < e := by omega
    have h1 : p ^ k < p ^ (k + 1) := by
      rw [pow_succ]
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      nlinarith
    have h2 : p ^ (k + 1) ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : p ^ e ≤ p ^ k := by
      have h := hleJ
      rw [hpexp_eq, hJpow'] at h
      exact h
    omega
  let r : ℕ := p ^ (k - e)
  have hJ_split : J = pexp * r := by
    rw [hJpow', hpexp_eq]
    dsimp [r]
    rw [← pow_add]
    congr 1
    omega
  let σe : Ω →+* Ω := (iterateFrobeniusEquiv Ω p e).toRingHom
  have hσe : ∀ a : Ω, σe a = a ^ pexp := by
    intro a
    change (iterateFrobeniusEquiv Ω p e) a = a ^ pexp
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hpexp_eq]
  let σe_inv : Ω →+* Ω := (iterateFrobeniusEquiv Ω p e).symm.toRingHom
  have hσe_inv : ∀ a : Ω, (σe_inv a) ^ pexp = a := by
    intro a
    have hh := (iterateFrobeniusEquiv Ω p e).apply_symm_apply a
    change (iterateFrobeniusEquiv Ω p e) ((iterateFrobeniusEquiv Ω p e).symm a) = a at hh
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hpexp_eq] at hh
    exact hh
  have hmap_inv : ∀ Q : MvPolynomial (Fin S.D) Ω,
      MvPolynomial.map σe_inv (MvPolynomial.map σe Q) = Q := by
    intro Q
    apply MvPolynomial.ext
    intro μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    change (iterateFrobeniusEquiv Ω p e).symm
      ((iterateFrobeniusEquiv Ω p e) (Q.coeff μ)) = Q.coeff μ
    exact (iterateFrobeniusEquiv Ω p e).symm_apply_apply _
  let LΩ : Matrix (Fin S.D) (Fin S.D) Ω := L.map (algebraMap K Ω)
  have hLΩ : Matrix.det LΩ ≠ 0 := by
    intro h0
    apply hL
    have hmap : algebraMap K Ω (Matrix.det L) = 0 := by
      have hdet := RingHom.map_det (algebraMap K Ω) L
      dsimp [LΩ] at h0
      rw [hdet]
      exact h0
    have h0' : algebraMap K Ω (Matrix.det L) = algebraMap K Ω 0 := by simpa using hmap
    exact (RingHom.injective (algebraMap K Ω)) h0'
  let c := S.D - μ
  let gfun : Fin c → MvPolynomial (Fin S.D) Ω :=
    fun j => l5bComp hμ LΩ j (G j)
  let hcompK : Fin c → MvPolynomial (Fin S.D) K :=
    fun j => l5bComp hμ L j (Hj j)
  have hcomp_map : ∀ j, mapΩ (hcompK j) = (gfun j) ^ pexp := by
    intro j
    dsimp [mapΩ, l5bToOmega, hcompK, gfun, LΩ]
    rw [l5b_map_comp]
    rw [hHjmap j, l5b_comp_pow]
  have hLinDeg : ∀ i : Fin S.D, (l5bLinPoly L i).totalDegree ≤ 1 := by
    intro i
    dsimp [l5bLinPoly]
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    simp
  have hcompdegK : ∀ j, (hcompK j).totalDegree ≤ pexp * H := by
    intro j
    dsimp [hcompK, l5bComp]
    let lin : Fin (μ + 1) → MvPolynomial (Fin S.D) K :=
      Fin.append (fun a : Fin μ => l5bLinPoly L (l5bII hμ a))
        (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j))
    have hlin : ∀ a : Fin (μ + 1), (lin a).totalDegree ≤ 1 := by
      intro a
      refine Fin.addCases (fun b => ?_) (fun d => ?_) a
      · simp only [lin, Fin.append_left]
        exact hLinDeg _
      · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
        simp only [lin, Fin.append_right]
        exact hLinDeg _
    exact (Var.totalDegree_aeval_le_one lin hlin (Hj j)).trans (hHjdeg j)
  have hpowdeg : ∀ j, ((gfun j) ^ pexp).totalDegree ≤ pexp * H := by
    intro j
    rw [← hcomp_map j]
    dsimp [mapΩ, l5bToOmega]
    exact (l5a1e_totalDegree_map_le (algebraMap K Ω) (hcompK j)).trans (hcompdegK j)
  let σJ : Ω →+* Ω := (iterateFrobeniusEquiv Ω p k).toRingHom
  have hσJ : ∀ a : Ω, σJ a = a ^ J := by
    intro a
    change (iterateFrobeniusEquiv Ω p k) a = a ^ J
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hJpow']
  have hpow_expand : ∀ j, (gfun j) ^ pexp =
      MvPolynomial.expand pexp (MvPolynomial.map σe (gfun j)) := by
    intro j
    have hσe_inv' : ∀ a : Ω, (σe_inv a) ^ (p ^ e) = a := by
      intro a
      rw [← hpexp_eq]
      exact hσe_inv a
    have h := l5a1e_map_pow_frobenius p e σe_inv hσe_inv'
      (MvPolynomial.map σe (gfun j))
    rw [hmap_inv (gfun j)] at h
    have h1 : (gfun j) ^ pexp =
        MvPolynomial.aeval (R := Ω)
          (fun i : Fin S.D => (MvPolynomial.X i : MvPolynomial (Fin S.D) Ω) ^ pexp)
          (MvPolynomial.map σe (gfun j)) := by
      have h' : (gfun j) ^ (p ^ e) =
          MvPolynomial.aeval (R := Ω)
            (fun i : Fin S.D => (MvPolynomial.X i : MvPolynomial (Fin S.D) Ω) ^ (p ^ e))
            (MvPolynomial.map σe (gfun j)) := h
      rw [hpexp_eq]
      exact h'
    have haev : MvPolynomial.aeval (R := Ω)
        (fun i : Fin S.D => (MvPolynomial.X i : MvPolynomial (Fin S.D) Ω) ^ pexp) =
        MvPolynomial.expand pexp := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [MvPolynomial.expand_X]
    rw [haev] at h1
    exact h1
  have hcoeff_expand : ∀ (j : Fin c) (ν : Fin S.D →₀ ℕ),
      (gfun j).coeff ν ^ pexp =
        algebraMap K Ω ((hcompK j).coeff (pexp • ν)) := by
    intro j ν
    calc (gfun j).coeff ν ^ pexp
        = (MvPolynomial.map σe (gfun j)).coeff ν := by
          rw [MvPolynomial.coeff_map, hσe]
      _ = (MvPolynomial.expand pexp (MvPolynomial.map σe (gfun j))).coeff (pexp • ν) :=
          (l5b_expand_coeff_smul pexp hpexp_pos _ ν).symm
      _ = ((gfun j) ^ pexp).coeff (pexp • ν) := by rw [← hpow_expand j]
      _ = (mapΩ (hcompK j)).coeff (pexp • ν) := by rw [← hcomp_map j]
      _ = algebraMap K Ω ((hcompK j).coeff (pexp • ν)) := by
          dsimp [mapΩ, l5bToOmega]
          rw [MvPolynomial.coeff_map]
  have hcoeff_range : ∀ (j : Fin c) (ν : Fin S.D →₀ ℕ), ∃ a : K,
      algebraMap K Ω a = (MvPolynomial.map σJ (gfun j)).coeff ν := by
    intro j ν
    refine ⟨(hcompK j).coeff (pexp • ν) ^ r, ?_⟩
    calc algebraMap K Ω ((hcompK j).coeff (pexp • ν) ^ r)
        = (algebraMap K Ω ((hcompK j).coeff (pexp • ν))) ^ r := by rw [map_pow]
      _ = ((gfun j).coeff ν ^ pexp) ^ r := by rw [← hcoeff_expand j ν]
      _ = (gfun j).coeff ν ^ J := by
          rw [← pow_mul]
          congr 1
          exact hJ_split.symm
      _ = σJ ((gfun j).coeff ν) := (hσJ ((gfun j).coeff ν)).symm
      _ = (MvPolynomial.map σJ (gfun j)).coeff ν := by rw [MvPolynomial.coeff_map]
  let Q : Fin c → MvPolynomial (Fin S.D) K := fun j =>
    ∑ ν ∈ (MvPolynomial.map σJ (gfun j)).support,
      MvPolynomial.monomial ν (Classical.choose (hcoeff_range j ν))
  have hQmapΩ : ∀ j, mapΩ (Q j) = MvPolynomial.map σJ (gfun j) := by
    intro j
    dsimp [Q]
    dsimp [mapΩ, l5bToOmega]
    rw [l5b_ringHom_sum (MvPolynomial.map (algebraMap K Ω))
      (MvPolynomial.map σJ (gfun j)).support
      (fun ν => MvPolynomial.monomial ν (Classical.choose (hcoeff_range j ν)))]
    apply MvPolynomial.ext
    intro μ
    rw [MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ (MvPolynomial.map σJ (gfun j)).support
    · rw [Finset.sum_eq_single μ]
      · rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
        exact Classical.choose_spec (hcoeff_range j μ)
      · intro ν hν hνμ
        rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg]
        intro h; exact hνμ h
      · intro h; exact absurd hμ h
    · rw [Finsupp.notMem_support_iff.mp hμ, Finset.sum_eq_zero]
      intro ν hν
      rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg]
      intro hνμ
      exact hμ (hνμ ▸ hν)
  have hQdeg : ∀ j, (Q j).totalDegree ≤ H := by
    intro j
    dsimp [Q]
    refine MvPolynomial.totalDegree_finsetSum_le fun ν hν => ?_
    refine (MvPolynomial.totalDegree_monomial_le ν _).trans ?_
    have hνc : (MvPolynomial.map σJ (gfun j)).coeff ν ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hν
    rw [MvPolynomial.coeff_map] at hνc
    have hgc : (gfun j).coeff ν ≠ 0 := by
      intro h0; apply hνc; rw [h0, map_zero]
    have hch : (hcompK j).coeff (pexp • ν) ≠ 0 := by
      intro h0
      apply hgc
      have hpow0 : (gfun j).coeff ν ^ pexp = 0 := by
        rw [hcoeff_expand j ν, h0, map_zero]
      exact (pow_eq_zero_iff (Nat.ne_of_gt hpexp_pos)).mp hpow0
    have hmem : (pexp • ν) ∈ (hcompK j).support :=
      MvPolynomial.mem_support_iff.mpr hch
    have hdegmem : ((pexp • ν).sum fun _ e => e) ≤ pexp * H :=
      (MvPolynomial.le_totalDegree hmem).trans (hcompdegK j)
    have hsum_smul : ((pexp • ν).sum fun _ e => e) =
        pexp * (ν.sum fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (by intro; rfl),
        Finsupp.sum_fintype _ _ (by intro; rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Finsupp.smul_apply, smul_eq_mul]
    rw [hsum_smul] at hdegmem
    exact Nat.le_of_mul_le_mul_left hdegmem hpexp_pos
  have hQvan : ∀ (j : Fin c) (y : Fin S.D → Ω), y ∈ l5bGen S V E →
      MvPolynomial.eval (fun i => y i ^ J) (mapΩ (Q j)) = 0 := by
    intro j y hy
    rw [hQmapΩ j]
    rw [l5b_eval_map_frob J σJ hσJ (gfun j) y]
    have hcompEval : MvPolynomial.aeval (R := Ω) y (gfun j) = 0 := by
      have hh := hHjvan j y hy
      have hh' : MvPolynomial.aeval (R := Ω) (l5bVec hμ L j y)
          (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) (Hj j)) = 0 := by
        simpa [MvPolynomial.aeval_eq_eval] using hh
      have hev := l5b_eval_comp hμ L j (Hj j) y
      rw [← hev] at hh'
      have hh'' : MvPolynomial.aeval (R := Ω) y (mapΩ (l5bComp hμ L j (Hj j))) = 0 := hh'
      change MvPolynomial.aeval (R := Ω) y (mapΩ (hcompK j)) = 0 at hh''
      rw [hcomp_map j] at hh''
      rw [map_pow] at hh''
      exact (pow_eq_zero_iff (Nat.ne_of_gt hpexp_pos)).mp hh''
    rw [show MvPolynomial.eval y (gfun j) = 0 from by
      simpa [MvPolynomial.aeval_eq_eval] using hcompEval, map_zero]
  have hvecMap : ∀ (j : Fin c), l5bVec hμ LΩ j Y = l5bVec hμ L j Y := by
    have hself : algebraMap Ω (l5bOmega S V) = RingHom.id Ω := by
      ext x
      change (algebraMap Ω Ω) x = x
      exact Algebra.algebraMap_self_apply x
    intro j
    funext a
    unfold l5bVec
    refine Fin.addCases (fun b => ?_) (fun d => ?_) a
    · rw [Fin.append_left, Fin.append_left]
      simp only [l5bCoordVal, LΩ, Matrix.map_apply, hself, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    · rw [Fin.append_right, Fin.append_right]
      simp only [l5bCoordVal, LΩ, Matrix.map_apply, hself, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro k _
      rfl
  let N : Matrix (Fin c) (Fin S.D) Ω := fun j k =>
    MvPolynomial.eval Y (MvPolynomial.pderiv k (gfun j))
  let Wt : Fin c → Fin (μ + 1) → Ω := fun j a =>
    MvPolynomial.eval (l5bVec hμ L j Y) (MvPolynomial.pderiv a (G j))
  have hN_chain : ∀ j k, N j k =
      ∑ a : Fin (μ + 1), Wt j a * LΩ (l5bRow hμ j a) k := by
    intro j k
    dsimp [N]
    have hp := l5b_pderiv_comp hμ LΩ j (G j) k
    calc MvPolynomial.eval Y (MvPolynomial.pderiv k (gfun j))
        = MvPolynomial.eval Y (MvPolynomial.pderiv k (l5bComp hμ LΩ j (G j))) := rfl
      _ = MvPolynomial.eval Y (∑ a : Fin (μ + 1),
            l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j)) *
              MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a))) := by rw [hp]
      _ = ∑ a : Fin (μ + 1), MvPolynomial.eval Y
            (l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j)) *
              MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a))) := by
          rw [l5b_ringHom_sum (MvPolynomial.eval Y) Finset.univ
            (fun a : Fin (μ + 1) => l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j)) *
              MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a)))]
      _ = ∑ a : Fin (μ + 1), Wt j a * LΩ (l5bRow hμ j a) k := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [show MvPolynomial.eval Y
              (l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j)) *
                MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a))) =
              MvPolynomial.eval Y (l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j))) *
                MvPolynomial.eval Y
                  (MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a))) from by
                rw [map_mul]]
          have h1 : MvPolynomial.eval Y
              (l5bComp hμ LΩ j (MvPolynomial.pderiv a (G j))) = Wt j a := by
            dsimp [Wt]
            rw [l5b_eval_comp_self]
            rw [hvecMap j]
          have h2 : MvPolynomial.eval Y
              (MvPolynomial.pderiv k (l5bComp hμ LΩ j (MvPolynomial.X a))) =
              LΩ (l5bRow hμ j a) k := by
            rw [l5b_comp_X_eq_lin, l5b_pderiv_linPoly]
            simp
          rw [h1, h2]
  let R : Matrix (Fin c) (Fin S.D) Ω := fun j t =>
    ∑ a : Fin (μ + 1), if l5bRow hμ j a = t then Wt j a else 0
  have hN_eq : N = R * LΩ := by
    apply Matrix.ext
    intro j k
    have hmul : (R * LΩ) j k =
        ∑ a : Fin (μ + 1), Wt j a * LΩ (l5bRow hμ j a) k := by
      rw [Matrix.mul_apply]
      change ∑ t, (∑ a : Fin (μ + 1),
        if l5bRow hμ j a = t then Wt j a else 0) * LΩ t k = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (l5bRow hμ j a)]
      · simp
      · intro t _ ht
        rw [if_neg (fun h => ht h.symm)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul]
    exact hN_chain j k
  let colsLast : Fin c ↪ Fin S.D :=
    ⟨fun j => l5bJJ hμ j, fun j j' h => by
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp [l5bJJ] at hv
      omega⟩
  have hRdiagEntry : ∀ j j', R j (l5bJJ hμ j') =
      if j = j' then Wt j (l5bLast μ) else 0 := by
    intro j j'
    dsimp [R]
    rw [Fin.sum_univ_castSucc]
    have hzero : ∀ b : Fin μ,
        (if l5bRow hμ j (Fin.castSucc b) = l5bJJ hμ j' then
          Wt j (Fin.castSucc b) else 0) = 0 := by
      intro b
      rw [l5bRow_castSucc]
      have hne : l5bII hμ b ≠ l5bJJ hμ j' := by
        intro h
        have hv := congrArg Fin.val h
        simp [l5bII, l5bJJ] at hv
        have hb := b.isLt
        have hj' := j'.isLt
        omega
      rw [if_neg hne]
    rw [Finset.sum_eq_zero (fun b _ => hzero b), zero_add]
    rw [show l5bRow hμ j (Fin.last μ) = l5bJJ hμ j from l5bRow_last hμ j]
    have hJJ : l5bJJ hμ j = l5bJJ hμ j' ↔ j = j' := by
      constructor
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp [l5bJJ] at hv
        have hj := j.isLt
        have hj' := j'.isLt
        omega
      · intro h; rw [h]
    have hlast : Fin.last μ = l5bLast μ := rfl
    rw [hlast]
    by_cases hjj : j = j'
    · rw [if_pos hjj, hJJ.mpr hjj, if_pos rfl]
    · rw [if_neg hjj, if_neg (fun h => hjj (hJJ.mp h))]
  have hRsub : R.submatrix id colsLast = Matrix.diagonal (fun j => Wt j (l5bLast μ)) := by
    apply Matrix.ext
    intro j j'
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
    change R j (l5bJJ hμ j') = if j = j' then Wt j (l5bLast μ) else 0
    exact hRdiagEntry j j'
  have hdiag_ne : ∀ j, Wt j (l5bLast μ) ≠ 0 := by
    intro j
    exact hGderiv j
  have hRminor : (R.submatrix id colsLast).det ≠ 0 := by
    rw [hRsub, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hdiag_ne j)
  have hrankR : R.rank = c := by
    apply le_antisymm
    · exact Matrix.rank_le_height R
    · have hsub := Matrix.rank_submatrix_le R (id : Fin c → Fin c) colsLast
      have hdetrank : (R.submatrix id colsLast).rank = Fintype.card (Fin c) :=
        Matrix.rank_of_det_ne_zero hRminor
      rw [hdetrank] at hsub
      simpa [c] using hsub
  have hrankN : N.rank = c := by
    rw [hN_eq, Matrix.rank_mul_eq_left_of_det_ne_zero LΩ R hLΩ]
    exact hrankR
  obtain ⟨R0, C0, hdetNC, -⟩ := Var.exists_nonzero_maximal_minor N
  let ec : Fin c ≃ Fin N.rank := finCongr (show c = N.rank from hrankN.symm)
  let r0fun : Fin c → Fin c := fun i => R0 (ec i)
  have hr0inj : Function.Injective r0fun := fun a b h => ec.injective (R0.injective h)
  have hr0bij : Function.Bijective r0fun := Finite.injective_iff_bijective.mp hr0inj
  let pEquiv : Fin c ≃ Fin c := Equiv.ofBijective r0fun hr0bij
  let cols : Fin c ↪ Fin S.D :=
    ⟨fun b => C0 (ec b), fun a b h => ec.injective (C0.injective h)⟩
  have hdetA : (N.submatrix pEquiv cols).det ≠ 0 := by
    have hEq : N.submatrix pEquiv cols =
        (N.submatrix R0 C0).submatrix ec ec := by
      apply Matrix.ext
      intro a b
      change N (R0 (ec a)) (C0 (ec b)) = N (R0 (ec a)) (C0 (ec b))
      rfl
    rw [hEq, Matrix.det_submatrix_equiv_self ec (N.submatrix R0 C0)]
    exact hdetNC
  have hentry : ∀ (a b : Fin c),
      MvPolynomial.eval (fun i => Y i ^ J)
        (MvPolynomial.pderiv (cols b) (mapΩ (Q (pEquiv a)))) =
      σJ (N (pEquiv a) (cols b)) := by
    intro a b
    rw [hQmapΩ (pEquiv a)]
    rw [show MvPolynomial.pderiv (cols b) (MvPolynomial.map σJ (gfun (pEquiv a))) =
        MvPolynomial.map σJ (MvPolynomial.pderiv (cols b) (gfun (pEquiv a))) from
      MvPolynomial.pderiv_map]
    rw [l5b_eval_map_frob J σJ hσJ (MvPolynomial.pderiv (cols b) (gfun (pEquiv a))) Y]
  have hD_eq : (fun (a b : Fin c) => MvPolynomial.eval (fun i => Y i ^ J)
        (MvPolynomial.pderiv (cols b) (mapΩ (Q (pEquiv a))))) =
      (N.submatrix pEquiv cols).map σJ := by
    apply Matrix.ext
    intro a b
    rw [hentry a b]
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
  have hdetQ : Matrix.det (fun (a b : Fin c) =>
      MvPolynomial.eval (fun i => Y i ^ J)
        (MvPolynomial.pderiv (cols b) (mapΩ (Q (pEquiv a))))) ≠ 0 := by
    rw [hD_eq]
    intro h
    have hmap := RingHom.map_det σJ (N.submatrix pEquiv cols)
    rw [RingHom.mapMatrix_apply] at hmap
    rw [← hmap] at h
    exact hdetA ((RingHom.injective σJ) (by simpa using h))
  refine ⟨fun a => Q (pEquiv a), fun a => hQdeg (pEquiv a),
    fun a y hy => hQvan (pEquiv a) y hy, cols, ?_⟩
  exact hdetQ

private lemma l5a1e_baseMap_eq_zero_iff (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (f : MvPolynomial (Fin (baseN S)) 𝔽) :
    l5a1e_baseMap S V f = 0 ↔ f ∈ baseCylIdeal S V := by
  constructor
  · intro hzero w hw
    have hP := l5a1e_evalZ_toB S V w hw
      (MvPolynomial.rename (Fin.castAdd S.D) f)
    rw [show (Fin.castAdd S.D : Fin (baseN S) → Fin S.NN) = embBase S from rfl] at hP
    rw [l5a1e_toB_rename_base, hzero, map_zero, map_zero] at hP
    exact hP.symm
  · intro hmem
    by_contra hne
    obtain ⟨w, hw, hneval⟩ := l5a1e_exists_point_of_baseMap_ne_zero S hV f hne
    exact hneval (hmem w hw)

private lemma l5a1e_toB_eq_map_splitAlg (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    l5a1e_toB S V P = MvPolynomial.map (l5a1e_baseMap S V).toRingHom (splitAlg S P) := by
  classical
  let lhs : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.D) (l5a1e_B S V) :=
    (l5a1e_toB S V).toRingHom
  let rhs : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.D) (l5a1e_B S V) :=
    (MvPolynomial.map (l5a1e_baseMap S V).toRingHom).comp (splitAlg S).toRingHom
  have h : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhs, rhs, l5a1e_toB, splitAlg, MvPolynomial.aeval_C]
    · intro i
      by_cases hi : (i : ℕ) < S.m + (S.h + 1)
      · let b : Fin (baseN S) := ⟨i.val, hi⟩
        have hib : i = Fin.castAdd S.D b := Fin.ext rfl
        rw [hib]
        change l5a1e_toB S V (MvPolynomial.X (Fin.castAdd S.D b)) =
          MvPolynomial.map (l5a1e_baseMap S V).toRingHom
            (splitAlg S (MvPolynomial.X (Fin.castAdd S.D b)))
        rw [show (Fin.castAdd S.D b : Fin S.NN) = embBase S b from rfl,
          splitAlg_X_base, l5a1e_toB_X_base, MvPolynomial.map_C]
        rfl
      · have hk' : ∃ k : Fin S.D, i = S.iY k := by
          refine ⟨⟨i.val - (S.m + (S.h + 1)), ?_⟩, ?_⟩
          · have hNN : (i : ℕ) < S.m + (S.h + 1) + S.D := by
              simpa [FrobSystem.NN] using i.isLt
            omega
          · apply Fin.ext
            simp [FrobSystem.iY]
            omega
        obtain ⟨k, rfl⟩ := hk'
        change l5a1e_toB S V (MvPolynomial.X (S.iY k)) =
          MvPolynomial.map (l5a1e_baseMap S V).toRingHom
            (splitAlg S (MvPolynomial.X (S.iY k)))
        rw [splitAlg_X_Y, l5a1e_toB_X_Y, MvPolynomial.map_X]
  exact congrArg (fun φ : MvPolynomial (Fin S.NN) 𝔽 →+* _ => φ P) h

private lemma l5a1e_toK_eq_zero_of_aeval_zero (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) [IsDomain (l5a1e_B S V)]
    {P : MvPolynomial (Fin S.NN) 𝔽}
    (h : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
      MvPolynomial.aeval (R := 𝔽) w P = 0) :
    l5a1e_toK S V P = 0 := by
  classical
  have hcoeff : ∀ e ∈ (splitAlg S P).support,
      (splitAlg S P).coeff e ∈ baseCylIdeal S V :=
    fun e _ => coeff_mem_baseCylIdeal_of_aeval_zero S V P h e
  have hmap_zero : MvPolynomial.map (l5a1e_baseMap S V).toRingHom (splitAlg S P) = 0 := by
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    by_cases he : e ∈ (splitAlg S P).support
    · have hzero := (l5a1e_baseMap_eq_zero_iff S hV ((splitAlg S P).coeff e)).mpr
        (hcoeff e he)
      simpa [hzero]
    · have hzero : (splitAlg S P).coeff e = 0 := Finsupp.notMem_support_iff.mp he
      simp [hzero]
  have htoB : l5a1e_toB S V P = 0 := by
    rw [l5a1e_toB_eq_map_splitAlg, hmap_zero]
  rw [l5a1e_toK_eq_map_toB, htoB, map_zero]

/-- Scalar extension of a polynomial ring commutes with the `J`-th power substitution. -/
private lemma l5b_map_aeval_Xpow (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (J : ℕ)
    (q : MvPolynomial (Fin S.D) (l5bField S V)) :
    MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))
      (MvPolynomial.aeval (R := l5bField S V)
        (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bField S V)) ^ J) q) =
      MvPolynomial.aeval (R := l5bOmega S V)
        (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)
        (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) q) := by
  classical
  let φ : MvPolynomial (Fin S.D) (l5bField S V) →+*
      MvPolynomial (Fin S.D) (l5bOmega S V) :=
    MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))
  let L : MvPolynomial (Fin S.D) (l5bField S V) →+*
      MvPolynomial (Fin S.D) (l5bOmega S V) :=
    φ.comp (MvPolynomial.aeval (R := l5bField S V)
      (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bField S V)) ^ J)).toRingHom
  let R : MvPolynomial (Fin S.D) (l5bField S V) →+*
      MvPolynomial (Fin S.D) (l5bOmega S V) :=
    (MvPolynomial.aeval (R := l5bOmega S V)
      (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)).toRingHom.comp φ
  have hLR : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [L, R, φ]
    · intro k
      simp [L, R, φ]
  exact DFunLike.congr_fun hLR q

/-- Evaluating the `J`-th power substitution at `Y` is evaluation at `Y^{[J]}`. -/
private lemma l5b_eval_Xpow (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (J : ℕ)
    (P : MvPolynomial (Fin S.D) (l5bOmega S V)) (Y : Fin S.D → l5bOmega S V) :
    MvPolynomial.aeval (R := l5bOmega S V) Y
      (MvPolynomial.aeval (R := l5bOmega S V)
        (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J) P) =
      MvPolynomial.aeval (R := l5bOmega S V) (fun k : Fin S.D => (Y k) ^ J) P := by
  have hcomp : (MvPolynomial.aeval (R := l5bOmega S V) Y).comp
      (MvPolynomial.aeval (R := l5bOmega S V)
        (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)) =
      MvPolynomial.aeval (R := l5bOmega S V) (fun k : Fin S.D => (Y k) ^ J) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp
  exact DFunLike.congr_fun hcomp P

private lemma l5b_powY_vanish_W (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {J H r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (Q : MvPolynomial (Fin S.NN) 𝔽)
    (hQvan : ∀ y ∈ l5bGen S V E,
      MvPolynomial.eval y (l5bToOmega S V (l5bToK S V (S.powY J Q))) = 0) :
    S.powY J Q ∈ vanishingIdeal 𝔽 W := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let mapΩ := l5bToOmega S V
  let Fi : Fin r → MvPolynomial (Fin S.D) K := fun i => l5bToK S V (E i)
  let G : MvPolynomial (Fin S.NN) 𝔽 := S.powY J Q
  let q : MvPolynomial (Fin S.D) K := l5bToK S V G
  have hEzd : ∀ i, ∀ μ ∈ (E i).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H := by
    intro i μ hμ
    exact (l5a1e_degZ_le_totalDegree S hμ).trans (hEdeg i)
  have hFideg : ∀ i, (Fi i).totalDegree ≤ H := by
    intro i
    simpa [Fi, l5bToK] using l5a1e_toK_totalDegree_le S V (E i) H (hEzd i)
  have hFmdeg : ∀ i, (mapΩ (Fi i)).totalDegree ≤ H := by
    intro i
    have h := l5a1e_totalDegree_map_le (algebraMap K Ω) (Fi i)
    simpa [mapΩ, l5bToOmega] using h.trans (hFideg i)
  let D0 : ℕ := max 1 (max H q.totalDegree)
  have hD0pos : 1 ≤ D0 := le_max_left _ _
  have hH_D0 : H ≤ D0 :=
    (le_max_left H q.totalDegree).trans (le_max_right 1 _)
  have hq_D0 : q.totalDegree ≤ D0 :=
    (le_max_right H q.totalDegree).trans (le_max_right 1 _)
  have hqΩdeg : (mapΩ q).totalDegree ≤ D0 := by
    have h := l5a1e_totalDegree_map_le (algebraMap K Ω) q
    simpa [mapΩ, l5bToOmega] using h.trans hq_D0
  have hFiΩdeg : ∀ i, (mapΩ (Fi i)).totalDegree ≤ D0 :=
    fun i => (hFmdeg i).trans hH_D0
  have hvan : ∀ x : Fin S.D → Ω,
      (∀ i, MvPolynomial.aeval (R := Ω) x (mapΩ (Fi i)) = 0) →
      MvPolynomial.aeval (R := Ω) x (mapΩ q) = 0 := by
    intro x hx
    have hxR : x ∈ l5bGen S V E := by
      rw [l5bGen, MvPolynomial.zeroLocus_span]
      rintro _ ⟨i, rfl⟩
      simpa [l5bGenEq, mapΩ, Fi, l5bToOmega, l5bToK] using hx i
    have h := hQvan x hxR
    simpa [mapΩ, q, G, l5bToOmega, l5bToK, MvPolynomial.aeval_eq_eval] using h
  obtain ⟨Ce, hEN⟩ := Var.effective_nullstellensatz S.D
  obtain ⟨e, he1, heBound, Hcoef, hHcoefdeg, hENeq⟩ :=
    hEN Ω Ω r D0 hD0pos (fun i => mapΩ (Fi i)) (mapΩ q) hFiΩdeg hqΩdeg hvan
  let Bd : ℕ := D0 ^ Ce
  let Mdeg : ℕ := max (Bd + D0) (e * D0)
  have hsol : ∃ G' : Fin r → MvPolynomial (Fin S.D) Ω,
      (∀ i, (G' i).totalDegree ≤ Bd) ∧
      ∑ i, mapΩ (Fi i) * G' i = mapΩ (q ^ e) := by
    refine ⟨Hcoef, hHcoefdeg, ?_⟩
    calc ∑ i, mapΩ (Fi i) * Hcoef i =
          ∑ i, Hcoef i * mapΩ (Fi i) := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = (mapΩ q) ^ e := hENeq.symm
      _ = mapΩ (q ^ e) := by
            simpa [mapΩ, l5bToOmega] using (map_pow mapΩ q e).symm
  have hTdeg : (q ^ e).totalDegree ≤ Mdeg := by
    have hle := MvPolynomial.totalDegree_pow q e
    have hmul : e * q.totalDegree ≤ e * D0 := Nat.mul_le_mul_left e hq_D0
    exact (hle.trans hmul).trans (le_max_right _ _)
  obtain ⟨G0, hG0deg, hG0eq⟩ := l5a1e_poly_descent (K := K) (L := Ω)
    (D := S.D) (r := r) (Hf := D0) (Bd := Bd) (Mdeg := Mdeg)
    Fi (fun i => (hFideg i).trans hH_D0) (by dsimp [Mdeg]; omega)
    (q ^ e) hTdeg (by simpa [mapΩ, l5bToOmega] using hsol)
  have hEqK : ∑ i, l5a1e_toK S V (E i) * G0 i =
      l5a1e_toK S V (S.powY J (Q ^ e)) := by
    have hpowmap : l5a1e_toK S V (S.powY J (Q ^ e)) =
        (l5a1e_toK S V (S.powY J Q)) ^ e := by
      rw [map_pow (S.powY J) Q e]
      exact map_pow (l5a1e_toK S V) (S.powY J Q) e
    calc ∑ i, l5a1e_toK S V (E i) * G0 i = q ^ e := by
          simpa [Fi, q, G, l5bToK] using hG0eq
      _ = (l5a1e_toK S V (S.powY J Q)) ^ e := by
          rfl
      _ = l5a1e_toK S V (S.powY J (Q ^ e)) := hpowmap.symm
  obtain ⟨φ, g, hφbase, hφw, hgdeg, hgeval⟩ :=
    l5a1e_clear_denominators S hV E (Q ^ e) J Bd G0 hG0deg hEqK
  have hbase_append : ∀ w : Fin S.NN → M,
      (w ∘ Fin.castAdd S.D) =
        Fin.append (fun i : Fin S.m => w (S.ix i))
          (fun j : Fin (S.h + 1) => w (S.itz j)) := by
    intro w
    funext b
    refine Fin.addCases (fun i => ?_) (fun j => ?_) b
    · simp [FrobSystem.ix]
    · simp [FrobSystem.itz]
  have hφ_notW : φ ∉ vanishingIdeal 𝔽 W := by
    intro hφmem
    obtain ⟨f, hfg⟩ := l5a1c_isBase_exists_rename S hφbase
    obtain ⟨w0, hw0, hw0ne⟩ := hφw
    have hfvan : ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M,
        MvPolynomial.aeval (R := 𝔽) (Fin.append x tz) f = 0 := by
      refine hdom f ?_
      intro w hw
      have hφw0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hφmem) w hw
      rw [← hfg, MvPolynomial.aeval_rename] at hφw0
      simpa [Function.comp_def] using hφw0
    let x0 : Fin S.m → M := fun i => w0 (S.ix i)
    let tz0 : Fin (S.h + 1) → M := fun j => w0 (S.itz j)
    have hzero := hfvan x0 hw0 tz0
    have h0 : MvPolynomial.aeval (R := 𝔽) w0 φ = 0 := by
      rw [← hfg, MvPolynomial.aeval_rename, hbase_append w0]
      exact hzero
    exact hw0ne h0
  have hprod_mem : φ * (S.powY J Q) ^ e ∈ vanishingIdeal 𝔽 W := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    have hge := hgeval w (hsub w hw)
    have hpowY : S.powY J (Q ^ e) = (S.powY J Q) ^ e := map_pow (S.powY J) Q e
    have hEzero : ∑ i, MvPolynomial.aeval (R := 𝔽) w (g i) *
        MvPolynomial.aeval (R := 𝔽) w (E i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(MvPolynomial.mem_vanishingIdeal_iff.mp (hEvan i)) w hw, mul_zero]
    have hzero := hge
    rw [hEzero] at hzero
    have hzero' : MvPolynomial.aeval (R := 𝔽) w φ *
        (MvPolynomial.aeval (R := 𝔽) w (S.powY J Q)) ^ e = 0 := by
      simpa [map_mul, map_pow, hpowY] using hzero
    simpa [map_mul, map_pow] using hzero'
  have hpowmem : (S.powY J Q) ^ e ∈ vanishingIdeal 𝔽 W := by
    rcases hW.2.2.mem_or_mem hprod_mem with h | h
    · exact absurd h hφ_notW
    · exact h
  exact hW.2.2.mem_of_pow_mem e hpowmem

private lemma l5b_lift_poly (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    [IsDomain (l5bBaseCoord S V)]
    (Q : MvPolynomial (Fin S.D) (l5bField S V)) :
    ∃ (b : l5bField S V) (hb : b ≠ 0) (Q' : MvPolynomial (Fin S.NN) 𝔽),
      l5bToK S V Q' = MvPolynomial.C b * Q ∧
      (∀ μ ∈ Q'.support, ∑ k : Fin S.D, μ (S.iY k) ≤ Q.totalDegree) := by
  classical
  let B := l5a1e_B S V
  let K := l5bField S V
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B)
    Q.support (fun μ => Q.coeff μ)
  let num : (Fin S.D →₀ ℕ) → B := fun μ =>
    if hμ : μ ∈ Q.support then Classical.choose (hb μ hμ) else 0
  have hnum_spec : ∀ μ ∈ Q.support,
      algebraMap B K (num μ) = (b : B) • Q.coeff μ := by
    intro μ hμ
    simp only [num, dif_pos hμ]
    exact Classical.choose_spec (hb μ hμ)
  let bK : K := algebraMap B K (b : B)
  have hbK : bK ≠ 0 := by
    have hbne : (b : B) ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero).mp b.2
    intro h
    have hmap : algebraMap B K (b : B) = algebraMap B K (0 : B) := by
      simpa [bK] using h
    have h' : (b : B) = 0 := (IsFractionRing.injective B K) hmap
    exact hbne h' 
  let Q' : MvPolynomial (Fin S.NN) 𝔽 :=
    ∑ μ ∈ Q.support, l5a1e_liftNN S V (num μ) * l5a1e_monomialY S μ
  have htoB_coeff : ∀ μ : Fin S.D →₀ ℕ,
      (l5a1e_toB S V Q').coeff μ =
        if hμ : μ ∈ Q.support then num μ else 0 := by
    intro μ
    have htoB : l5a1e_toB S V Q' =
        ∑ ν ∈ Q.support, MvPolynomial.C (num ν) *
          MvPolynomial.monomial ν (1 : B) := by
      dsimp [Q']
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul, l5a1e_toB_liftNN, l5a1e_toB_monomialY, MvPolynomial.C_eq_algebraMap]
    rw [htoB, MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ Q.support
    · rw [dif_pos hμ, Finset.sum_eq_single μ]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro ν hν hνne
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg]
        · simp
        · rintro rfl
          exact hνne rfl
      · intro h; exact absurd hμ h
    · rw [dif_neg hμ]
      refine Finset.sum_eq_zero fun ν hν => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg]
      · simp
      · intro hνμ
        subst hνμ
        exact hμ hν
  have hQ'K : l5bToK S V Q' = MvPolynomial.C bK * Q := by
    change l5a1e_toK S V Q' = _
    rw [l5a1e_toK_eq_map_toB]
    ext μ
    rw [MvPolynomial.coeff_map, htoB_coeff, MvPolynomial.coeff_C_mul]
    by_cases hμ : μ ∈ Q.support
    · rw [dif_pos hμ]
      have hnum := hnum_spec μ hμ
      rw [hnum, Algebra.smul_def]
    · rw [dif_neg hμ]
      have hcoeff0 : Q.coeff μ = 0 := Finsupp.notMem_support_iff.mp hμ
      simp [hcoeff0]
  have hQ'z : ∀ μ ∈ Q'.support, ∑ k : Fin S.D, μ (S.iY k) ≤ Q.totalDegree := by
    intro μ hμ
    have hμ' : μ ∈ (∑ ν ∈ Q.support,
        l5a1e_liftNN S V (num ν) * l5a1e_monomialY S ν).support := by
      simpa [Q'] using hμ
    have hsub := MvPolynomial.support_sum (s := Q.support)
      (f := fun ν => l5a1e_liftNN S V (num ν) * l5a1e_monomialY S ν) hμ'
    rw [Finset.mem_biUnion] at hsub
    obtain ⟨ν, hν, hμν⟩ := hsub
    have hμν' := MvPolynomial.support_mul
      (l5a1e_liftNN S V (num ν)) (l5a1e_monomialY S ν) hμν
    rw [Finset.mem_add] at hμν'
    obtain ⟨a, ha, c, hc, rfl⟩ := hμν'
    have haY : ∀ k : Fin S.D, a (S.iY k) = 0 := by
      have hbase := l5a1e_isBase_rename_base S (l5a1e_baseLift S V (num ν))
      exact hbase a ha
    have hc_eq : c = Finsupp.mapDomain S.iY ν := by
      have hmono : l5a1e_monomialY S ν =
          MvPolynomial.monomial (Finsupp.mapDomain S.iY ν) (1 : 𝔽) :=
        l5a1e_monomialY_eq S ν
      rw [hmono] at hc
      rw [MvPolynomial.support_monomial] at hc
      simpa using hc
    have hcy : ∑ k : Fin S.D, c (S.iY k) = ∑ k : Fin S.D, ν k := by
      subst hc_eq
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinj : Function.Injective S.iY := by
        intro x y hxy
        apply Fin.ext
        have h' := congrArg Fin.val hxy
        simp [FrobSystem.iY] at h'
        omega
      exact Finsupp.mapDomain_apply_of_injective hinj ν k
    have hνdeg : ∑ k : Fin S.D, ν k ≤ Q.totalDegree := by
      have hsumν : ν.sum (fun _ e => e) = ∑ k : Fin S.D, ν k := by
        rw [Finsupp.sum_fintype]
        intro; rfl
      rw [← hsumν]
      exact MvPolynomial.le_totalDegree hν
    calc ∑ k : Fin S.D, (a + c) (S.iY k)
        = ∑ k : Fin S.D, (a (S.iY k) + c (S.iY k)) := rfl
      _ = ∑ k : Fin S.D, c (S.iY k) := by
          refine Finset.sum_congr rfl fun k _ => by rw [haY k, zero_add]
      _ = ∑ k : Fin S.D, ν k := hcy
      _ ≤ Q.totalDegree := hνdeg
  exact ⟨bK, hbK, Q', hQ'K, hQ'z⟩

private lemma l5b_toK_eq_C_of_isBase (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {f : MvPolynomial (Fin S.NN) 𝔽} (hf : S.IsBase f) :
    ∃ a : l5bField S V, l5bToK S V f = MvPolynomial.C a := by
  obtain ⟨g, hg⟩ := l5a1c_isBase_exists_rename S hf
  refine ⟨algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
    (l5a1e_baseMap S V g), ?_⟩
  rw [← hg]
  change l5a1e_toK S V (MvPolynomial.rename (Fin.castAdd S.D) g) = _
  rw [l5a1e_toK_eq_map_toB, l5a1e_toB_rename_base, MvPolynomial.map_C]

/-- L5-b3 (spanning over `F = 𝔽(V)(t,z)`). If `Q j ∈ F[Z]` has `Z`-degree `≤ H` and
`Q j(Y^{[J]})` vanishes on the geometric generic fibre `R`, then `Q j` lies in the `F`-span of
the vertical data `P_j`. -/
theorem l5b_span_mem (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (Q : Fin (S.D - μ) → MvPolynomial (Fin S.D) (l5bField S V))
    (hQdeg : ∀ j, (Q j).totalDegree ≤ H)
    (hQvan : ∀ j, ∀ y ∈ l5bGen S V E,
      MvPolynomial.eval (fun i => (y i) ^ J) (l5bToOmega S V (Q j)) = 0) :
    ∀ j, Q j ∈ Submodule.span (l5bField S V)
      (Set.range fun i : Fin n => l5bToK S V (P i)) := by
  classical
  intro j
  obtain ⟨bK, hbK, Q', hQ'K, hQ'z0⟩ := l5b_lift_poly S (Q j)
  have hQ'z : ∀ μ ∈ Q'.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H :=
    fun μ hμ => (hQ'z0 μ hμ).trans (hQdeg j)
  have hQ'van : ∀ y ∈ l5bGen S V E,
      MvPolynomial.eval y (l5bToOmega S V (l5bToK S V (S.powY J Q'))) = 0 := by
    intro y hy
    have hsubst : l5bToOmega S V (l5bToK S V (S.powY J Q')) =
        MvPolynomial.aeval (R := l5bOmega S V)
          (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)
          (l5bToOmega S V (l5bToK S V Q')) := by
      dsimp [l5bToOmega, l5bToK]
      rw [l5a1e_toK_powY]
      exact l5b_map_aeval_Xpow S V J (l5a1e_toK S V Q')
    have hev : MvPolynomial.aeval (R := l5bOmega S V) y
        (MvPolynomial.aeval (R := l5bOmega S V)
          (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)
          (l5bToOmega S V (l5bToK S V Q'))) =
        MvPolynomial.aeval (R := l5bOmega S V) (fun k : Fin S.D => (y k) ^ J)
          (l5bToOmega S V (l5bToK S V Q')) :=
      l5b_eval_Xpow S V J (l5bToOmega S V (l5bToK S V Q')) y
    have heval_eq : MvPolynomial.eval y
        (MvPolynomial.aeval (R := l5bOmega S V)
          (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5bOmega S V)) ^ J)
          (l5bToOmega S V (l5bToK S V Q'))) =
        MvPolynomial.eval (fun k : Fin S.D => (y k) ^ J)
          (l5bToOmega S V (l5bToK S V Q')) := by
      simpa [MvPolynomial.aeval_eq_eval] using hev
    rw [hsubst, heval_eq]
    have hmul : l5bToOmega S V (l5bToK S V Q') =
        MvPolynomial.C (algebraMap (l5bField S V) (l5bOmega S V) bK) *
          l5bToOmega S V (Q j) := by
      rw [hQ'K]
      dsimp [l5bToOmega]
      rw [map_mul, MvPolynomial.map_C]
    rw [hmul, map_mul, MvPolynomial.eval_C, hQvan j y hy, mul_zero]
  have hpowmem : S.powY J Q' ∈ vanishingIdeal 𝔽 W :=
    l5b_powY_vanish_W S hV hW hsub hdom hEvan hEdeg Q' hQ'van
  obtain ⟨φ, c, hφB, hcB, hφw, heval⟩ := hcore.span Q' hQ'z hpowmem
  have htoKzero : l5a1e_toK S V (φ * Q' - ∑ i, c i * P i) = 0 :=
    l5a1e_toK_eq_zero_of_aeval_zero S hV heval
  obtain ⟨φK, hφKC⟩ := l5b_toK_eq_C_of_isBase S V hφB
  have hφKne : φK ≠ 0 := by
    intro h0
    obtain ⟨w0, hw0, hφnz⟩ := hφw
    have hzero : l5bToK S V φ = 0 := by rw [hφKC, h0, map_zero]
    have hmap0 : MvPolynomial.map (algebraMap (l5a1e_B S V)
        (FractionRing (l5a1e_B S V))) (l5a1e_toB S V φ) = 0 := by
      rw [← l5a1e_toK_eq_map_toB]
      simpa [l5bToK] using hzero
    have htoB0 : l5a1e_toB S V φ = 0 := by
      exact MvPolynomial.map_injective
        (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
        (IsFractionRing.injective (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
        (by simpa using hmap0)
    have hφ0 := l5a1e_evalZ_toB S V w0 hw0 φ
    rw [htoB0, map_zero] at hφ0
    exact hφnz hφ0.symm
  have hφKC' : l5a1e_toK S V φ = MvPolynomial.C φK := by
    simpa [l5bToK] using hφKC
  choose ciK hciKC using fun i : Fin n => l5b_toK_eq_C_of_isBase S V (hcB i)
  have hciKC' : ∀ i : Fin n, l5a1e_toK S V (c i) = MvPolynomial.C (ciK i) :=
    fun i => by simpa [l5bToK] using hciKC i
  have hid : MvPolynomial.C φK * l5bToK S V Q' =
      ∑ i : Fin n, MvPolynomial.C (ciK i) * l5bToK S V (P i) := by
    have h := htoKzero
    rw [map_sub, map_sum, sub_eq_zero] at h
    have h' : MvPolynomial.C φK * l5a1e_toK S V Q' =
        ∑ i : Fin n, MvPolynomial.C (ciK i) * l5a1e_toK S V (P i) := by
      simpa [map_mul, hφKC', hciKC'] using h
    simpa [l5bToK] using h' 
  refine (Submodule.mem_span_range_iff_exists_fun (l5bField S V)).mpr ?_
  refine ⟨fun i : Fin n => φK⁻¹ * ciK i * bK⁻¹, ?_⟩
  have hsumC : ∑ i : Fin n, (φK⁻¹ * ciK i * bK⁻¹) • l5bToK S V (P i) =
      MvPolynomial.C (φK⁻¹ * bK⁻¹) *
        (∑ i : Fin n, MvPolynomial.C (ciK i) * l5bToK S V (P i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    have hsc : φK⁻¹ * ciK i * bK⁻¹ = (φK⁻¹ * bK⁻¹) * ciK i := by ring
    rw [hsc, MvPolynomial.C_mul, mul_assoc]
  rw [hsumC, ← hid]
  have hca : (MvPolynomial.C (σ := Fin S.D) (φK⁻¹ * bK⁻¹)) *
      MvPolynomial.C (σ := Fin S.D) φK =
      MvPolynomial.C (σ := Fin S.D) bK⁻¹ := by
    rw [← MvPolynomial.C_mul]
    congr 1
    field_simp [hφKne]
  have hCb : (MvPolynomial.C (σ := Fin S.D) bK⁻¹) *
      MvPolynomial.C (σ := Fin S.D) bK = 1 := by
    rw [← MvPolynomial.C_mul]
    simp [hbK]
  calc MvPolynomial.C (φK⁻¹ * bK⁻¹) *
        (MvPolynomial.C φK * l5bToK S V Q')
      = (MvPolynomial.C (φK⁻¹ * bK⁻¹) * MvPolynomial.C φK) * l5bToK S V Q' := by ring
    _ = MvPolynomial.C bK⁻¹ * l5bToK S V Q' := by rw [hca]
    _ = MvPolynomial.C bK⁻¹ * (MvPolynomial.C bK * Q j) := by rw [hQ'K]
    _ = (MvPolynomial.C bK⁻¹ * MvPolynomial.C bK) * Q j := by ring
    _ = Q j := by rw [hCb, one_mul]

/-- `l5a1e_toK` commutes with differentiation in the `Y`-coordinates. -/
private lemma l5a1e_toK_pderiv (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (k : Fin S.D) (p : MvPolynomial (Fin S.NN) 𝔽) :
    l5a1e_toK S V (MvPolynomial.pderiv (S.iY k) p) =
      MvPolynomial.pderiv k (l5a1e_toK S V p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [l5a1e_toK]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
      have hX : l5a1e_toK S V (MvPolynomial.pderiv (S.iY k) (MvPolynomial.X b)) =
          MvPolynomial.pderiv k (l5a1e_toK S V (MvPolynomial.X b)) := by
        by_cases hb : (b : ℕ) < S.m + (S.h + 1)
        · obtain ⟨b0, rfl⟩ : ∃ b0, b = Fin.castAdd S.D b0 := ⟨⟨b, hb⟩, Fin.ext rfl⟩
          have hne : Fin.castAdd S.D b0 ≠ S.iY k := by
            intro h; have hv := congrArg Fin.val h; simp [FrobSystem.iY] at hv; omega
          rw [l5a1e_toK_X_base,
            MvPolynomial.pderiv_X_of_ne (i := S.iY k) (j := Fin.castAdd S.D b0) hne,
            MvPolynomial.pderiv_C, map_zero]
        · have hk' : ∃ k' : Fin S.D, b = S.iY k' := by
            refine ⟨⟨b.val - (S.m + (S.h + 1)), ?_⟩, ?_⟩
            · have hNN : (b : ℕ) < S.m + (S.h + 1) + S.D := by
                simpa [FrobSystem.NN] using b.isLt
              omega
            · apply Fin.ext; simp [FrobSystem.iY]; omega
          obtain ⟨k', rfl⟩ := hk'
          rw [l5a1e_toK_X_Y]
          by_cases hkk : k = k'
          · subst hkk; simp
          · have hne : S.iY k' ≠ S.iY k := by
              intro h; apply hkk; apply Fin.ext
              have hv := congrArg Fin.val h; simp [FrobSystem.iY] at hv; omega
            have hnek : k' ≠ k := fun h => hkk h.symm
            rw [MvPolynomial.pderiv_X_of_ne (i := S.iY k) (j := S.iY k') hne,
              MvPolynomial.pderiv_X_of_ne (i := k) (j := k') hnek, map_zero]
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, hX]
      rw [map_mul, MvPolynomial.pderiv_mul]

/-- L5-b4 (minor extraction). If `Q j` lies in the `F`-span of the `P_i` and its Jacobian in the
original coordinates has rank `c = D - μ` at `Y^{[J]}`, then some `c × c` minor of the `P_i` is
nonzero on the geometric generic fibre, and hence `powY J` of that minor is not in `I(W)`. -/
theorem l5b_minor_nonzero (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hμ : μ ≤ S.D) (hμlt : μ < S.D) (hH : Var.deg W ≤ H)
    (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J)
    {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (Q : Fin (S.D - μ) → MvPolynomial (Fin S.D) (l5bField S V))
    (hQmem : ∀ j, Q j ∈ Submodule.span (l5bField S V)
      (Set.range fun i : Fin n => l5bToK S V (P i)))
    (Y : Fin S.D → l5bOmega S V) (hYmem : Y ∈ l5bGen S V E)
    (hQderiv : ∃ cols : Fin (S.D - μ) ↪ Fin S.D,
      Matrix.det (fun a b =>
        MvPolynomial.eval (fun i => (Y i) ^ J)
          (MvPolynomial.pderiv (cols b) (l5bToOmega S V (Q a)))) ≠ 0) :
    ∃ (rows : Fin (S.D - μ) ↪ Fin n) (cols : Fin (S.D - μ) ↪ Fin S.D),
      S.powY J (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P (rows a)))) ∉
        vanishingIdeal 𝔽 W := by
  classical
  let K := l5bField S V
  let Ω := l5bOmega S V
  let Zpt : Fin S.D → Ω := fun i => Y i ^ J
  let evP : MvPolynomial (Fin S.D) Ω →+* Ω := MvPolynomial.eval Zpt
  let fP : Fin n → MvPolynomial (Fin S.D) K := fun i => l5bToK S V (P i)
  have hcoef_ex : ∀ a, ∃ c : Fin n → K,
      Q a = ∑ i : Fin n, MvPolynomial.C (c i) * fP i := by
    intro a
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hQmem a)
    refine ⟨c, ?_⟩
    rw [← hc]
    simp [fP, MvPolynomial.smul_eq_C_mul]
  choose c hc using hcoef_ex
  obtain ⟨qcols, hdetQ⟩ := hQderiv
  have hQmap : ∀ a : Fin (S.D - μ),
      l5bToOmega S V (Q a) =
        ∑ i : Fin n, MvPolynomial.C (algebraMap K Ω (c a i)) *
          l5bToOmega S V (fP i) := by
    intro a
    rw [hc a]
    let φ : MvPolynomial (Fin S.D) K →+* MvPolynomial (Fin S.D) Ω :=
      MvPolynomial.map (algebraMap K Ω)
    change φ (∑ i : Fin n, MvPolynomial.C (c a i) * fP i) =
      ∑ i : Fin n, MvPolynomial.C (algebraMap K Ω (c a i)) * φ (fP i)
    rw [l5b_ringHom_sum φ Finset.univ
      (fun i : Fin n => MvPolynomial.C (c a i) * fP i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi := φ.map_mul (MvPolynomial.C (c a i)) (fP i)
    rw [hmi, MvPolynomial.map_C]
  have hQderiv_entry : ∀ (a : Fin (S.D - μ)) (b : Fin S.D),
      evP (MvPolynomial.pderiv b (l5bToOmega S V (Q a))) =
        ∑ i : Fin n, algebraMap K Ω (c a i) *
          evP (MvPolynomial.pderiv b (l5bToOmega S V (fP i))) := by
    intro a b
    have hderiv : MvPolynomial.pderiv b (l5bToOmega S V (Q a)) =
        ∑ i : Fin n, MvPolynomial.C (algebraMap K Ω (c a i)) *
          MvPolynomial.pderiv b (l5bToOmega S V (fP i)) := by
      rw [hQmap a]
      change ((MvPolynomial.pderiv b).toLinearMap)
        (∑ i ∈ Finset.univ, MvPolynomial.C (algebraMap K Ω (c a i)) *
          l5bToOmega S V (fP i)) =
        ∑ i ∈ Finset.univ, MvPolynomial.C (algebraMap K Ω (c a i)) *
          MvPolynomial.pderiv b (l5bToOmega S V (fP i))
      rw [l5b_linearMap_sum (MvPolynomial.pderiv b).toLinearMap Finset.univ
        (fun i : Fin n => MvPolynomial.C (algebraMap K Ω (c a i)) *
          l5bToOmega S V (fP i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact MvPolynomial.pderiv_C_mul
    rw [hderiv]
    change evP (∑ i ∈ Finset.univ, MvPolynomial.C (algebraMap K Ω (c a i)) *
      MvPolynomial.pderiv b (l5bToOmega S V (fP i))) =
      ∑ i ∈ Finset.univ, algebraMap K Ω (c a i) *
        evP (MvPolynomial.pderiv b (l5bToOmega S V (fP i)))
    rw [l5b_ringHom_sum evP Finset.univ
      (fun i : Fin n => MvPolynomial.C (algebraMap K Ω (c a i)) *
        MvPolynomial.pderiv b (l5bToOmega S V (fP i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evP.map_mul, MvPolynomial.eval_C]
  let JP : Matrix (Fin n) (Fin S.D) Ω := fun i b =>
    evP (MvPolynomial.pderiv b (l5bToOmega S V (fP i)))
  let Cmat : Matrix (Fin (S.D - μ)) (Fin n) Ω := fun a i => algebraMap K Ω (c a i)
  let B : Matrix (Fin n) (Fin (S.D - μ)) Ω := fun i b => JP i (qcols b)
  have hMQ : (Cmat * B).det ≠ 0 := by
    have hEq : (Cmat * B) =
        fun a b => evP (MvPolynomial.pderiv (qcols b) (l5bToOmega S V (Q a))) := by
      ext a b
      rw [Matrix.mul_apply, hQderiv_entry]
    have hdetEq : Matrix.det (fun a b =>
        evP (MvPolynomial.pderiv (qcols b) (l5bToOmega S V (Q a)))) ≠ 0 := by
      simpa [evP, Zpt] using hdetQ
    rw [hEq]
    exact hdetEq
  have hrankAB : (Cmat * B).rank = Fintype.card (Fin (S.D - μ)) :=
    Matrix.rank_of_det_ne_zero hMQ
  have hrank_ge : Fintype.card (Fin (S.D - μ)) ≤ B.rank := by
    have h := Matrix.rank_mul_le_right Cmat B
    simpa [hrankAB] using h
  have hrank_le : B.rank ≤ Fintype.card (Fin (S.D - μ)) := by
    simpa using Matrix.rank_le_width B
  have hrankB : B.rank = Fintype.card (Fin (S.D - μ)) := le_antisymm hrank_le hrank_ge
  obtain ⟨R0, C0, hdetB, -⟩ := Var.exists_nonzero_maximal_minor B
  let ec : Fin (S.D - μ) ≃ Fin B.rank :=
    finCongr (by simpa using hrankB.symm)
  let rows : Fin (S.D - μ) ↪ Fin n :=
    ⟨fun a => R0 (ec a), fun a b h => ec.injective (R0.injective h)⟩
  let cols : Fin (S.D - μ) ↪ Fin S.D :=
    ⟨fun a => qcols (C0 (ec a)),
      fun a b h => ec.injective (C0.injective (qcols.injective h))⟩
  have hdetJP : (JP.submatrix rows cols).det ≠ 0 := by
    have hEq : JP.submatrix rows cols = (B.submatrix R0 C0).submatrix ec ec := by
      ext a b
      change JP (R0 (ec a)) (qcols (C0 (ec b))) =
        JP (R0 (ec a)) (qcols (C0 (ec b)))
      rfl
    rw [hEq, Matrix.det_submatrix_equiv_self ec (B.submatrix R0 C0)]
    exact hdetB
  let Qdet : MvPolynomial (Fin S.NN) 𝔽 :=
    Matrix.det (fun a b => MvPolynomial.pderiv (S.iY (cols b)) (P (rows a)))
  have hToKDet : l5bToK S V Qdet =
      Matrix.det (fun a b => MvPolynomial.pderiv (cols b) (fP (rows a))) := by
    let A : Matrix (Fin (S.D - μ)) (Fin (S.D - μ)) (MvPolynomial (Fin S.NN) 𝔽) :=
      fun a b => MvPolynomial.pderiv (S.iY (cols b)) (P (rows a))
    let Mdet : Matrix (Fin (S.D - μ)) (Fin (S.D - μ)) (MvPolynomial (Fin S.D) K) :=
      fun a b => MvPolynomial.pderiv (cols b) (fP (rows a))
    change l5a1e_toK S V A.det = Mdet.det
    have h1 : (A.map (l5a1e_toK S V)).det = l5a1e_toK S V A.det := by
      have h := (RingHom.map_det (l5a1e_toK S V).toRingHom A).symm
      simpa [RingHom.mapMatrix, Matrix.map] using h
    rw [← h1]
    have hentry : A.map (l5a1e_toK S V) = Mdet := by
      apply Matrix.ext
      intro a b
      change l5a1e_toK S V (MvPolynomial.pderiv (S.iY (cols b)) (P (rows a))) =
        MvPolynomial.pderiv (cols b) (fP (rows a))
      dsimp [fP, l5bToK]
      exact l5a1e_toK_pderiv S V (cols b) (P (rows a))
    exact congrArg Matrix.det hentry
  have hEval1 : l5bToOmega S V (l5bToK S V (S.powY J Qdet)) =
      MvPolynomial.aeval (R := Ω)
        (fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D) Ω) ^ J)
        (l5bToOmega S V (l5bToK S V Qdet)) := by
    dsimp [l5bToOmega, l5bToK]
    rw [l5a1e_toK_powY]
    exact l5b_map_aeval_Xpow S V J (l5a1e_toK S V Qdet)
  have hEval3 : evP (l5bToOmega S V (l5bToK S V Qdet)) =
      (JP.submatrix rows cols).det := by
    let φ : MvPolynomial (Fin S.D) K →+* MvPolynomial (Fin S.D) Ω :=
      MvPolynomial.map (algebraMap K Ω)
    let M : Matrix (Fin (S.D - μ)) (Fin (S.D - μ)) (MvPolynomial (Fin S.D) K) :=
      fun a b => MvPolynomial.pderiv (cols b) (fP (rows a))
    have hMapDet : l5bToOmega S V (l5bToK S V Qdet) = (M.map φ).det := by
      dsimp [l5bToOmega, φ]
      rw [hToKDet]
      exact RingHom.map_det (MvPolynomial.map (algebraMap K Ω)) M
    rw [hMapDet, RingHom.map_det evP (M.map φ)]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
    change evP (MvPolynomial.map (algebraMap K Ω)
        (MvPolynomial.pderiv (cols b) (fP (rows a)))) =
      evP (MvPolynomial.pderiv (cols b)
        (MvPolynomial.map (algebraMap K Ω) (fP (rows a))))
    rw [MvPolynomial.pderiv_map]
  have hEval : MvPolynomial.aeval (R := Ω) Y
      (l5bToOmega S V (l5bToK S V (S.powY J Qdet))) =
      (JP.submatrix rows cols).det := by
    rw [hEval1, l5b_eval_Xpow S V J (l5bToOmega S V (l5bToK S V Qdet)) Y]
    exact hEval3
  refine ⟨rows, cols, ?_⟩
  intro hmem
  have hxE : ∀ i, MvPolynomial.aeval (R := Ω) Y
      (MvPolynomial.map (algebraMap K Ω) (l5a1e_toK S V (E i))) = 0 := by
    intro i
    have hY := hYmem
    unfold l5bGen l5bGenEq at hY
    rw [MvPolynomial.mem_zeroLocus_iff] at hY
    exact hY _ (Ideal.subset_span ⟨i, rfl⟩)
  have hzero := l5a1e_toK_vanish_zeroLocus S V hEdeg hWzero (S.powY J Qdet) hmem Y hxE
  have hne : MvPolynomial.aeval (R := Ω) Y
      (l5bToOmega S V (l5bToK S V (S.powY J Qdet))) ≠ 0 := by
    rw [hEval]
    exact hdetJP
  exact hne (by simpa [l5bToOmega, l5bToK, l5bField, l5bBaseCoord, l5bOmega] using hzero)

/-- L5-b (`lem:vertical`(c)). For core vertical data with `H ≥ deg W`, some `c × c` minor
(`c = D - μ`) of `(∂P_j/∂Z_i)(Y^{[J]})` does not vanish on `W`, provided `W` is irreducible over
`𝔽` and dominates `V × 𝔸^d` with relative dimension `μ`. Route (paper, paragraphs 2 and 5): on
each component of the geometric generic fibre `R` choose linear forms `ℓ_1..ℓ_μ` forming a
separating transcendence basis, let `h_j` be the product of the equations of the images under
`(ℓ_1..ℓ_μ, ℓ_j)` (degree `≤ deg R ≤ deg W ≤ H`, V3); `h_j^{(J)}` lies in the span of the `P_j`
(`span`), and `∂h_j^{(J)}/∂Z_i (Y^{[J]}) = (∂h_j/∂Y_i)^J`, whose `c × c` minor is diagonal and
nonzero at the generic point of each component. -/
theorem verticalCore_minor (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {W : Set (Fin S.NN → M)}
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞)) (hμ : μ ≤ S.D)
    (hH : Var.deg W ≤ H) (hcore : IsVerticalCore S V W J H n P) (hJH : H ≤ J) :
    ∃ (rows : Fin (S.D - μ) ↪ Fin n) (cols : Fin (S.D - μ) ↪ Fin S.D),
      S.powY J (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P (rows a)))) ∉
        vanishingIdeal 𝔽 W := by
  classical
  by_cases hzero : S.D - μ = 0
  · let rows : Fin (S.D - μ) ↪ Fin n :=
      ⟨fun a => Fin.elim0 (Fin.cast hzero a), fun a => Fin.elim0 (Fin.cast hzero a)⟩
    let cols : Fin (S.D - μ) ↪ Fin S.D :=
      ⟨fun a => Fin.elim0 (Fin.cast hzero a), fun a => Fin.elim0 (Fin.cast hzero a)⟩
    refine ⟨rows, cols, ?_⟩
    haveI : IsEmpty (Fin (S.D - μ)) := by rw [hzero]; infer_instance
    have hdet : Matrix.det (fun a b : Fin (S.D - μ) =>
        pderiv (S.iY (cols b)) (P (rows a))) = 1 := Matrix.det_isEmpty
    rw [hdet, map_one]
    intro hmem
    obtain ⟨w', hw'⟩ := hW.2.1
    have hz := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) w' hw'
    simpa using hz
  · have hμlt : μ < S.D := by omega
    haveI hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
    haveI hAdom : IsDomain (MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V) :=
      Ideal.Quotient.isDomain _
    haveI hBdom : IsDomain (l5bBaseCoord S V) := inferInstance
    obtain ⟨r, E, -, hEvan, hEdeg, hWzero⟩ :=
      l5a1e_equations (V := V) (dV := 0) (H := H) S hW hH
    obtain ⟨hRne, hRdim, hRdeg⟩ :=
      l5b_generic_fibre (S := S) (V := V) (W := W) hV hW hsub hdom hdim hH
        (r := r) (E := E) hEvan hEdeg hWzero
    obtain ⟨L, Y, pexp, Hj, G, hL, hYmem, hpexp_pos, hpexp_pow, hpexp_le,
      hHjdeg, hHjmap, hHjvan, hGderiv⟩ :=
      l5b_generic_forms (S := S) (V := V) (W := W) hV hW hsub hdom hdim hμ hμlt hH
        hcore hJH (r := r) (E := E) hEvan hEdeg hWzero hRne hRdim hRdeg
    obtain ⟨Q, hQdeg, hQvan, hQderiv⟩ :=
      l5b_equations (S := S) (V := V) (W := W) hV hW hsub hdom hdim hμ hμlt hH
        hcore hJH (r := r) (E := E) hEvan hEdeg hWzero L Y pexp Hj G
        hL hYmem hpexp_pos hpexp_pow hpexp_le hHjdeg hHjmap hHjvan hGderiv
    have hQmem :=
      l5b_span_mem (S := S) (V := V) (W := W) hV hW hsub hdom hdim hμ hμlt hH
        hcore hJH (r := r) (E := E) hEvan hEdeg hWzero Q hQdeg hQvan
    exact l5b_minor_nonzero (S := S) (V := V) (W := W) hV hW hsub hdom hdim hμ hμlt hH
      hcore hJH (r := r) (E := E) hEvan hEdeg hWzero Q hQmem Y hYmem hQderiv

/-- L5 (`lem:vertical`). With `v, w` the eventual dimensions and `μ = w - v - d`, vertical data
exist with `J`, `H` and all degrees polynomially bounded. Split: L5-1 separating linear forms on
the geometric generic fibre; L5-2 the equations `h_j` (V3); L5-3 `J` from (EN) (V6-4) and the
linear system over `𝖥` (Cramer); L5-4 the minor. Owner split: L5-a `exists_verticalCore`, L5-b
`verticalCore_minor`; L5 is their assembly (dimensions from L2a/L2b and `hvw`). -/
theorem exists_verticalData (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {v w : ℕ}
    (hvw : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (V ℓ) = v ∧ Var.dim (W ℓ) = w) :
    ∃ (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽),
      PolyBounded 𝒰 J ∧ PolyBounded 𝒰 Hd ∧ PolyBounded 𝒰 n ∧
      PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)) ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) (w - v - (S.h + 1)) (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) := by
  classical
  obtain ⟨J, Hd, n, P, hJ, hHd, hn, hP, hHdJ, hvert⟩ := exists_verticalCore H' hvw
  obtain ⟨v₀, w₀, hvw₀, hv₀, hvw₀ge, hw₀le⟩ := dimension_d H'
  have hv_eq : v₀ = v := by
    obtain ⟨ℓ, h0, h1⟩ := Filter.Eventually.exists (Filter.Eventually.and hvw₀ hvw)
    have h : (v₀ : WithBot ℕ∞) = (v : WithBot ℕ∞) := h0.1.symm.trans h1.1
    exact_mod_cast h
  have hw_eq : w₀ = w := by
    obtain ⟨ℓ, h0, h1⟩ := Filter.Eventually.exists (Filter.Eventually.and hvw₀ hvw)
    have h : (w₀ : WithBot ℕ∞) = (w : WithBot ℕ∞) := h0.2.symm.trans h1.2
    exact_mod_cast h
  have hge : v + (S.h + 1) ≤ w := by
    rw [← hv_eq, ← hw_eq]
    exact hvw₀ge
  have hda : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (∀ w' ∈ W ℓ, (fun i => w' (S.ix i)) ∈ V ℓ) ∧
      (∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w' ∈ W ℓ, aeval (fun i => w' (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V ℓ, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0) ∧
      S.MarkDominant (V ℓ) := dimension_a H'
  refine ⟨J, Hd, n, P, hJ, hHd, hn, hP, ?_⟩
  filter_upwards [hvert, hHdJ, H'.V_loci.irred, H'.W_loci.irred, hvw, hda]
    with ℓ hvertℓ hJHℓ hVirr hWirr hdimℓ hdaℓ
  have hcore : IsVerticalCore S (V ℓ) (W ℓ) (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) := hvertℓ.2
  have hdegW : Var.deg (W ℓ) ≤ (Hd ℓ : ℕ∞) := hvertℓ.1
  have hsub : ∀ w' ∈ W ℓ, (fun i => w' (S.ix i)) ∈ V ℓ := hdaℓ.1
  have hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      (∀ w' ∈ W ℓ, aeval (fun i => w' (Fin.castAdd S.D i)) P = 0) →
      ∀ x ∈ V ℓ, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0 := hdaℓ.2.1
  let μ := w - v - (S.h + 1)
  by_cases hμ : μ ≤ S.D
  · have hdimV : Var.dim (V ℓ) = v := hdimℓ.1
    have hdimW : Var.dim (W ℓ) = w := hdimℓ.2
    have hμeq : v + (S.h + 1) + μ = w := by
      dsimp [μ]
      omega
    have hdimEq : Var.dim (W ℓ) = Var.dim (V ℓ) + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞) := by
      rw [hdimW, hdimV]
      have h' : w = v + (S.h + 1 + μ) := by omega
      norm_num
      exact_mod_cast h'
    obtain ⟨rows, cols, hminor⟩ :=
      verticalCore_minor S hVirr hWirr hsub hdom hdimEq hμ hdegW hcore hJHℓ
    exact ⟨hcore.powJ, hcore.vanish, hcore.degZ, hcore.indep, hcore.span, rows, cols, hminor⟩
  · have hzero : S.D - μ = 0 := by
      have : S.D < μ := lt_of_not_ge hμ
      omega
    let rows : Fin (S.D - μ) ↪ Fin (n ℓ) :=
      ⟨fun a => Fin.elim0 (Fin.cast hzero a), fun a b _ => Fin.elim0 (Fin.cast hzero a)⟩
    let cols : Fin (S.D - μ) ↪ Fin S.D :=
      ⟨fun a => Fin.elim0 (Fin.cast hzero a), fun a b _ => Fin.elim0 (Fin.cast hzero a)⟩
    have hminor : S.powY (J ℓ) (Matrix.det (fun a b : Fin (S.D - μ) =>
        pderiv (S.iY (cols b)) (P ℓ (rows a)))) ∉ vanishingIdeal 𝔽 (W ℓ) := by
      haveI : IsEmpty (Fin (S.D - μ)) := by
        rw [hzero]; infer_instance
      have hdet : Matrix.det (fun a b : Fin (S.D - μ) =>
          pderiv (S.iY (cols b)) (P ℓ (rows a))) = 1 :=
        Matrix.det_isEmpty
      rw [hdet, map_one]
      intro hmem
      obtain ⟨w', hw'⟩ := hWirr.2.1
      have hz := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) w' hw'
      simpa using hz
    exact ⟨hcore.powJ, hcore.vanish, hcore.degZ, hcore.indep, hcore.span, rows, cols, hminor⟩

end DenisAxSchanuel
