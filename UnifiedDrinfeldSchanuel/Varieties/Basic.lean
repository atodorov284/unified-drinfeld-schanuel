module

public import Mathlib
public import Mathlib.RingTheory.NoetherNormalization
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import UnifiedDrinfeldSchanuel.Varieties.Hermann
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Closed sets over a field, dimension and Heintz degree (owner task S2; worker tasks V0–V8)

Preprint `body.tex`, §`ssec:degrees` (Fact `fact:heintz`) and §`sec:effective` (Lemma
`lem:degree`, inequality `eq:EN`). Sources: Heintz, *Definability and fast quantifier elimination
in algebraically closed fields*, TCS 24 (1983), §2; Hermann 1926 / Seidenberg 1974.
The finite integral extension argument for Krull dimension is adapted from
`Verified.CarlitzAxSchanuel.Bridge.PowerSeriesNormalization` and
`Verified.CarlitzAxSchanuel.Bridge.Normalization`.

Conventions (frozen). `F` is a field, `Ω` an algebraically closed field with `Algebra F Ω`,
`m` the number of coordinates.
* Closed sets over `F` are Mathlib's `MvPolynomial.zeroLocus Ω I` for ideals `I ⊆ F[x]`
  (`IsClosedOver F`). The ideal of `Z` over `F` is Mathlib's `vanishingIdeal F Z`.
* `F`-irreducible: closed over `F`, nonempty, prime ideal over `F`.
* Geometric notions use `F = Ω`: `dim Z` is the Krull dimension of `Ω[x]/I_Ω(Z)`;
  `components Z` are the maximal `Ω`-irreducible closed subsets; `deg Z` is Heintz's degree.
* `HF F Z H` is the Hilbert function: `dim_F` of `F[x]_{≤H}` modulo `I_F(Z)`.
* `locus F Ω a` is the locus over `F` of a point `a ∈ K^m`.
-/

namespace DenisAxSchanuel.Var

open MvPolynomial
open scoped TensorProduct

variable (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] {m : ℕ}

/-- `Z ⊆ Ω^m` is closed over `F`. -/
def IsClosedOver (Z : Set (Fin m → Ω)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin m) F), Z = zeroLocus Ω I

/-- `Z` is `F`-irreducible. -/
def IsIrredOver (Z : Set (Fin m → Ω)) : Prop :=
  IsClosedOver F Ω Z ∧ Z.Nonempty ∧ (vanishingIdeal F Z).IsPrime

/-- The locus over `F` of a point `a ∈ K^m`. -/
noncomputable def locus {K : Type*} [Field K] [Algebra F K] (a : Fin m → K) : Set (Fin m → Ω) :=
  zeroLocus Ω (RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom)

variable {F Ω}

/-- Dimension (over `Ω`): Krull dimension of `Ω[x] / I_Ω(Z)` (`⊥` for `Z = ∅`). -/
noncomputable def dim (Z : Set (Fin m → Ω)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω Z)

/-- Geometric irreducible components: maximal `Ω`-irreducible closed subsets of `Z`. -/
def components (Z : Set (Fin m → Ω)) : Set (Set (Fin m → Ω)) :=
  {C | C ⊆ Z ∧ IsIrredOver Ω Ω C ∧
    ∀ C', C ⊆ C' → C' ⊆ Z → IsIrredOver Ω Ω C' → C' = C}

/-- Degree of an irreducible `V` of dimension `e` (Hilbert-function degree, owner decision
SPL-V): the least `δ ∈ ℕ` with `e! · HF_V(H) ≤ (δ + ε) H^e` for every `ε > 0` and all large `H`,
where `HF_V` is the affine Hilbert function over `Ω` (total-degree filtration). For irreducible
`V` this is the multiplicity of the homogenized coordinate ring. (`⊤` if no such `δ`.) -/
noncomputable def degIrr (V : Set (Fin m → Ω)) : ℕ∞ :=
  ⨅ (δ : ℕ) (_ : ∃ e : ℕ, dim V = e ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H in Filter.atTop,
      (Module.finrank Ω ((restrictTotalDegree (Fin m) Ω H).map
        (Ideal.Quotient.mkₐ Ω (vanishingIdeal Ω V)).toLinearMap) : ℝ) * e.factorial ≤
        (δ + ε) * (H : ℝ) ^ e), (δ : ℕ∞)

/-- Degree (Heintz's convention): the sum of the degrees of the components, whatever their\ndimensions. -/
noncomputable def deg (Z : Set (Fin m → Ω)) : ℕ∞ :=
  ∑ᶠ (C : Set (Fin m → Ω)) (_ : C ∈ components Z), degIrr C

variable (F) in
/-- Hilbert function `HF_Z(H) = dim_F F[x]_{≤H} / (I_F(Z) ∩ F[x]_{≤H})`. -/
noncomputable def HF (Z : Set (Fin m → Ω)) (H : ℕ) : ℕ :=
  Module.finrank F ((restrictTotalDegree (Fin m) F H).map
    (Ideal.Quotient.mkₐ F (vanishingIdeal F Z)).toLinearMap)

/-! ### V0. Basic structure -/

variable [IsAlgClosed Ω]

/-- V0a. A closed set is the finite union of its components. -/
theorem components_finite {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) :
    (components Z).Finite ∧ Z = ⋃₀ components Z := by
  classical
  obtain ⟨I, hIZ⟩ := hZ
  have hIle : I ≤ vanishingIdeal Ω Z := by
    rw [hIZ]
    exact MvPolynomial.le_vanishingIdeal_zeroLocus I
  have hminimalFinite : I.minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing
      (R := MvPolynomial (Fin m) Ω) I
  have hcomponentsSub : components Z ⊆
      (fun p : Ideal (MvPolynomial (Fin m) Ω) => zeroLocus Ω p) '' I.minimalPrimes := by
    intro C hC
    obtain ⟨hCZ, hCirred, hmax⟩ := hC
    let p : Ideal (MvPolynomial (Fin m) Ω) := vanishingIdeal Ω C
    have hp : p.IsPrime := hCirred.2.2
    have hIp : I ≤ p := hIle.trans (vanishingIdeal_anti_mono hCZ)
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := I) hIp
    let Cq : Set (Fin m → Ω) := zeroLocus Ω q
    have hqPrime : q.IsPrime := hq.isPrime
    have hCqZ : Cq ⊆ Z := by
      rw [hIZ]
      exact MvPolynomial.zeroLocus_anti_mono hq.le
    have hCqNonempty : Cq.Nonempty := by
      obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q hqPrime.ne_top
      obtain ⟨x, hxM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
      refine ⟨x, ?_⟩
      intro f hf
      rw [hxM] at hqM
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hqM hf)) x (by simp)
    have hCqI : vanishingIdeal Ω Cq = q := by
      simp [Cq]
    have hCqIrred : IsIrredOver Ω Ω Cq := by
      refine ⟨⟨q, rfl⟩, hCqNonempty, ?_⟩
      rw [hCqI]
      exact hqPrime
    have hCsubsetCq : C ⊆ Cq := by
      have hCeq : C = zeroLocus Ω p := by
        obtain ⟨K, hK⟩ := hCirred.1
        calc
          C = zeroLocus Ω (vanishingIdeal Ω C) := by
            rw [hK]
            apply Set.Subset.antisymm
            · exact MvPolynomial.zeroLocus_vanishingIdeal_le _
            · exact MvPolynomial.zeroLocus_anti_mono
                (MvPolynomial.le_vanishingIdeal_zeroLocus K)
          _ = zeroLocus Ω p := rfl
      rw [hCeq]
      exact MvPolynomial.zeroLocus_anti_mono hqp
    have hCqeq : Cq = C := hmax Cq hCsubsetCq hCqZ hCqIrred
    exact ⟨q, hq, hCqeq⟩
  have hfinite : (components Z).Finite := hminimalFinite.image _ |>.subset hcomponentsSub
  refine ⟨hfinite, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    let P : Ideal (MvPolynomial (Fin m) Ω) := vanishingIdeal Ω ({x} : Set (Fin m → Ω))
    have hPprime : P.IsPrime := by
      dsimp [P]
      infer_instance
    have hIP : I ≤ P := by
      exact hIle.trans (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx))
    obtain ⟨p, hp, hPp⟩ := Ideal.exists_minimalPrimes_le (I := I) hIP
    have hcomp : zeroLocus Ω p ∈ components Z := by
      have hpZ : p.IsPrime := hp.isPrime
      have hsub : zeroLocus Ω p ⊆ Z := by
        rw [hIZ]
        exact MvPolynomial.zeroLocus_anti_mono hp.le
      have hne : (zeroLocus Ω p).Nonempty := by
        obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p hpZ.ne_top
        obtain ⟨a, haM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
        refine ⟨a, ?_⟩
        intro f hf
        rw [haM] at hpM
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hpM hf)) a (by simp)
      have hprimeIdeal : vanishingIdeal Ω (zeroLocus Ω p) = p := by
        simp
      refine ⟨hsub, ⟨⟨p, rfl⟩, hne, ?_⟩, ?_⟩
      · rw [hprimeIdeal]
        exact hpZ
      · intro C' hCC' hC'Z hC'irr
        let p' : Ideal (MvPolynomial (Fin m) Ω) := vanishingIdeal Ω C'
        have hp' : p'.IsPrime := hC'irr.2.2
        have hIp' : I ≤ p' := hIle.trans (vanishingIdeal_anti_mono hC'Z)
        have hp'p : p' ≤ p := by
          obtain ⟨K, hK⟩ := hC'irr.1
          have hC'eq : C' = zeroLocus Ω p' := by
            calc
              C' = zeroLocus Ω (vanishingIdeal Ω C') := by
                rw [hK]
                apply Set.Subset.antisymm
                · exact MvPolynomial.zeroLocus_vanishingIdeal_le _
                · exact MvPolynomial.zeroLocus_anti_mono
                    (MvPolynomial.le_vanishingIdeal_zeroLocus K)
              _ = zeroLocus Ω p' := rfl
          have h := MvPolynomial.vanishingIdeal_anti_mono (k := Ω) hCC'
          rw [hprimeIdeal] at h
          exact h
        have hpmin : Minimal (fun q : Ideal (MvPolynomial (Fin m) Ω) => q.IsPrime ∧ I ≤ q) p := hp
        have hp_eq : p' = p := hpmin.eq_of_le ⟨hp', hIp'⟩ hp'p
        have hC'eq : C' = zeroLocus Ω p' := by
          obtain ⟨K, hK⟩ := hC'irr.1
          calc
            C' = zeroLocus Ω (vanishingIdeal Ω C') := by
              rw [hK]
              apply Set.Subset.antisymm
              · exact MvPolynomial.zeroLocus_vanishingIdeal_le _
              · exact MvPolynomial.zeroLocus_anti_mono
                  (MvPolynomial.le_vanishingIdeal_zeroLocus K)
            _ = zeroLocus Ω p' := rfl
        rw [hC'eq, hp_eq]
    have hxzero : x ∈ zeroLocus Ω p := by
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hPp hf)) x (by simp)
    exact Set.mem_sUnion.mpr ⟨zeroLocus Ω p, hcomp, hxzero⟩
  · intro x hx
    rcases Set.mem_sUnion.mp hx with ⟨C, hC, hxC⟩
    exact hC.1 hxC

/-- V0b. The locus of `a` is `F`-irreducible, `a`'s ideal is its ideal, and its dimension is
`trdeg_F F(a)`. -/
theorem locus_isIrredOver {K : Type*} [Field K] [Algebra F K] (a : Fin m → K) :
    IsIrredOver F Ω (locus F Ω a) ∧
      vanishingIdeal F (locus F Ω a) = RingHom.ker (MvPolynomial.aeval (R := F) a).toRingHom := by
  classical
  let φ : MvPolynomial (Fin m) F →ₐ[F] K := MvPolynomial.aeval a
  have hprime : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hnonempty : (locus F Ω a).Nonempty := by
    have hne : RingHom.ker φ.toRingHom ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin m) F) ∈ RingHom.ker φ.toRingHom := by
        rw [htop]
        simp
      have hzero : φ (1 : MvPolynomial (Fin m) F) = 0 := RingHom.mem_ker.mp h1
      simp [φ] at hzero
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (RingHom.ker φ.toRingHom) hne
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
    refine ⟨x, ?_⟩
    intro f hf
    change f ∈ RingHom.ker φ.toRingHom at hf
    rw [hx] at hIM
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hIM hf)) x (by simp)
  have hclosed : IsClosedOver F Ω (locus F Ω a) := ⟨RingHom.ker φ.toRingHom, rfl⟩
  have hvan : vanishingIdeal F (locus F Ω a) = RingHom.ker φ.toRingHom := by
    change vanishingIdeal F (zeroLocus Ω (RingHom.ker φ.toRingHom)) = _
    let : (RingHom.ker φ.toRingHom).IsPrime := hprime
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Ω) (RingHom.ker φ.toRingHom)
  refine ⟨⟨hclosed, hnonempty, ?_⟩, hvan⟩
  rw [hvan]
  exact hprime

/-- A finite ring map cannot increase Krull dimension (integrality gives strict contraction on
prime spectra). Adapted from the earlier Constant Lab proof
`Verified.CarlitzAxSchanuel.Bridge.PowerSeriesNormalization.ringKrullDim_le_of_finite`. -/
private theorem ringKrullDim_le_of_finite_map {R S : Type*} [CommRing R] [CommRing S]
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

/-- A finite injective ring map preserves Krull dimension. Adapted from the earlier Constant Lab
proof `Verified.CarlitzAxSchanuel.Bridge.Normalization.ringKrullDim_eq_of_finite_injective`. -/
private theorem ringKrullDim_eq_of_finite_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hinj : Function.Injective φ) (hfin : φ.Finite) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_le_of_finite_map φ hfin) ?_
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


/-- V0b-2a (reusable). The Krull dimension of a finitely generated `F`-algebra that is a domain
equals its transcendence degree (Noether normalization `exists_finite_inj_algHom_of_fg`,
integral extensions preserve Krull dimension, `dim F[y_1..y_d] = d`). -/
theorem ringKrullDim_eq_trdeg_of_fg {A : Type*} [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra.FiniteType F A] (d : ℕ) :
    ringKrullDim A = d ↔ Algebra.trdeg F A = d := by
  classical
  obtain ⟨s, g, hg_inj, hg_fin⟩ :=
    exists_finite_inj_algHom_of_fg F A
  let S := MvPolynomial (Fin s) F
  let f : S →+* A := g.toRingHom
  have hdim : ringKrullDim A = s := by
    calc
      ringKrullDim A = ringKrullDim S := ringKrullDim_eq_of_finite_injective f hg_inj hg_fin
      _ = s := by simp [S]
  letI : Algebra S A := f.toAlgebra
  letI : IsScalarTower F S A := IsScalarTower.of_algebraMap_eq' <| by
    ext x
    exact (g.commutes x).symm
  letI : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).2 hg_inj
  have htrdeg : Algebra.trdeg F A = s := by
    letI : Module.Finite S A := hg_fin
    letI : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
    have hzero : Algebra.trdeg S A = 0 := trdeg_eq_zero
    have hadd := lift_trdeg_add_eq F S A
    rw [hzero, Cardinal.lift_zero, add_zero] at hadd
    have hpoly : Algebra.trdeg F S = s := by
      simp [S]
    have hnat : s = (Algebra.trdeg F A).toNat := by
      have h := congrArg Cardinal.toNat hadd
      simpa [hpoly] using h
    have hfinite : Algebra.trdeg F A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
    exact (Cardinal.toNat_eq_iff_of_lt_aleph0 s hfinite).mp hnat.symm
  rw [hdim, htrdeg]
  constructor <;> intro h <;> exact_mod_cast h


theorem dim_locus {K : Type*} [Field K] [Algebra F K] (a : Fin m → K) (d : ℕ) :
    dim (locus F Ω a) = d ↔
      Algebra.trdeg F (Algebra.adjoin F (Set.range a)) = d := by
  classical
  let φ : MvPolynomial (Fin m) F →ₐ[F] K := MvPolynomial.aeval a
  let P : Ideal (MvPolynomial (Fin m) F) := RingHom.ker φ.toRingHom
  let A := MvPolynomial (Fin m) F ⧸ P
  let J : Ideal (MvPolynomial (Fin m) Ω) :=
    P.map (MvPolynomial.map (algebraMap F Ω))
  have hZ : locus F Ω a = MvPolynomial.zeroLocus Ω J := by
    ext x
    simp only [locus, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx q hq
      have hJ : J ≤ RingHom.ker (MvPolynomial.aeval (R := Ω) x).toRingHom := by
        change P.map (MvPolynomial.map (algebraMap F Ω)) ≤ _
        rw [Ideal.map_le_iff_le_comap]
        intro p hp
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hx p hp
      exact RingHom.mem_ker.mp (hJ hq)
    · intro hx p hp
      have hmap : MvPolynomial.map (algebraMap F Ω) p ∈ J :=
        Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap F Ω)) hp
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hx _ hmap
  have hvan : vanishingIdeal Ω (locus F Ω a) = J.radical := by
    rw [hZ]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
  have hrad : ringKrullDim (MvPolynomial (Fin m) Ω ⧸ J.radical) =
      ringKrullDim (MvPolynomial (Fin m) Ω ⧸ J) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  have hdim_base : dim (locus F Ω a) = ringKrullDim A := by
    rw [dim, hvan, hrad]
    let e : TensorProduct F Ω (MvPolynomial (Fin m) F) ≃ₐ[Ω]
        MvPolynomial (Fin m) Ω := MvPolynomial.algebraTensorAlgEquiv F Ω
    let inc : MvPolynomial (Fin m) F →ₐ[F]
        TensorProduct F Ω (MvPolynomial (Fin m) F) :=
      Algebra.TensorProduct.includeRight (R := F) (A := Ω)
    let coeff : F →ₐ[F] Ω :=
      { toRingHom := algebraMap F Ω
        commutes' := by intro x; simp }
    have hmap : MvPolynomial.mapAlgHom coeff =
        (e.restrictScalars F).toAlgHom.comp inc := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [e, inc, coeff, MvPolynomial.algebraTensorAlgEquiv_tmul]
    have hrestr : ((e.restrictScalars F).toAlgHom.comp inc).toRingHom =
        e.toRingHom.comp inc.toRingHom := by
      apply RingHom.ext
      intro p
      rfl
    have hmap' : MvPolynomial.map (algebraMap F Ω) =
        e.toRingHom.comp inc.toRingHom := by
      calc
        _ = ((e.restrictScalars F).toAlgHom.comp inc).toRingHom := by
          simpa [coeff] using congrArg (fun g : _ →ₐ[F] _ => g.toRingHom) hmap
        _ = _ := hrestr
    have hJ : J = Ideal.map e.toRingHom (P.map inc.toRingHom) := by
      change P.map (MvPolynomial.map (algebraMap F Ω)) = _
      rw [Ideal.map_map]
      exact congrArg (fun f => P.map f) hmap'
    let q := Algebra.TensorProduct.tensorQuotientEquiv
      (R := F) Ω (MvPolynomial (Fin m) F) Ω P
    let q₂ : (TensorProduct F Ω (MvPolynomial (Fin m) F) ⧸ P.map inc.toRingHom) ≃+*
        (MvPolynomial (Fin m) Ω ⧸ J) :=
      Ideal.quotientEquiv _ _ e.toRingEquiv hJ
    calc
      ringKrullDim (MvPolynomial (Fin m) Ω ⧸ J) =
          ringKrullDim (TensorProduct F Ω A) :=
        ringKrullDim_eq_of_ringEquiv (q.toRingEquiv.trans q₂).symm
      _ = ringKrullDim A :=
        TauCeti.ringKrullDim_tensorProduct_field_of_finiteType Ω A
  have hrange : φ.range = Algebra.adjoin F (Set.range a) := by
    simpa [φ] using (MvPolynomial.aeval_range (R := F) a)
  have hdim_range : ringKrullDim A = ringKrullDim (Algebra.adjoin F (Set.range a)) := by
    have h := ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange φ).toRingEquiv
    rw [hrange] at h
    exact h
  rw [hdim_base.trans hdim_range,
    ringKrullDim_eq_trdeg_of_fg (F := F) (A := Algebra.adjoin F (Set.range a)) d]

/-- V0c. Generic point: an `F`-irreducible closed set contained in the locus of `a` and
containing all polynomial relations of `a` is the locus. Concretely: if `V` is `F`-irreducible,
`V ⊆ locus a` and every `f ∈ I_F(V)` vanishes at `a`, then `V = locus a`. -/
theorem eq_locus_of_le {K : Type*} [Field K] [Algebra F K] (a : Fin m → K)
    {V : Set (Fin m → Ω)} (hV : IsIrredOver F Ω V) (hsub : V ⊆ locus F Ω a)
    (ha : ∀ f ∈ vanishingIdeal F V, MvPolynomial.aeval a f = 0) : V = locus F Ω a := by
  classical
  let φ : MvPolynomial (Fin m) F →ₐ[F] K := MvPolynomial.aeval a
  have hker_le : RingHom.ker φ.toRingHom ≤ vanishingIdeal F V := by
    intro f hf
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hxf : x ∈ locus F Ω a := hsub hx
    have hfx : f ∈ RingHom.ker φ.toRingHom := hf
    change x ∈ zeroLocus Ω (RingHom.ker φ.toRingHom) at hxf
    exact hxf f hfx
  have hvan_le : vanishingIdeal F V ≤ RingHom.ker φ.toRingHom := by
    intro f hf
    exact RingHom.mem_ker.mpr (ha f hf)
  have hideal : vanishingIdeal F V = RingHom.ker φ.toRingHom := le_antisymm hvan_le hker_le
  have hVeq : V = zeroLocus Ω (vanishingIdeal F V) := by
    obtain ⟨I, hI⟩ := hV.1
    rw [hI, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    apply Set.Subset.antisymm
    · intro x hx f hf
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
      have hpow := hx (f ^ n) hn
      have hpow' : (MvPolynomial.aeval x f) ^ n = 0 := by
        simpa only [map_pow] using hpow
      exact (eq_zero_of_pow_eq_zero hpow')
    · exact MvPolynomial.zeroLocus_anti_mono Ideal.le_radical
  rw [hVeq, hideal]
  rfl

/-- Helper for V0d: dimension of the zero locus of an ideal over `F`, viewed over an
algebraically closed extension `K`, equals the Krull dimension of `F[x]/I`. -/
private lemma dim_zeroLocus_eq_aux {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    [Algebra F K] {m : ℕ} (I : Ideal (MvPolynomial (Fin m) F)) :
    dim (zeroLocus K I) = ringKrullDim (MvPolynomial (Fin m) F ⧸ I) := by
  classical
  let R := MvPolynomial (Fin m) F
  let B := MvPolynomial (Fin m) K
  let φ : R →+* B := MvPolynomial.map (algebraMap F K)
  have hzero : zeroLocus K I = zeroLocus K (I.map φ) := by
    ext x
    change (∀ p ∈ I, (MvPolynomial.aeval (R := F) x) p = 0) ↔
      (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := K) x) p = 0)
    have hcomap : Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := F) x).toRingHom := by
      ext q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q]
    constructor
    · intro h p hp
      have hI : I ≤ Ideal.comap φ
          (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) := by
        rw [hcomap]
        exact h
      have hle : I.map φ ≤ RingHom.ker
          (MvPolynomial.aeval (R := K) x).toRingHom :=
        (Ideal.map_le_iff_le_comap).mpr hI
      exact hle hp
    · intro h q hq
      have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
      have hz := h (φ q) hmem
      rwa [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q] at hz
  have hrad : vanishingIdeal K (zeroLocus K I) = (I.map φ).radical := by
    rw [hzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) (I := I.map φ)
  let e1 : (R ⧸ I) ⊗[F] K ≃+* (R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K)) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := F) (S := F) (T := K) (A := R) I).toRingEquiv
  let ρ : R ⊗[F] K ≃+* B :=
    (Algebra.TensorProduct.comm F R K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv F K).toRingEquiv
  have hρ : ∀ q : R, ρ (algebraMap R (R ⊗[F] K) q) = φ q := by
    intro q
    change (MvPolynomial.algebraTensorAlgEquiv F K)
      ((Algebra.TensorProduct.comm F R K) (algebraMap R (R ⊗[F] K) q)) = φ q
    have h1 : algebraMap R (R ⊗[F] K) q = q ⊗ₜ[F] (1 : K) := rfl
    rw [h1, Algebra.TensorProduct.comm_tmul]
    rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) F K) ((1 : K) ⊗ₜ[F] q) =
        (1 : K) • MvPolynomial.map (algebraMap F K) q from
      MvPolynomial.algebraTensorAlgEquiv_tmul (R := F) (A := K) (σ := Fin m) (1 : K) q]
    simp [φ]
  have hmap' : ρ.toRingHom.comp (algebraMap R (R ⊗[F] K)) = φ := by
    apply RingHom.ext
    intro q
    exact hρ q
  have hmap : I.map φ = (I.map (algebraMap R (R ⊗[F] K))).map ρ := by
    rw [← hmap']
    exact (Ideal.map_map (algebraMap R (R ⊗[F] K)) ρ.toRingHom).symm
  let e2 : (R ⊗[F] K ⧸ I.map (algebraMap R (R ⊗[F] K))) ≃+* (B ⧸ I.map φ) :=
    Ideal.quotientEquiv (I.map (algebraMap R (R ⊗[F] K))) (I.map φ) ρ hmap
  have hdim : ringKrullDim (B ⧸ I.map φ) = ringKrullDim (R ⧸ I) := by
    calc ringKrullDim (B ⧸ I.map φ)
        = ringKrullDim ((R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K))) :=
          (ringKrullDim_eq_of_ringEquiv e2).symm
      _ = ringKrullDim ((R ⧸ I) ⊗[F] K) :=
          (ringKrullDim_eq_of_ringEquiv e1).symm
      _ = ringKrullDim (K ⊗[F] (R ⧸ I)) :=
          ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm F (R ⧸ I) K).toRingEquiv
      _ = ringKrullDim (R ⧸ I) :=
          TauCeti.ringKrullDim_tensorProduct_field_of_finiteType K (R ⧸ I)
  have hrad_dim : ringKrullDim (B ⧸ (I.map φ).radical) = ringKrullDim (B ⧸ I.map φ) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  unfold dim
  rw [hrad, hrad_dim]
  exact hdim

/-- V0d. Dimension of an `F`-closed set does not depend on the algebraically closed field
(`F ⊆ Ω ⊆ Ω'`), and equals the Krull dimension of `F[x]/I_F(Z)` when `F` is perfect. -/
theorem dim_zeroLocus_eq (Ω' : Type*) [Field Ω'] [IsAlgClosed Ω'] [Algebra F Ω'] [Algebra Ω Ω']
    [IsScalarTower F Ω Ω'] (I : Ideal (MvPolynomial (Fin m) F)) :
    dim (zeroLocus Ω I) = dim (zeroLocus Ω' I) := by
  rw [dim_zeroLocus_eq_aux (K := Ω) I, dim_zeroLocus_eq_aux (K := Ω') I]

/-! ### Galois descent helpers for V8

The fixed-field and automorphism-extension lemmas are adapted from
`TauCeti.FieldTheory.IsAlgClosed.Automorphism` (Köck, *Belyi's theorem revisited*, §1; Lang,
*Algebra*, Chapter VIII, §1). -/

private theorem trans_basis_exists_ringEquiv_apply_aeval
    {R R' Ω Ω' : Type*} [CommRing R] [CommRing R'] [Field Ω] [Field Ω']
    [Algebra R Ω] [Algebra R' Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    {ι κ : Type*} {v : ι → Ω} {w : κ → Ω'}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R' w)
    (φ : MvPolynomial ι R ≃+* MvPolynomial κ R') :
    ∃ τ : Ω ≃+* Ω', ∀ p, τ (aeval v p) = aeval w (φ p) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R' (Set.range w) :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans hw.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω' e, fun p ↦ ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω' e (hv.1.aevalEquiv p)
  simpa [e] using h

private theorem trans_basis_exists_ringEquiv_comp_algebraMap
    {R R' Ω Ω' : Type*} [CommRing R] [CommRing R'] [Field Ω] [Field Ω']
    [Algebra R Ω] [Algebra R' Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    {ι κ : Type*} {v : ι → Ω} {w : κ → Ω'}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R' w) (σ : R ≃+* R')
    (e : ι ≃ κ) :
    ∃ τ : Ω ≃+* Ω', (τ : Ω →+* Ω').comp (algebraMap R Ω) = (algebraMap R' Ω').comp σ ∧
      ∀ i, τ (v i) = w (e i) := by
  obtain ⟨τ, hτ⟩ := trans_basis_exists_ringEquiv_apply_aeval hv hw
    ((mapEquiv ι σ).trans (renameEquiv R' e).toRingEquiv)
  refine ⟨τ, RingHom.ext fun r ↦ ?_, fun i ↦ ?_⟩
  · simpa using hτ (C r)
  · simpa using hτ (X i)

private theorem ringEquiv_exists_extension
    {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]
    [FaithfulSMul R Ω] (σ : R ≃+* R) :
    ∃ τ : Ω ≃+* Ω, ∀ r, τ (algebraMap R Ω r) = algebraMap R Ω (σ r) := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' R Ω
  obtain ⟨τ, hτ, -⟩ := trans_basis_exists_ringEquiv_comp_algebraMap hv hv σ (Equiv.refl ι)
  exact ⟨τ, RingHom.congr_fun hτ⟩

private theorem algEquiv_exists_extension
    {K R Ω : Type*} [CommRing K] [CommRing R] [Field Ω]
    [Algebra K R] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω] [FaithfulSMul R Ω]
    [IsAlgClosed Ω] (σ : R ≃ₐ[K] R) :
    ∃ τ : Ω ≃ₐ[K] Ω, ∀ r, τ (algebraMap R Ω r) = algebraMap R Ω (σ r) := by
  obtain ⟨τ, hτ⟩ := ringEquiv_exists_extension (Ω := Ω) σ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun k ↦ ?_, hτ⟩
  rw [IsScalarTower.algebraMap_apply K R Ω, hτ]
  exact congrArg (algebraMap R Ω) (σ.commutes k)

private theorem transcendental_exists_algEquiv_apply_eq_add_one
    {K Ω : Type*} [CommRing K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {x : Ω} (hx : Transcendental K x) :
    ∃ τ : Ω ≃ₐ[K] Ω, τ x = x + 1 := by
  classical
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (s := {x})
    ((algebraicIndependent_singleton_iff ⟨x, Set.mem_singleton x⟩).2 hx)
  let i : s := ⟨x, hxs (Set.mem_singleton x)⟩
  let φ : MvPolynomial s K ≃ₐ[K] MvPolynomial s K :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval (Function.update X i (X i + 1)))
      (MvPolynomial.aeval (Function.update X i (X i - 1)))
      (algHom_ext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj <;> simp [Function.update_of_ne, *])
      (algHom_ext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj <;> simp [Function.update_of_ne, *])
  obtain ⟨τ, hτ⟩ := trans_basis_exists_ringEquiv_apply_aeval hs hs φ.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun r ↦ by simpa [φ] using hτ (C r), ?_⟩
  simpa [φ, i] using hτ (X i)

private theorem exists_algebraMap_eq_of_fixed [PerfectField F]
    (x : Ω) (hx : ∀ τ : Ω ≃ₐ[F] Ω, τ x = x) :
    ∃ f : F, algebraMap F Ω f = x := by
  by_cases halg : IsAlgebraic F x
  · let A := algebraicClosure F Ω
    let y : A := ⟨x, mem_algebraicClosure_iff.2 halg⟩
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y).2 fun f ↦ by
      obtain ⟨τ, hτ⟩ := algEquiv_exists_extension (K := F) (R := A) (Ω := Ω) f
      exact Subtype.ext ((hτ y).symm.trans (hx τ))
    refine ⟨k, ?_⟩
    have hk' := congrArg (algebraMap A Ω) hk
    simpa [y] using hk'
  · obtain ⟨τ, hτ⟩ := transcendental_exists_algEquiv_apply_eq_add_one (K := F) (Ω := Ω) halg
    have hfix := hx τ
    rw [hτ] at hfix
    have hzero : (1 : Ω) = 0 := by
      have h : x + 1 = x + 0 := by simpa using hfix
      exact add_left_cancel h
    exact absurd hzero one_ne_zero

theorem invariant_subspace_eq_span_fixed [PerfectField F] {S : Type*} [Fintype S]
    (W : Submodule Ω (S → Ω))
    (hW : ∀ τ : Ω ≃ₐ[F] Ω, ∀ w ∈ W, (fun s => τ (w s)) ∈ W) :
    W = Submodule.span Ω ((fun x : S → F => fun s => algebraMap F Ω (x s)) ''
      {x : S → F | (fun s => algebraMap F Ω (x s)) ∈ W}) := by
  classical
  let eval : S → Module.Dual Ω W := fun s =>
    (LinearMap.proj (R := Ω) (φ := fun _ : S => Ω) s).comp W.subtype
  have hspan_eval : Submodule.span Ω (Set.range eval) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    let coeff : S → Ω := fun s => g (Pi.single s (1 : Ω))
    have hxsplit : ∀ x : (S → Ω), x = ∑ s : S, x s • Pi.single s (1 : Ω) := by
      intro x
      funext t
      simp [Pi.single_apply, Finset.sum_apply]
    have hgeq : g = ∑ s : S, coeff s •
        (LinearMap.proj (R := Ω) (φ := fun _ : S => Ω) s) := by
      apply LinearMap.ext
      intro x
      rw [hxsplit x]
      simp [coeff, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply,
        smul_eq_mul]
    have hf_eq : f = ∑ s : S, coeff s • eval s := by
      calc f = g.comp W.subtype := hg.symm
        _ = (∑ s : S, coeff s •
              (LinearMap.proj (R := Ω) (φ := fun _ : S => Ω) s)).comp W.subtype := by
              rw [hgeq]
        _ = ∑ s : S, coeff s • eval s := by
              apply LinearMap.ext
              intro w
              simp [eval, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [hf_eq]
    refine Submodule.sum_mem _ fun s _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨κ, a, ha_inj, hspan_a, hli⟩ := exists_linearIndependent' Ω eval
  haveI : Fintype κ := Fintype.ofInjective a ha_inj
  have hspan_top : Submodule.span Ω (Set.range (eval ∘ a)) = ⊤ := hspan_a.trans hspan_eval
  let bD : Module.Basis κ Ω (Module.Dual Ω W) := Module.Basis.mk hli hspan_top.ge
  have hbD : ∀ j : κ, bD j = eval (a j) := fun j => by
    simpa [bD] using Module.Basis.mk_apply (v := eval ∘ a) hli hspan_top.ge j
  let c : S → κ → Ω := fun s j => bD.repr (eval s) j
  have hc_rel : ∀ s (w : W), (w : S → Ω) s = ∑ j, c s j * (w : S → Ω) (a j) := by
    intro s w
    have h := congrArg (fun φ : Module.Dual Ω W => φ w) (bD.sum_repr (eval s))
    have hrhs : (eval s) w = (w : S → Ω) s := rfl
    rw [hrhs] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hbD, c, smul_eq_mul] at h
    exact h.symm
  have hfixed : ∀ (τ : Ω ≃ₐ[F] Ω) (s : S) (j : κ), τ (c s j) = c s j := by
    intro τ s j
    let τW : W → W := fun w =>
      ⟨fun t => τ ((w : S → Ω) t), hW τ (w : S → Ω) w.property⟩
    have hsurj : Function.Surjective τW := by
      intro u
      let u' : W := ⟨fun t => τ.symm ((u : S → Ω) t),
        hW τ.symm (u : S → Ω) u.property⟩
      refine ⟨u', ?_⟩
      apply Subtype.ext
      funext t
      simp [τW, u']
    have hzero_w : ∀ w : W,
        ∑ k : κ, (τ (c s k) - c s k) * τ ((w : S → Ω) (a k)) = 0 := by
      intro w
      have h1 : τ ((w : S → Ω) s) =
          ∑ k : κ, τ (c s k) * τ ((w : S → Ω) (a k)) := by
        have h := congrArg τ (hc_rel s w)
        simpa [map_sum, map_mul] using h
      have h2 : τ ((w : S → Ω) s) =
          ∑ k : κ, c s k * τ ((w : S → Ω) (a k)) := by
        have h := hc_rel s (τW w)
        simpa [τW] using h
      have hsub : (∑ k : κ, τ (c s k) * τ ((w : S → Ω) (a k))) -
          (∑ k : κ, c s k * τ ((w : S → Ω) (a k))) = 0 := by
        rw [← h1, ← h2, sub_self]
      calc ∑ k : κ, (τ (c s k) - c s k) * τ ((w : S → Ω) (a k))
          = (∑ k : κ, τ (c s k) * τ ((w : S → Ω) (a k))) -
              (∑ k : κ, c s k * τ ((w : S → Ω) (a k))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := hsub
    have hzero_u : ∀ u : W,
        ∑ k : κ, (τ (c s k) - c s k) * (u : S → Ω) (a k) = 0 := by
      intro u
      obtain ⟨w, rfl⟩ := hsurj u
      simpa [τW] using hzero_w w
    have hfun : (∑ k : κ, (τ (c s k) - c s k) • eval (a k)) = 0 := by
      apply LinearMap.ext
      intro u
      simpa [eval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hzero_u u
    have hcoeff := (Fintype.linearIndependent_iff.mp hli)
      (fun k : κ => τ (c s k) - c s k) hfun j
    exact sub_eq_zero.mp hcoeff
  have hcF : ∀ s j, ∃ f : F, algebraMap F Ω f = c s j := fun s j =>
    exists_algebraMap_eq_of_fixed (c s j) (fun τ => hfixed τ s j)
  let d : S → κ → F := fun s j => Classical.choose (hcF s j)
  have hd : ∀ s j, algebraMap F Ω (d s j) = c s j := fun s j =>
    Classical.choose_spec (hcF s j)
  have hc_self : ∀ k j : κ, c (a k) j = if k = j then 1 else 0 := by
    intro k j
    have hrepr := bD.repr_self k
    have hval : (bD.repr (eval (a k)) j) = (Finsupp.single k (1 : Ω)) j := by
      rw [← hbD k, hrepr]
    simpa [c, Finsupp.single_apply] using hval
  have hmem_of_rel : ∀ x : S → Ω,
      (∀ s, x s = ∑ j, c s j * x (a j)) → x ∈ W := by
    intro x hx
    let R : W →ₗ[Ω] (κ → Ω) :=
      { toFun := fun w j => (w : S → Ω) (a j)
        map_add' := by intro w1 w2; funext j; simp
        map_smul' := by intro r w; funext j; simp [smul_eq_mul] }
    have hRinj : Function.Injective R := by
      intro w1 w2 h
      apply Subtype.ext
      funext s
      have hcoords : ∀ j, (w1 : S → Ω) (a j) = (w2 : S → Ω) (a j) := fun j => congrFun h j
      rw [hc_rel s w1, hc_rel s w2]
      exact Finset.sum_congr rfl fun j _ => by rw [hcoords j]
    have hfin : Module.finrank Ω W = Module.finrank Ω (κ → Ω) := by
      rw [Module.finrank_fintype_fun_eq_card]
      calc Module.finrank Ω W = Module.finrank Ω (Module.Dual Ω W) :=
            (Subspace.dual_finrank_eq (K := Ω) (V := W)).symm
        _ = Fintype.card κ := Module.finrank_eq_card_basis bD
    have hrange : LinearMap.range R = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hRinj, hfin]
    obtain ⟨w, hw⟩ : ∃ w : W, R w = fun j => x (a j) := by
      have hy : (fun j => x (a j)) ∈ LinearMap.range R := by
        rw [hrange]
        trivial
      exact hy
    have hwfun : x = (w : S → Ω) := by
      funext s
      calc x s = ∑ j, c s j * x (a j) := hx s
        _ = ∑ j, c s j * (w : S → Ω) (a j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show (w : S → Ω) (a j) = x (a j) from congrFun hw j]
        _ = (w : S → Ω) s := (hc_rel s w).symm
    rw [hwfun]
    exact w.property
  let colF : κ → S → F := fun j s => d s j
  let colΩ : κ → S → Ω := fun j s => algebraMap F Ω (d s j)
  have hcolΩ_eq : ∀ j s, colΩ j s = c s j := fun j s => hd s j
  have hcol_mem : ∀ j, colΩ j ∈ W := by
    intro j
    apply hmem_of_rel
    intro s
    calc colΩ j s = c s j := hcolΩ_eq j s
      _ = ∑ k : κ, c s k * (if k = j then (1 : Ω) else 0) := by
          symm
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk
            simp [hk]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = ∑ k : κ, c s k * colΩ j (a k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [show colΩ j (a k) = c (a k) j from hcolΩ_eq j (a k), hc_self k j]
  have hcolSF : ∀ j, colF j ∈ {x : S → F | (fun s => algebraMap F Ω (x s)) ∈ W} := by
    intro j
    exact hcol_mem j
  have hW_le : W ≤ Submodule.span Ω ((fun x : S → F => fun s => algebraMap F Ω (x s)) ''
      {x : S → F | (fun s => algebraMap F Ω (x s)) ∈ W}) := by
    intro w hw
    have hdecomp : w = ∑ j : κ, w (a j) • colΩ j := by
      funext s
      have hrel := hc_rel s (⟨w, hw⟩ : W)
      calc w s = ∑ j : κ, c s j * w (a j) := by simpa using hrel
        _ = ∑ j : κ, w (a j) * c s j := by
            refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = (∑ j : κ, w (a j) • colΩ j) s := by
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcolΩ_eq]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨colF j, hcolSF j, rfl⟩
  apply le_antisymm hW_le
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

private lemma basisRestrictSupport_val {R : Type*} [CommRing R] {σ : Type*}
    {H : ℕ} (i : {n : σ →₀ ℕ // (n.sum fun _ e => e) ≤ H}) :
    ((MvPolynomial.basisRestrictSupport (R := R)
      (s := {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ H})) i : MvPolynomial σ R) =
      MvPolynomial.monomial i.1 1 := by
  classical
  let b := MvPolynomial.basisRestrictSupport (R := R)
    (s := {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ H})
  have hmem : MvPolynomial.monomial i.1 (1 : R) ∈
      MvPolynomial.restrictSupport R {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ H} := by
    rw [MvPolynomial.monomial_mem_restrictSupport]
    exact Or.inl i.2
  let q : MvPolynomial.restrictSupport R {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ H} :=
    ⟨MvPolynomial.monomial i.1 1, hmem⟩
  have hq : q = b i := by
    apply b.repr.injective
    rw [Module.Basis.repr_self]
    ext j
    change (q.1.coeff j.1 : R) = (Finsupp.single i 1) j
    simp only [q, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · have hval : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]
  exact congrArg Subtype.val hq.symm

/-- V8 (= V5b, first part). Galois descent: for perfect `F` and `Z` closed over `F`, the
polynomials over `Ω` of degree `≤ H` vanishing on `Z` are spanned by polynomials over `F`. -/
theorem span_vanishing_le_of_perfect [PerfectField F] {Z : Set (Fin m → Ω)}
    (hZ : IsClosedOver F Ω Z) (H : ℕ) :
    Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩ restrictTotalDegree (Fin m) F H)) =
      (vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω H := by
  classical
  let T : Set (Fin m →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ H}
  let S := {n : Fin m →₀ ℕ // n ∈ T}
  let bF : Module.Basis S F (restrictTotalDegree (Fin m) F H) :=
    MvPolynomial.basisRestrictSupport (R := F) (s := T)
  let bΩ : Module.Basis S Ω (restrictTotalDegree (Fin m) Ω H) :=
    MvPolynomial.basisRestrictSupport (R := Ω) (s := T)
  haveI : Fintype S := FiniteDimensional.fintypeBasisIndex bΩ
  let coordF : restrictTotalDegree (Fin m) F H ≃ₗ[F] (S → F) := bF.equivFun
  let coordΩ : restrictTotalDegree (Fin m) Ω H ≃ₗ[Ω] (S → Ω) := bΩ.equivFun
  have hbF_monomial : ∀ i : S, (bF i).1 = MvPolynomial.monomial i.1 1 :=
    fun i => basisRestrictSupport_val (R := F) (H := H) i
  have hbΩ_monomial : ∀ i : S, (bΩ i).1 = MvPolynomial.monomial i.1 1 :=
    fun i => basisRestrictSupport_val (R := Ω) (H := H) i
  have haeval_τ : ∀ (τ : Ω ≃ₐ[F] Ω) (z : Fin m → Ω) (f : MvPolynomial (Fin m) F),
      MvPolynomial.aeval (R := F) (fun i => τ (z i)) f =
        τ (MvPolynomial.aeval (R := F) z f) := by
    intro τ z f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]
  have haeval_map_τ : ∀ (τ : Ω ≃ₐ[F] Ω) (q : MvPolynomial (Fin m) Ω) (z : Fin m → Ω),
      MvPolynomial.aeval (R := Ω) (fun i => τ (z i))
          (MvPolynomial.map τ.toRingHom q) =
        τ (MvPolynomial.aeval (R := Ω) z q) := by
    intro τ q z
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]
  have hτZ : ∀ τ : Ω ≃ₐ[F] Ω, ∀ z, z ∈ Z → (fun i => τ (z i)) ∈ Z := by
    intro τ z hz
    obtain ⟨I, hZI⟩ := hZ
    rw [hZI, MvPolynomial.mem_zeroLocus_iff] at hz ⊢
    intro f hf
    have h := haeval_τ τ z f
    rw [h]
    rw [hz f hf, map_zero]
  have hmap_degree : ∀ (f : MvPolynomial (Fin m) F),
      (MvPolynomial.map (algebraMap F Ω) f).totalDegree ≤ f.totalDegree := by
    intro f
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    exact Finset.sup_mono (MvPolynomial.support_map_subset (f := algebraMap F Ω) f)
  let Wpol : Submodule Ω (restrictTotalDegree (Fin m) Ω H) :=
    Submodule.comap (restrictTotalDegree (Fin m) Ω H).subtype
      ((vanishingIdeal Ω Z).restrictScalars Ω)
  let Wcoord : Submodule Ω (S → Ω) := Wpol.map coordΩ.toLinearMap
  let cmap : (S → F) → (S → Ω) := fun x s => algebraMap F Ω (x s)
  have hWstable : ∀ τ : Ω ≃ₐ[F] Ω, ∀ w ∈ Wcoord,
      (fun s => τ (w s)) ∈ Wcoord := by
    intro τ w hw
    rw [Submodule.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    have hpV : p.1 ∈ vanishingIdeal Ω Z := by
      exact (show p.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hp)
    have hpDeg : p.1.totalDegree ≤ H :=
      (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) p.1).mp p.2
    let qpoly : MvPolynomial (Fin m) Ω := MvPolynomial.map τ.toRingHom p.1
    have hqdeg : qpoly.totalDegree ≤ H := by
      exact (MvPolynomial.totalDegree_le_of_support_subset
        (MvPolynomial.support_map_subset (f := τ.toRingHom) p.1)).trans hpDeg
    let q : restrictTotalDegree (Fin m) Ω H :=
      ⟨qpoly, (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) qpoly).mpr hqdeg⟩
    have hqV : q.1 ∈ vanishingIdeal Ω Z := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hz' : (fun i => τ.symm (z i)) ∈ Z := hτZ τ.symm z hz
      have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hpV)
        (fun i => τ.symm (z i)) hz'
      have hmap := haeval_map_τ τ p.1 (fun i => τ.symm (z i))
      have hcoord : (fun i => τ (τ.symm (z i))) = z := by
        funext i; simp
      rw [hcoord, hzero, map_zero] at hmap
      exact hmap
    have hq_mem_Wpol : q ∈ Wpol := by
      exact (show q.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hqV)
    have hsum_p : p.1 = ∑ i : S, coordΩ p i • (bΩ i).1 := by
      have h := congrArg Subtype.val (bΩ.sum_equivFun p)
      dsimp only [coordΩ] at h ⊢
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
    have hsum_q : q.1 = ∑ i : S, τ (coordΩ p i) • (bΩ i).1 := by
      calc q.1 = MvPolynomial.map τ.toRingHom p.1 := rfl
        _ = MvPolynomial.map τ.toRingHom (∑ i : S, coordΩ p i • (bΩ i).1) := by rw [hsum_p]
        _ = ∑ i : S, τ (coordΩ p i) • (bΩ i).1 := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
                MvPolynomial.map_C]
              congr 1
              rw [hbΩ_monomial i, MvPolynomial.map_monomial]
              simp
    have hsubeq : q = ∑ i : S, τ (coordΩ p i) • bΩ i := by
      apply Subtype.ext
      simpa using hsum_q
    have hcoord_q : coordΩ q = fun s => τ (coordΩ p s) := by
      funext s
      have hbasis : ∀ i s : S, coordΩ (bΩ i) s = if i = s then (1 : Ω) else 0 := by
        intro i s
        simpa [coordΩ] using Module.Basis.equivFun_self bΩ i s
      calc coordΩ q s = coordΩ (∑ i : S, τ (coordΩ p i) • bΩ i) s := by rw [hsubeq]
        _ = ∑ i : S, τ (coordΩ p i) * coordΩ (bΩ i) s := by
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = τ (coordΩ p s) := by
            rw [Finset.sum_eq_single s]
            · simp [hbasis]
            · intro i _ his; simp [hbasis, his]
            · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [Submodule.mem_map]
    refine ⟨q, hq_mem_Wpol, hcoord_q⟩
  have hdesc : Wcoord = Submodule.span Ω (cmap '' {x : S → F | cmap x ∈ Wcoord}) := by
    have h := invariant_subspace_eq_span_fixed (F := F) (Ω := Ω) (S := S) Wcoord hWstable
    simpa [cmap] using h
  -- Compatibility of the two coordinate systems with coefficient extension.
  have compat : ∀ (fT : restrictTotalDegree (Fin m) F H)
      (fΩT : restrictTotalDegree (Fin m) Ω H),
      fΩT.1 = MvPolynomial.map (algebraMap F Ω) fT.1 →
      coordΩ fΩT = fun s => algebraMap F Ω (coordF fT s) := by
    intro fT fΩT hval
    have hsumF : fT.1 = ∑ i : S, coordF fT i • (bF i).1 := by
      have h := congrArg Subtype.val (bF.sum_equivFun fT)
      dsimp only [coordF] at h ⊢
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
    have hsumΩ : fΩT.1 = ∑ i : S, algebraMap F Ω (coordF fT i) • (bΩ i).1 := by
      rw [hval, hsumF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc MvPolynomial.map (algebraMap F Ω) (coordF fT i • (bF i).1)
          = MvPolynomial.map (algebraMap F Ω)
              (MvPolynomial.C (coordF fT i) * (bF i).1) := by
                rw [MvPolynomial.smul_eq_C_mul]
        _ = MvPolynomial.C (algebraMap F Ω (coordF fT i)) *
              MvPolynomial.map (algebraMap F Ω) (bF i).1 := by
                rw [map_mul, MvPolynomial.map_C]
        _ = algebraMap F Ω (coordF fT i) • (bΩ i).1 := by
                rw [MvPolynomial.C_mul']
                congr 1
                rw [hbF_monomial i, hbΩ_monomial i, MvPolynomial.map_monomial]
                simp
    have hsubeq : fΩT = ∑ i : S, algebraMap F Ω (coordF fT i) • bΩ i := by
      apply Subtype.ext
      simpa using hsumΩ
    funext s
    have hbasis : ∀ i s : S, coordΩ (bΩ i) s = if i = s then (1 : Ω) else 0 := by
      intro i s
      simpa [coordΩ] using Module.Basis.equivFun_self bΩ i s
    calc coordΩ fΩT s = coordΩ (∑ i : S, algebraMap F Ω (coordF fT i) • bΩ i) s := by
          rw [hsubeq]
      _ = ∑ i : S, algebraMap F Ω (coordF fT i) * coordΩ (bΩ i) s := by
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = algebraMap F Ω (coordF fT s) := by
          rw [Finset.sum_eq_single s]
          · simp [hbasis]
          · intro i _ his; simp [hbasis, his]
          · intro hs; exact absurd (Finset.mem_univ s) hs
  let WFset : Set (MvPolynomial (Fin m) F) :=
    (vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩
      (restrictTotalDegree (Fin m) F H : Set (MvPolynomial (Fin m) F))
  let J : Submodule Ω (MvPolynomial (Fin m) Ω) :=
    (vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω H
  have hJle : Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) ≤ J := by
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨hfV, hfDeg⟩, rfl⟩
    constructor
    · change MvPolynomial.map (algebraMap F Ω) f ∈ vanishingIdeal Ω Z
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hfz := (MvPolynomial.mem_vanishingIdeal_iff.mp hfV) z hz
      have hmap_eval : MvPolynomial.aeval (R := Ω) z
          (MvPolynomial.map (algebraMap F Ω) f) =
            MvPolynomial.aeval (R := F) z f := by
        simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [hmap_eval]
      exact hfz
    · change MvPolynomial.map (algebraMap F Ω) f ∈ restrictTotalDegree (Fin m) Ω H
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hfd : f.totalDegree ≤ H :=
        (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) f).mp hfDeg
      exact (hmap_degree f).trans hfd
  have hJge : J ≤ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) := by
    intro g hg
    have hgV : g ∈ vanishingIdeal Ω Z := hg.1
    have hgDeg : g ∈ restrictTotalDegree (Fin m) Ω H := hg.2
    let gT : restrictTotalDegree (Fin m) Ω H := ⟨g, hgDeg⟩
    have hgT_Wpol : gT ∈ Wpol := by
      exact (show gT.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hgV)
    have hgT_coord : coordΩ gT ∈ Wcoord := by
      rw [Submodule.mem_map]
      exact ⟨gT, hgT_Wpol, rfl⟩
    -- The target submodule lifted to the degree-bounded polynomials.
    let Target : Submodule Ω (MvPolynomial (Fin m) Ω) :=
      Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset)
    let Tsub : Submodule Ω (restrictTotalDegree (Fin m) Ω H) :=
      Submodule.comap (restrictTotalDegree (Fin m) Ω H).subtype Target
    have himage : cmap '' {x : S → F | cmap x ∈ Wcoord} ⊆ Tsub.map coordΩ.toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      let fT : restrictTotalDegree (Fin m) F H := coordF.symm x
      have hx_eq : x = coordF fT := by
        change x = coordF (coordF.symm x)
        exact (coordF.apply_symm_apply x).symm
      have hcmap_W : cmap x ∈ Wcoord := hx
      change cmap x ∈ Wpol.map coordΩ.toLinearMap at hcmap_W
      rw [Submodule.mem_map] at hcmap_W
      obtain ⟨p, hp, hp_eq⟩ := hcmap_W
      have hfdeg : fT.1.totalDegree ≤ H :=
        (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) fT.1).mp fT.2
      let fΩT : restrictTotalDegree (Fin m) Ω H :=
        ⟨MvPolynomial.map (algebraMap F Ω) fT.1,
          (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) _).mpr
            ((hmap_degree fT.1).trans hfdeg)⟩
      have hcompat_f : coordΩ fΩT = cmap x := by
        have hc := compat fT fΩT rfl
        simpa [cmap, hx_eq] using hc
      have heq : p = fΩT := by
        apply coordΩ.injective
        exact hp_eq.trans hcompat_f.symm
      have hmapV : fΩT.1 ∈ vanishingIdeal Ω Z := by
        have hpv : p.1 ∈ vanishingIdeal Ω Z :=
          (show p.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hp)
        rw [heq] at hpv
        exact hpv
      have hfV : fT.1 ∈ vanishingIdeal F Z := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro z hz
        have hz0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmapV) z hz
        have hmap_eval : MvPolynomial.aeval (R := Ω) z
            (MvPolynomial.map (algebraMap F Ω) fT.1) =
              MvPolynomial.aeval (R := F) z fT.1 := by
          simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        rw [hmap_eval] at hz0
        exact hz0
      have hf_WF : fT.1 ∈ WFset := by
        exact ⟨hfV, (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) fT.1).mpr hfdeg⟩
      have hfΩT_Tsub : fΩT ∈ Tsub := by
        show fΩT.1 ∈ Target
        exact Submodule.subset_span ⟨fT.1, hf_WF, rfl⟩
      change cmap x ∈ Tsub.map coordΩ.toLinearMap
      refine Submodule.mem_map.mpr ⟨fΩT, hfΩT_Tsub, ?_⟩
      exact hcompat_f
    have hcoord_in : coordΩ gT ∈ Tsub.map coordΩ.toLinearMap := by
      have hmem := hdesc ▸ hgT_coord
      exact (Submodule.span_le.mpr himage) hmem
    rw [Submodule.mem_map] at hcoord_in
    obtain ⟨p, hpT, hp_eq⟩ := hcoord_in
    have hpg : p = gT := coordΩ.injective hp_eq
    have hgT_Tsub : gT ∈ Tsub := by
      rw [← hpg]; exact hpT
    exact hgT_Tsub
  have hJe : Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) = J :=
    le_antisymm hJle hJge
  simpa [WFset, J] using hJe

/-- Galois descent for low degree polynomials vanishing on an automorphism-stable set. -/
theorem span_vanishing_le_of_aut_stable [PerfectField F] {Z : Set (Fin m → Ω)}
    (hZ : ∀ τ : Ω ≃ₐ[F] Ω, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z) (H : ℕ) :
    Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩ restrictTotalDegree (Fin m) F H)) =
      (vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω H := by
  classical
  let T : Set (Fin m →₀ ℕ) := {n | (n.sum fun _ e => e) ≤ H}
  let S := {n : Fin m →₀ ℕ // n ∈ T}
  let bF : Module.Basis S F (restrictTotalDegree (Fin m) F H) :=
    MvPolynomial.basisRestrictSupport (R := F) (s := T)
  let bΩ : Module.Basis S Ω (restrictTotalDegree (Fin m) Ω H) :=
    MvPolynomial.basisRestrictSupport (R := Ω) (s := T)
  haveI : Fintype S := FiniteDimensional.fintypeBasisIndex bΩ
  let coordF : restrictTotalDegree (Fin m) F H ≃ₗ[F] (S → F) := bF.equivFun
  let coordΩ : restrictTotalDegree (Fin m) Ω H ≃ₗ[Ω] (S → Ω) := bΩ.equivFun
  have hbF_monomial : ∀ i : S, (bF i).1 = MvPolynomial.monomial i.1 1 :=
    fun i => basisRestrictSupport_val (R := F) (H := H) i
  have hbΩ_monomial : ∀ i : S, (bΩ i).1 = MvPolynomial.monomial i.1 1 :=
    fun i => basisRestrictSupport_val (R := Ω) (H := H) i
  have haeval_τ : ∀ (τ : Ω ≃ₐ[F] Ω) (z : Fin m → Ω) (f : MvPolynomial (Fin m) F),
      MvPolynomial.aeval (R := F) (fun i => τ (z i)) f =
        τ (MvPolynomial.aeval (R := F) z f) := by
    intro τ z f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]
  have haeval_map_τ : ∀ (τ : Ω ≃ₐ[F] Ω) (q : MvPolynomial (Fin m) Ω) (z : Fin m → Ω),
      MvPolynomial.aeval (R := Ω) (fun i => τ (z i))
          (MvPolynomial.map τ.toRingHom q) =
        τ (MvPolynomial.aeval (R := Ω) z q) := by
    intro τ q z
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]
  have hτZ := hZ
  have hmap_degree : ∀ (f : MvPolynomial (Fin m) F),
      (MvPolynomial.map (algebraMap F Ω) f).totalDegree ≤ f.totalDegree := by
    intro f
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    exact Finset.sup_mono (MvPolynomial.support_map_subset (f := algebraMap F Ω) f)
  let Wpol : Submodule Ω (restrictTotalDegree (Fin m) Ω H) :=
    Submodule.comap (restrictTotalDegree (Fin m) Ω H).subtype
      ((vanishingIdeal Ω Z).restrictScalars Ω)
  let Wcoord : Submodule Ω (S → Ω) := Wpol.map coordΩ.toLinearMap
  let cmap : (S → F) → (S → Ω) := fun x s => algebraMap F Ω (x s)
  have hWstable : ∀ τ : Ω ≃ₐ[F] Ω, ∀ w ∈ Wcoord,
      (fun s => τ (w s)) ∈ Wcoord := by
    intro τ w hw
    rw [Submodule.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    have hpV : p.1 ∈ vanishingIdeal Ω Z := by
      exact (show p.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hp)
    have hpDeg : p.1.totalDegree ≤ H :=
      (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) p.1).mp p.2
    let qpoly : MvPolynomial (Fin m) Ω := MvPolynomial.map τ.toRingHom p.1
    have hqdeg : qpoly.totalDegree ≤ H := by
      exact (MvPolynomial.totalDegree_le_of_support_subset
        (MvPolynomial.support_map_subset (f := τ.toRingHom) p.1)).trans hpDeg
    let q : restrictTotalDegree (Fin m) Ω H :=
      ⟨qpoly, (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) qpoly).mpr hqdeg⟩
    have hqV : q.1 ∈ vanishingIdeal Ω Z := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hz' : (fun i => τ.symm (z i)) ∈ Z := hτZ τ.symm z hz
      have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hpV)
        (fun i => τ.symm (z i)) hz'
      have hmap := haeval_map_τ τ p.1 (fun i => τ.symm (z i))
      have hcoord : (fun i => τ (τ.symm (z i))) = z := by
        funext i; simp
      rw [hcoord, hzero, map_zero] at hmap
      exact hmap
    have hq_mem_Wpol : q ∈ Wpol := by
      exact (show q.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hqV)
    have hsum_p : p.1 = ∑ i : S, coordΩ p i • (bΩ i).1 := by
      have h := congrArg Subtype.val (bΩ.sum_equivFun p)
      dsimp only [coordΩ] at h ⊢
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
    have hsum_q : q.1 = ∑ i : S, τ (coordΩ p i) • (bΩ i).1 := by
      calc q.1 = MvPolynomial.map τ.toRingHom p.1 := rfl
        _ = MvPolynomial.map τ.toRingHom (∑ i : S, coordΩ p i • (bΩ i).1) := by rw [hsum_p]
        _ = ∑ i : S, τ (coordΩ p i) • (bΩ i).1 := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul,
                MvPolynomial.map_C]
              congr 1
              rw [hbΩ_monomial i, MvPolynomial.map_monomial]
              simp
    have hsubeq : q = ∑ i : S, τ (coordΩ p i) • bΩ i := by
      apply Subtype.ext
      simpa using hsum_q
    have hcoord_q : coordΩ q = fun s => τ (coordΩ p s) := by
      funext s
      have hbasis : ∀ i s : S, coordΩ (bΩ i) s = if i = s then (1 : Ω) else 0 := by
        intro i s
        simpa [coordΩ] using Module.Basis.equivFun_self bΩ i s
      calc coordΩ q s = coordΩ (∑ i : S, τ (coordΩ p i) • bΩ i) s := by rw [hsubeq]
        _ = ∑ i : S, τ (coordΩ p i) * coordΩ (bΩ i) s := by
            simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = τ (coordΩ p s) := by
            rw [Finset.sum_eq_single s]
            · simp [hbasis]
            · intro i _ his; simp [hbasis, his]
            · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [Submodule.mem_map]
    refine ⟨q, hq_mem_Wpol, hcoord_q⟩
  have hdesc : Wcoord = Submodule.span Ω (cmap '' {x : S → F | cmap x ∈ Wcoord}) := by
    have h := invariant_subspace_eq_span_fixed (F := F) (Ω := Ω) (S := S) Wcoord hWstable
    simpa [cmap] using h
  -- Compatibility of the two coordinate systems with coefficient extension.
  have compat : ∀ (fT : restrictTotalDegree (Fin m) F H)
      (fΩT : restrictTotalDegree (Fin m) Ω H),
      fΩT.1 = MvPolynomial.map (algebraMap F Ω) fT.1 →
      coordΩ fΩT = fun s => algebraMap F Ω (coordF fT s) := by
    intro fT fΩT hval
    have hsumF : fT.1 = ∑ i : S, coordF fT i • (bF i).1 := by
      have h := congrArg Subtype.val (bF.sum_equivFun fT)
      dsimp only [coordF] at h ⊢
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
    have hsumΩ : fΩT.1 = ∑ i : S, algebraMap F Ω (coordF fT i) • (bΩ i).1 := by
      rw [hval, hsumF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc MvPolynomial.map (algebraMap F Ω) (coordF fT i • (bF i).1)
          = MvPolynomial.map (algebraMap F Ω)
              (MvPolynomial.C (coordF fT i) * (bF i).1) := by
                rw [MvPolynomial.smul_eq_C_mul]
        _ = MvPolynomial.C (algebraMap F Ω (coordF fT i)) *
              MvPolynomial.map (algebraMap F Ω) (bF i).1 := by
                rw [map_mul, MvPolynomial.map_C]
        _ = algebraMap F Ω (coordF fT i) • (bΩ i).1 := by
                rw [MvPolynomial.C_mul']
                congr 1
                rw [hbF_monomial i, hbΩ_monomial i, MvPolynomial.map_monomial]
                simp
    have hsubeq : fΩT = ∑ i : S, algebraMap F Ω (coordF fT i) • bΩ i := by
      apply Subtype.ext
      simpa using hsumΩ
    funext s
    have hbasis : ∀ i s : S, coordΩ (bΩ i) s = if i = s then (1 : Ω) else 0 := by
      intro i s
      simpa [coordΩ] using Module.Basis.equivFun_self bΩ i s
    calc coordΩ fΩT s = coordΩ (∑ i : S, algebraMap F Ω (coordF fT i) • bΩ i) s := by
          rw [hsubeq]
      _ = ∑ i : S, algebraMap F Ω (coordF fT i) * coordΩ (bΩ i) s := by
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = algebraMap F Ω (coordF fT s) := by
          rw [Finset.sum_eq_single s]
          · simp [hbasis]
          · intro i _ his; simp [hbasis, his]
          · intro hs; exact absurd (Finset.mem_univ s) hs
  let WFset : Set (MvPolynomial (Fin m) F) :=
    (vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩
      (restrictTotalDegree (Fin m) F H : Set (MvPolynomial (Fin m) F))
  let J : Submodule Ω (MvPolynomial (Fin m) Ω) :=
    (vanishingIdeal Ω Z).restrictScalars Ω ⊓ restrictTotalDegree (Fin m) Ω H
  have hJle : Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) ≤ J := by
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨hfV, hfDeg⟩, rfl⟩
    constructor
    · change MvPolynomial.map (algebraMap F Ω) f ∈ vanishingIdeal Ω Z
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have hfz := (MvPolynomial.mem_vanishingIdeal_iff.mp hfV) z hz
      have hmap_eval : MvPolynomial.aeval (R := Ω) z
          (MvPolynomial.map (algebraMap F Ω) f) =
            MvPolynomial.aeval (R := F) z f := by
        simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [hmap_eval]
      exact hfz
    · change MvPolynomial.map (algebraMap F Ω) f ∈ restrictTotalDegree (Fin m) Ω H
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hfd : f.totalDegree ≤ H :=
        (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) f).mp hfDeg
      exact (hmap_degree f).trans hfd
  have hJge : J ≤ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) := by
    intro g hg
    have hgV : g ∈ vanishingIdeal Ω Z := hg.1
    have hgDeg : g ∈ restrictTotalDegree (Fin m) Ω H := hg.2
    let gT : restrictTotalDegree (Fin m) Ω H := ⟨g, hgDeg⟩
    have hgT_Wpol : gT ∈ Wpol := by
      exact (show gT.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hgV)
    have hgT_coord : coordΩ gT ∈ Wcoord := by
      rw [Submodule.mem_map]
      exact ⟨gT, hgT_Wpol, rfl⟩
    -- The target submodule lifted to the degree-bounded polynomials.
    let Target : Submodule Ω (MvPolynomial (Fin m) Ω) :=
      Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset)
    let Tsub : Submodule Ω (restrictTotalDegree (Fin m) Ω H) :=
      Submodule.comap (restrictTotalDegree (Fin m) Ω H).subtype Target
    have himage : cmap '' {x : S → F | cmap x ∈ Wcoord} ⊆ Tsub.map coordΩ.toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      let fT : restrictTotalDegree (Fin m) F H := coordF.symm x
      have hx_eq : x = coordF fT := by
        change x = coordF (coordF.symm x)
        exact (coordF.apply_symm_apply x).symm
      have hcmap_W : cmap x ∈ Wcoord := hx
      change cmap x ∈ Wpol.map coordΩ.toLinearMap at hcmap_W
      rw [Submodule.mem_map] at hcmap_W
      obtain ⟨p, hp, hp_eq⟩ := hcmap_W
      have hfdeg : fT.1.totalDegree ≤ H :=
        (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) fT.1).mp fT.2
      let fΩT : restrictTotalDegree (Fin m) Ω H :=
        ⟨MvPolynomial.map (algebraMap F Ω) fT.1,
          (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) _).mpr
            ((hmap_degree fT.1).trans hfdeg)⟩
      have hcompat_f : coordΩ fΩT = cmap x := by
        have hc := compat fT fΩT rfl
        simpa [cmap, hx_eq] using hc
      have heq : p = fΩT := by
        apply coordΩ.injective
        exact hp_eq.trans hcompat_f.symm
      have hmapV : fΩT.1 ∈ vanishingIdeal Ω Z := by
        have hpv : p.1 ∈ vanishingIdeal Ω Z :=
          (show p.1 ∈ (vanishingIdeal Ω Z).restrictScalars Ω from hp)
        rw [heq] at hpv
        exact hpv
      have hfV : fT.1 ∈ vanishingIdeal F Z := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro z hz
        have hz0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmapV) z hz
        have hmap_eval : MvPolynomial.aeval (R := Ω) z
            (MvPolynomial.map (algebraMap F Ω) fT.1) =
              MvPolynomial.aeval (R := F) z fT.1 := by
          simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        rw [hmap_eval] at hz0
        exact hz0
      have hf_WF : fT.1 ∈ WFset := by
        exact ⟨hfV, (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := F) fT.1).mpr hfdeg⟩
      have hfΩT_Tsub : fΩT ∈ Tsub := by
        show fΩT.1 ∈ Target
        exact Submodule.subset_span ⟨fT.1, hf_WF, rfl⟩
      change cmap x ∈ Tsub.map coordΩ.toLinearMap
      refine Submodule.mem_map.mpr ⟨fΩT, hfΩT_Tsub, ?_⟩
      exact hcompat_f
    have hcoord_in : coordΩ gT ∈ Tsub.map coordΩ.toLinearMap := by
      have hmem := hdesc ▸ hgT_coord
      exact (Submodule.span_le.mpr himage) hmem
    rw [Submodule.mem_map] at hcoord_in
    obtain ⟨p, hpT, hp_eq⟩ := hcoord_in
    have hpg : p = gT := coordΩ.injective hp_eq
    have hgT_Tsub : gT ∈ Tsub := by
      rw [← hpg]; exact hpT
    exact hgT_Tsub
  have hJe : Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) '' WFset) = J :=
    le_antisymm hJle hJge
  simpa [WFset, J] using hJe


/-- The Zariski closure of an automorphism-stable set is defined over the perfect base field. -/
theorem isClosedOver_closure_of_aut_stable [PerfectField F] {Z : Set (Fin m → Ω)}
    (hZ : ∀ τ : Ω ≃ₐ[F] Ω, ∀ z ∈ Z, (fun i => τ (z i)) ∈ Z) :
    IsClosedOver F Ω (zeroLocus Ω (vanishingIdeal Ω Z)) := by
  classical
  refine ⟨vanishingIdeal F Z, ?_⟩
  ext x
  constructor
  · intro hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro f hf
    have hfM : MvPolynomial.map (algebraMap F Ω) f ∈ vanishingIdeal Ω Z := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hf) z hz
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using h
    have hfx := hx (MvPolynomial.map (algebraMap F Ω) f) hfM
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using hfx
  · intro hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro g hg
    let H : ℕ := g.totalDegree
    have hgmem : g ∈ (vanishingIdeal Ω Z).restrictScalars Ω ⊓
        restrictTotalDegree (Fin m) Ω H := by
      constructor
      · exact hg
      · exact (MvPolynomial.mem_restrictTotalDegree (m := H) (σ := Fin m) (R := Ω) g).mpr le_rfl
    have hspan := span_vanishing_le_of_aut_stable (F := F) (Ω := Ω) (m := m) hZ H
    have hgspan : g ∈ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩ restrictTotalDegree (Fin m) F H)) := by
      rw [hspan]
      exact hgmem
    have heval_span : ∀ p ∈ Submodule.span Ω ((MvPolynomial.map (algebraMap F Ω)) ''
        ((vanishingIdeal F Z : Set (MvPolynomial (Fin m) F)) ∩ restrictTotalDegree (Fin m) F H)),
        MvPolynomial.aeval (R := Ω) x p = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q ⟨f, ⟨hf, hfD⟩, rfl⟩
        have hfx : MvPolynomial.aeval (R := F) x f = 0 := hx f hf
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using hfx
      · simp
      · intro p q hp hq hpz hqz
        rw [map_add, hpz, hqz, add_zero]
      · intro a p hp hpz
        rw [show (a • p : MvPolynomial (Fin m) Ω) = MvPolynomial.C a * p by rw [MvPolynomial.smul_eq_C_mul], map_mul, hpz, mul_zero]
    exact heval_span g hgspan

/-! ### V6. Effective Nullstellensatz (`eq:EN`), Hermann bound -/

private noncomputable def affVec {F : Type*} [Field F] {m : ℕ} (P : MvPolynomial (Fin m) F) :
    Fin (m + 1) → F :=
  Fin.cases (P.coeff 0) (fun j => P.coeff (Finsupp.single j 1))

private def ptVec {A : Type*} [One A] {m : ℕ} (x : Fin m → A) : Fin (m + 1) → A :=
  Fin.cases (1 : A) x

private lemma eq_zero_or_single_of_sum_le_one {m : ℕ} (μ : Fin m →₀ ℕ)
    (h : μ.sum (fun _ e => e) ≤ 1) :
    μ = 0 ∨ ∃ j : Fin m, μ = Finsupp.single j 1 := by
  classical
  by_cases h0 : μ = 0
  · exact Or.inl h0
  · right
    have hsupp : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨j, hj⟩ := hsupp
    have hsum : (∑ i ∈ μ.support, μ i) ≤ 1 := by simpa [Finsupp.sum] using h
    have hjpos : 0 < μ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : μ j ≤ 1 :=
      (Finset.single_le_sum (f := μ) (fun i _ => Nat.zero_le _) hj).trans hsum
    have hj1 : μ j = 1 := le_antisymm hle hjpos
    have hrest0 : ∑ i ∈ μ.support.erase j, μ i = 0 := by
      have hsplit := Finset.add_sum_erase μ.support (fun i => μ i) hj
      omega
    have hall : ∀ i ∈ μ.support.erase j, μ i = 0 := by
      intro i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest0 i hi
    refine ⟨j, ?_⟩
    ext k
    rw [Finsupp.single_apply]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl]
      exact hj1
    · rw [if_neg (fun h => hk h.symm)]
      by_cases hks : k ∈ μ.support
      · exact hall k (Finset.mem_erase.mpr ⟨hk, hks⟩)
      · exact Finsupp.notMem_support_iff.mp hks

private lemma affine_repr {F : Type*} [Field F] {m : ℕ} (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ 1) :
    P = MvPolynomial.C (P.coeff 0) +
      ∑ j : Fin m, MvPolynomial.C (P.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  classical
  ext μ
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [if_pos rfl]
    have hsum : (∑ j : Fin m,
        (MvPolynomial.C (P.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : (Finsupp.single j 1 : Fin m →₀ ℕ) ≠ 0 := by
        intro hz
        have := congrArg (fun f : Fin m →₀ ℕ => f j) hz
        simp at this
      rw [if_neg hne]
      simp
    rw [hsum, add_zero]
  · rw [if_neg (Ne.symm hμ0), zero_add]
    by_cases hc : P.coeff μ = 0
    · have hsum : (∑ j : Fin m,
          (MvPolynomial.C (P.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff μ) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases h : μ = Finsupp.single j 1
        · rw [if_pos h.symm, mul_one]
          rw [← h]
          exact hc
        · rw [if_neg (fun heq => h heq.symm)]; simp
      rw [hsum, hc]
    · have hmem : μ ∈ P.support := Finsupp.mem_support_iff.mpr hc
      have hdeg : μ.sum (fun _ e => e) ≤ 1 :=
        (MvPolynomial.le_totalDegree hmem).trans hP
      rcases eq_zero_or_single_of_sum_le_one μ hdeg with h0 | ⟨j, hj⟩
      · exact absurd h0 hμ0
      · subst hj
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
        · intro k _ hkj
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne : ¬ ((Finsupp.single j 1 : Fin m →₀ ℕ) = Finsupp.single k 1) := by
            intro h
            have := congrArg (fun f : Fin m →₀ ℕ => f j) h
            simp [Finsupp.single_apply, Ne.symm hkj] at this
          have hne' : ¬ ((Finsupp.single k 1 : Fin m →₀ ℕ) = Finsupp.single j 1) := by
            intro h; exact hne h.symm
          rw [if_neg hne', mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot

private lemma eval₂_eq_dotProduct_affVec {F A : Type*} [Field F] [Field A] [Algebra F A]
    {m : ℕ} (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ 1) (x : Fin m → A) :
    MvPolynomial.eval₂ (algebraMap F A) x P =
      dotProduct (ptVec x) (fun k => algebraMap F A (affVec P k)) := by
  conv_lhs => rw [affine_repr P hP]
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  simp [dotProduct, ptVec, affVec, Fin.sum_univ_succ, mul_comm]

private lemma eq_of_affVec_eq {F : Type*} [Field F] {m : ℕ} {P Q : MvPolynomial (Fin m) F}
    (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1) (h : affVec P = affVec Q) : P = Q := by
  rw [affine_repr P hP, affine_repr Q hQ]
  have h0 : P.coeff 0 = Q.coeff 0 := by
    have := congr_fun h (0 : Fin (m + 1))
    simpa [affVec] using this
  have hj : ∀ j : Fin m, P.coeff (Finsupp.single j 1) = Q.coeff (Finsupp.single j 1) := by
    intro j
    have := congr_fun h (Fin.succ j)
    simpa [affVec] using this
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hj j]

private lemma affVec_linearComb {F : Type*} [Field F] {m s : ℕ}
    (f : Fin s → MvPolynomial (Fin m) F) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (c : Fin s → F) :
    affVec (∑ i, MvPolynomial.C (c i) * f i) = ∑ i, c i • affVec (f i) := by
  classical
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [affVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  · intro j
    simp [affVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]

private lemma totalDegree_map_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  exact Finset.le_sup (f := fun s => s.sum fun _ e => e)
    (MvPolynomial.support_map_subset (f := φ) (p := p) hs)

private lemma linear_effective {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {m s : ℕ} (f : Fin s → MvPolynomial (Fin m) F) (g : MvPolynomial (Fin m) F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (hg : g.totalDegree ≤ 1)
    (hvan : ∀ x : Fin m → Ω, (∀ i, MvPolynomial.aeval x (f i) = 0) →
      MvPolynomial.aeval x g = 0) :
    ∃ h : Fin s → MvPolynomial (Fin m) F,
      (∀ i, (h i).totalDegree ≤ 1) ∧ g = ∑ i, h i * f i := by
  classical
  let v : Fin s → Fin (m + 1) → F := fun i => affVec (f i)
  let w : Fin (m + 1) → F := affVec g
  let e : Fin (m + 1) → F := ptVec (0 : Fin m → F)
  let B : LinearMap.BilinForm F (Fin (m + 1) → F) := dotProductBilin F F
  have hBnd : B.Nondegenerate := by
    refine ⟨?_, ?_⟩
    · intro x hx
      funext j
      have h1 := hx (Pi.single j 1)
      have h2 : x ⬝ᵥ (Pi.single j 1 : Fin (m + 1) → F) = 0 := by
        simpa [B, dotProductBilin] using h1
      simpa [dotProduct, Pi.single_apply] using h2
    · intro y hy
      funext j
      have h1 := hy (Pi.single j 1)
      have h2 : (Pi.single j 1 : Fin (m + 1) → F) ⬝ᵥ y = 0 := by
        simpa [B, dotProductBilin] using h1
      have h3 : y ⬝ᵥ (Pi.single j 1 : Fin (m + 1) → F) = 0 := by
        rwa [dotProduct_comm]
      simpa [dotProduct, Pi.single_apply] using h3
  have hBsym : ∀ x y, B x y = B y x := by
    intro x y
    simp [B, dotProductBilin, dotProduct_comm]
  have hBrefl : B.IsRefl := by
    intro x y hxy
    rw [hBsym y x]
    exact hxy
  let W : Submodule F (Fin (m + 1) → F) := Submodule.span F (Set.range v)
  have heval_F : ∀ (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ 1) (x : Fin m → F),
      MvPolynomial.aeval (R := F) x P = dotProduct (ptVec x) (affVec P) := by
    intro P hP x
    have h := eval₂_eq_dotProduct_affVec (A := F) P hP x
    simpa [MvPolynomial.aeval_eq_eval] using h
  have heval_Ω : ∀ (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ 1) (x : Fin m → Ω),
      MvPolynomial.aeval x P = dotProduct (ptVec x) (fun k => algebraMap F Ω (affVec P k)) := by
    intro P hP x
    exact eval₂_eq_dotProduct_affVec P hP x
  have hpoint : ∀ y : Fin m → F, ptVec y ∈ B.orthogonal W → B w (ptVec y) = 0 := by
    intro y hy
    have hfyF : ∀ i, MvPolynomial.aeval (R := F) y (f i) = 0 := by
      intro i
      have hmem : v i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hBv : B (v i) (ptVec y) = 0 := (B.mem_orthogonal_iff.mp hy) (v i) hmem
      have hBv' : dotProduct (v i) (ptVec y) = 0 := by
        simpa [B, dotProductBilin] using hBv
      have hBt : dotProduct (ptVec y) (v i) = 0 := by
        rw [dotProduct_comm]
        exact hBv'
      have hev := heval_F (f i) (hf i) y
      rw [hev]
      exact hBt
    let xΩ : Fin m → Ω := fun j => algebraMap F Ω (y j)
    have hfyΩ : ∀ i, MvPolynomial.aeval xΩ (f i) = 0 := by
      intro i
      have hae : MvPolynomial.aeval xΩ (f i) =
          algebraMap F Ω (MvPolynomial.aeval (R := F) y (f i)) :=
        MvPolynomial.aeval_algebraMap_apply (R := F) (A := F) (B := Ω) y (f i)
      rw [hae, hfyF i, map_zero]
    have hgyΩ := hvan xΩ hfyΩ
    have hgyF : MvPolynomial.aeval (R := F) y g = 0 := by
      have hae : MvPolynomial.aeval xΩ g =
          algebraMap F Ω (MvPolynomial.aeval (R := F) y g) :=
        MvPolynomial.aeval_algebraMap_apply (R := F) (A := F) (B := Ω) y g
      rw [hae] at hgyΩ
      exact RingHom.injective (algebraMap F Ω) (by simpa using hgyΩ)
    have hgw : dotProduct (ptVec y) w = 0 := by
      have := heval_F g hg y
      rw [hgyF] at this
      exact this.symm
    rw [show B w (ptVec y) = dotProduct w (ptVec y) by simp [B, dotProductBilin]]
    rw [dotProduct_comm]
    exact hgw
  by_cases he : e ∈ W
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he
    let P : MvPolynomial (Fin m) F := ∑ i, MvPolynomial.C (c i) * f i
    have hPdeg : P.totalDegree ≤ 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le (s := Finset.univ) ?_
      intro i _
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (c i)) (f i)
      have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin m) F).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have := hf i
      omega
    have haffP : affVec P = e := by
      rw [affVec_linearComb f hf c]
      exact hc
    have he_aff : affVec (1 : MvPolynomial (Fin m) F) = e := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [affVec, ptVec, e]
      · intro j
        have hne : (0 : Fin m →₀ ℕ) ≠ Finsupp.single j 1 := by
          intro h
          have h' := congrArg (fun f : Fin m →₀ ℕ => f j) h
          simp at h'
        simp [affVec, ptVec, e, MvPolynomial.coeff_one, hne]
    have hP1 : P = 1 := by
      apply eq_of_affVec_eq hPdeg (by simp [MvPolynomial.totalDegree_one]) 
      rw [haffP, he_aff]
    refine ⟨fun i => g * MvPolynomial.C (c i), ?_, ?_⟩
    · intro i
      change (g * MvPolynomial.C (c i)).totalDegree ≤ 1
      have hmul := MvPolynomial.totalDegree_mul g (MvPolynomial.C (c i))
      have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin m) F).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have := hg
      omega
    · have hsum : (1 : MvPolynomial (Fin m) F) = ∑ i, MvPolynomial.C (c i) * f i := hP1.symm
      calc
        g = g * 1 := by rw [mul_one]
        _ = g * (∑ i, MvPolynomial.C (c i) * f i) := by rw [hsum]
        _ = ∑ i, (g * MvPolynomial.C (c i)) * f i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  · have hnot : e ∉ B.orthogonal (B.orthogonal W) := by
      rw [B.orthogonal_orthogonal hBnd hBrefl W]
      exact he
    rw [B.mem_orthogonal_iff] at hnot
    push_neg at hnot
    obtain ⟨u, huW, hue⟩ := hnot
    have hBue : B u e = u 0 := by
      simp [B, dotProductBilin, e, ptVec, dotProduct, Fin.sum_univ_succ]
    have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hue
      rw [hBue, h0]
    let x : Fin m → F := fun j => (u 0)⁻¹ * u (Fin.succ j)
    have hu_eq : u = u 0 • ptVec x := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp [ptVec]
      · intro j
        change u (Fin.succ j) = u 0 * ((u 0)⁻¹ * u (Fin.succ j))
        rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    have hpt_eq : ptVec x = (u 0)⁻¹ • u := by
      funext k
      have hk := congr_fun hu_eq k
      have hk' : ptVec x k = (u 0)⁻¹ * u k := by
        rw [show u k = u 0 * ptVec x k from hk]
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      simpa [Pi.smul_apply, smul_eq_mul] using hk'
    have hxW : ptVec x ∈ B.orthogonal W := by
      rw [hpt_eq]
      exact (B.orthogonal W).smul_mem (u 0)⁻¹ huW
    have hwx : B w (ptVec x) = 0 := hpoint x hxW
    have hw_orth : w ∈ B.orthogonal (B.orthogonal W) := by
      rw [B.mem_orthogonal_iff]
      intro q hq
      rw [hBsym q w]
      let α : F := q 0
      let z : Fin (m + 1) → F := q - α • ptVec x
      have hzW : z ∈ B.orthogonal W :=
        (B.orthogonal W).sub_mem hq ((B.orthogonal W).smul_mem α hxW)
      have hz0 : z 0 = 0 := by
        dsimp [z, α]
        simp [ptVec]
      let y : Fin m → F := fun j => x j + z (Fin.succ j)
      have hpt_y : ptVec y = ptVec x + z := by
        funext k
        refine Fin.cases ?_ ?_ k
        · simp [ptVec, hz0]
        · intro j
          simp [ptVec, y]
      have hyW : ptVec y ∈ B.orthogonal W := by
        rw [hpt_y]
        exact (B.orthogonal W).add_mem hxW hzW
      have hwy : B w (ptVec y) = 0 := hpoint y hyW
      have hwz : B w z = 0 := by
        have hz_eq : z = ptVec y - ptVec x := by rw [hpt_y]; abel
        rw [hz_eq]
        have hsub := (B w).map_sub (ptVec y) (ptVec x)
        rw [hwy, hwx, sub_zero] at hsub
        exact hsub
      have hq_eq : q = α • ptVec x + z := by
        dsimp [z]
        abel
      rw [hq_eq]
      simp [map_add, map_smul, hwz, hwx]
    have hwW : w ∈ W := by
      rwa [B.orthogonal_orthogonal hBnd hBrefl W] at hw_orth
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hwW
    let P : MvPolynomial (Fin m) F := ∑ i, MvPolynomial.C (c i) * f i
    have hPdeg : P.totalDegree ≤ 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le (s := Finset.univ) ?_
      intro i _
      have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (c i)) (f i)
      have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin m) F).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have := hf i
      omega
    have haffP : affVec P = w := by
      rw [affVec_linearComb f hf c]
      exact hc
    have hPg : P = g := by
      apply eq_of_affVec_eq hPdeg hg
      rw [haffP]
    refine ⟨fun i => MvPolynomial.C (c i), ?_, ?_⟩
    · intro i
      rw [MvPolynomial.totalDegree_C]
      omega
    · exact hPg.symm

/-- V6. For each number of variables `m` there is `C` such that: if `g` vanishes on the common
zeros in `Ω` of `f_1,…,f_s` (all of degree `≤ D`, `D ≥ 1`), then `g^e = ∑ g_i f_i` over `F` with
`1 ≤ e ≤ D^C` and `deg g_i ≤ D^C`. (Hermann's bound suffices; Kollár's is not needed.) -/
theorem effective_nullstellensatz.{u, v} (m : ℕ) :
    ∃ C : ℕ, ∀ (F : Type u) (Ω : Type v) [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
      (s D : ℕ) (_ : 1 ≤ D) (f : Fin s → MvPolynomial (Fin m) F) (g : MvPolynomial (Fin m) F),
      (∀ i, (f i).totalDegree ≤ D) → g.totalDegree ≤ D →
      (∀ x : Fin m → Ω, (∀ i, aeval x (f i) = 0) → aeval x g = 0) →
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ D ^ C ∧ ∃ h : Fin s → MvPolynomial (Fin m) F,
        (∀ i, (h i).totalDegree ≤ D ^ C) ∧ g ^ e = ∑ i, h i * f i := by
  classical
  obtain ⟨CH, hCH⟩ := hermann_linear.{v} (m + 1)
  refine ⟨3 * CH + 3, ?_⟩
  intro F Ω _ _ _ _ s D hD f g hfD hgD hvan
  by_cases hD1 : D = 1
  · have hf1 : ∀ i, (f i).totalDegree ≤ 1 := by
      intro i; rw [← hD1]; exact hfD i
    have hg1 : g.totalDegree ≤ 1 := by rw [← hD1]; exact hgD
    obtain ⟨h, hhdeg, hgeq⟩ := linear_effective (Ω := Ω) f g hf1 hg1 hvan
    refine ⟨1, le_rfl, ?_, h, ?_, ?_⟩
    · rw [hD1]
      simp
    · intro i
      rw [hD1]
      simpa using hhdeg i
    · simpa using hgeq
  · have hD2 : 2 ≤ D := by omega
    let f' : Fin (s + 1) → MvPolynomial (Fin (m + 1)) F :=
      Fin.snoc (fun i : Fin s => MvPolynomial.rename Fin.castSucc (f i))
        (1 - MvPolynomial.X (Fin.last m) * MvPolynomial.rename Fin.castSucc g)
    let A : Matrix (Fin 1) (Fin (s + 1)) (MvPolynomial (Fin (m + 1)) F) := fun _ j => f' j
    let b : Fin 1 → MvPolynomial (Fin (m + 1)) F := fun _ => 1
    have hf' : ∀ j, (f' j).totalDegree ≤ D + 1 := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · have hsub := MvPolynomial.totalDegree_sub (1 : MvPolynomial (Fin (m + 1)) F)
          (MvPolynomial.X (Fin.last m) * MvPolynomial.rename Fin.castSucc g)
        have h1 : (1 : MvPolynomial (Fin (m + 1)) F).totalDegree = 0 :=
          MvPolynomial.totalDegree_one
        have hmul := MvPolynomial.totalDegree_mul
          (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) F)
          (MvPolynomial.rename Fin.castSucc g)
        have hX : (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) F).totalDegree = 1 :=
          MvPolynomial.totalDegree_X _
        have hren := MvPolynomial.totalDegree_rename_le
          (Fin.castSucc : Fin m → Fin (m + 1)) g
        have hg0 := hgD
        have hgoal : (f' (Fin.last s)).totalDegree ≤ D + 1 := by
          dsimp [f']
          rw [Fin.snoc_last]
          omega
        exact hgoal
      · intro i
        have hren := MvPolynomial.totalDegree_rename_le
          (Fin.castSucc : Fin m → Fin (m + 1)) (f i)
        have hfi := hfD i
        have hgoal : (f' (Fin.castSucc i)).totalDegree ≤ D + 1 := by
          dsimp [f']
          rw [Fin.snoc_castSucc]
          omega
        exact hgoal
    have hnozero : ∀ z : Fin (m + 1) → Ω,
        ¬ (∀ j, MvPolynomial.aeval z (f' j) = 0) := by
      intro z hz
      let x : Fin m → Ω := fun k => z (Fin.castSucc k)
      have hfx : ∀ i, MvPolynomial.aeval x (f i) = 0 := by
        intro i
        have h0 : MvPolynomial.aeval z (MvPolynomial.rename Fin.castSucc (f i)) = 0 := by
          simpa [f'] using hz (Fin.castSucc i)
        rw [MvPolynomial.aeval_rename] at h0
        simpa [x, Function.comp_def] using h0
      have hxg : MvPolynomial.aeval x g = 0 := hvan x hfx
      have hlast := hz (Fin.last s)
      have hlast' : MvPolynomial.aeval z (1 - MvPolynomial.X (Fin.last m) *
          MvPolynomial.rename Fin.castSucc g) = 0 := by
        simpa [f'] using hlast
      rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_rename] at hlast'
      have hxeq : (z ∘ Fin.castSucc) = x := rfl
      rw [hxeq, hxg, mul_zero, sub_zero] at hlast'
      exact one_ne_zero hlast'
    let fΩ : Fin (s + 1) → MvPolynomial (Fin (m + 1)) Ω :=
      fun j => MvPolynomial.map (algebraMap F Ω) (f' j)
    let J : Ideal (MvPolynomial (Fin (m + 1)) Ω) := Ideal.span (Set.range fΩ)
    have hJzero : MvPolynomial.zeroLocus Ω J = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hnozero z
      intro j
      have hmem : fΩ j ∈ J := Ideal.subset_span ⟨j, rfl⟩
      have h0 : MvPolynomial.aeval z (fΩ j) = 0 := hz (fΩ j) hmem
      have hconv := MvPolynomial.aeval_map_algebraMap (R := F) (A := Ω) (B := Ω) z (f' j)
      have h0' : MvPolynomial.aeval z (MvPolynomial.map (algebraMap F Ω) (f' j)) = 0 := by
        simpa [fΩ] using h0
      rw [hconv] at h0'
      exact h0'
    have h1rad : (1 : MvPolynomial (Fin (m + 1)) Ω) ∈ J.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := Ω) (K := Ω)
        (σ := Fin (m + 1)) J]
      rw [hJzero]
      simp
    have h1J : (1 : MvPolynomial (Fin (m + 1)) Ω) ∈ J := by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1rad
      simpa using hn
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin (m + 1)) Ω)
      (v := fΩ)).mp h1J
    let AΩ : Matrix (Fin 1) (Fin (s + 1)) (MvPolynomial (Fin (m + 1)) Ω) :=
      A.map (MvPolynomial.map (algebraMap F Ω))
    let bΩ : Fin 1 → MvPolynomial (Fin (m + 1)) Ω :=
      fun i => MvPolynomial.map (algebraMap F Ω) (b i)
    have hbΩ0 : bΩ 0 = 1 := by simp [bΩ, b]
    have hxΩ : Matrix.mulVec AΩ a = bΩ := by
      funext i
      have hrow : ∑ j : Fin (s + 1), fΩ j * a j = 1 := by
        rw [← ha]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
      fin_cases i
      simp only [Matrix.mulVec, dotProduct]
      rw [hbΩ0]
      change (∑ j : Fin (s + 1), fΩ j * a j) = 1
      exact hrow
    have hdAΩ : ∀ i j, (AΩ i j).totalDegree ≤ D + 1 := by
      intro i j
      have hle := totalDegree_map_le (algebraMap F Ω) (f' j)
      have := hf' j
      change (MvPolynomial.map (algebraMap F Ω) (f' j)).totalDegree ≤ D + 1
      exact hle.trans this
    have hbΩ : ∀ i, (bΩ i).totalDegree ≤ D + 1 := by
      intro i
      simp [bΩ, b]
    let N : ℕ := (2 * (D + 2)) ^ CH
    obtain ⟨xH, hxH, hdegH⟩ := hCH Ω 1 (s + 1) (D + 1) AΩ bΩ hdAΩ hbΩ ⟨a, hxΩ⟩
    have hdegH' : ∀ j, (xH j).totalDegree ≤ N := by
      intro j
      have := hdegH j
      simpa [N] using this
    obtain ⟨xD, hxD, hdegD⟩ := descent (F := F) (E := Ω) (n := m + 1) (r := 1)
      (c := s + 1) (N := N) A b ⟨xH, hxH, hdegH'⟩
    have hrow : (∑ j : Fin (s + 1), f' j * xD j) = 1 := by
      have h := congr_fun hxD (0 : Fin 1)
      simpa [Matrix.mulVec, dotProduct, A, b] using h
    have hcert : (1 : MvPolynomial (Fin (m + 1)) F) =
        ∑ i : Fin s, xD i.castSucc * MvPolynomial.rename Fin.castSucc (f i) +
          xD (Fin.last s) * (1 - MvPolynomial.X (Fin.last m) *
            MvPolynomial.rename Fin.castSucc g) := by
      conv_lhs => rw [← hrow]
      rw [Fin.sum_univ_castSucc]
      simp only [f', Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      rw [mul_comm]
    obtain ⟨e, he1, he_le, h, hhdeg, hgeq⟩ :=
      rabinowitsch f g (fun i => xD i.castSucc) (xD (Fin.last s))
        (fun i => hdegD i.castSucc) (hdegD (Fin.last s)) hcert
    have hB_le : N ≤ D ^ (3 * CH) := by
      have hbase : 2 * (D + 2) ≤ D ^ 3 := by
        have h1 : D + 2 ≤ D ^ 2 := by nlinarith
        have h2 : 2 ≤ D := hD2
        nlinarith [Nat.mul_le_mul h2 h1, pow_succ D 2]
      have := Nat.pow_le_pow_left hbase CH
      have hpow : ((D ^ 3) ^ CH) = D ^ (3 * CH) := by rw [← pow_mul]
      simpa [N, hpow] using this
    have hBpos : 0 < N := by
      have : 0 < 2 * (D + 2) := by omega
      exact pow_pos this CH
    have hB1 : N + 1 ≤ D ^ (3 * CH + 1) := by
      have h1 : N + 1 ≤ 2 * N := by omega
      have h2 : 2 * N ≤ D * N := Nat.mul_le_mul_right N hD2
      have h3 : D * N ≤ D ^ (3 * CH + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left D hB_le
      omega
    have hD1le : 1 ≤ D := by omega
    have hDq : D + 1 ≤ D ^ 2 := by nlinarith
    refine ⟨e, he1, ?_, h, ?_, hgeq⟩
    · have hC : 3 * CH + 1 ≤ 3 * CH + 3 := by omega
      exact he_le.trans (hB1.trans (Nat.pow_le_pow_right hD1le hC))
    · intro i
      have hdeg := hhdeg i
      have h1 : 1 + g.totalDegree ≤ D + 1 := by omega
      have h2 : (N + 1) * (1 + g.totalDegree) ≤ (N + 1) * (D + 1) :=
        Nat.mul_le_mul_left _ h1
      have h3 : (N + 1) * (D + 1) ≤ D ^ (3 * CH + 1) * D ^ 2 := by
        have := Nat.mul_le_mul hB1 hDq
        simpa [pow_add] using this
      have h4 : D ^ (3 * CH + 1) * D ^ 2 = D ^ (3 * CH + 3) := by
        rw [← pow_add]
      exact hdeg.trans (h2.trans (h3.trans_eq h4))

end DenisAxSchanuel.Var
