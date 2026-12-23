module

public import Mathlib
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.Algebra.GroupWithZero.Irreducible
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Algebra.Module.Torsion.Finite
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.NullFamily
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.NormCoeff
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Subst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.GaussNorm.Estimates
public import TauCeti.RingTheory.PowerSeries.GaussNorm.NearOne
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Basis
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DivMod
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Quotient
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.Subring.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.PowerSeries.Restricted
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Gauss norms and Gauss completions (tasks F3a, F3b, F3c)

Manuscript lines 154–156. Shared infrastructure:
* `gaussNormMv p = max_α ‖c_α‖` on `L[t_1,…,t_m]`;
* `GFrac L m = L(t_1,…,t_m)` with the Gauss absolute value `gaussAbs`;
* `GaussCompletion L m`, the completion of `L(t)` for the Gauss norm, with
  `gaussPoly : L[t] → GaussCompletion`, `gaussC : L → GaussCompletion` and `gaussVar i = t_i`;
* `TateAlg K n = K⟨Y_1,…,Y_n⟩` (Mathlib's restricted power series at unit polyradius; this is
  Tau Ceti's `Tate (Fin n)`), with `polyToTate`.

Definitions are frozen (owner). Lemmas: F3a (multiplicativity, the absolute value),
F3b (norm of the embedding, Tate embedding), F3c (value group of the completion).
-/

namespace DenisAxSchanuel

open MvPolynomial

section GaussNormMv

variable {L : Type*} [NormedField L] {σ : Type*}

/-- The Gauss norm `max_α ‖c_α‖` of a multivariate polynomial. -/
noncomputable def gaussNormMv (p : MvPolynomial σ L) : ℝ :=
  ((p.support.sup fun m => ‖p.coeff m‖₊ : NNReal) : ℝ)

theorem gaussNormMv_nonneg (p : MvPolynomial σ L) : 0 ≤ gaussNormMv p := NNReal.coe_nonneg _

/-- F3a-1. Basic properties: `‖c_α‖ ≤ ‖p‖`, `‖p‖ = 0 ↔ p = 0`, `‖C a‖ = ‖a‖`, `‖X i‖ = 1`. -/
theorem norm_coeff_le_gaussNormMv (p : MvPolynomial σ L) (m : σ →₀ ℕ) :
    ‖p.coeff m‖ ≤ gaussNormMv p := by
  by_cases hm : m ∈ p.support
  · have h : ‖p.coeff m‖₊ ≤ p.support.sup (fun m => ‖p.coeff m‖₊) :=
      Finset.le_sup (f := fun m => ‖p.coeff m‖₊) hm
    have h2 : (‖p.coeff m‖₊ : ℝ) ≤ ((p.support.sup (fun m => ‖p.coeff m‖₊) : NNReal) : ℝ) := by
      exact_mod_cast h
    simpa [gaussNormMv] using h2
  · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
    exact gaussNormMv_nonneg p

theorem gaussNormMv_eq_zero_iff (p : MvPolynomial σ L) : gaussNormMv p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    have hle := norm_coeff_le_gaussNormMv p m
    rw [h, norm_le_zero_iff] at hle
    exact hle
  · intro h
    subst h
    simp [gaussNormMv]

theorem gaussNormMv_C (a : L) : gaussNormMv (C a : MvPolynomial σ L) = ‖a‖ := by
  classical
  rw [gaussNormMv]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [MvPolynomial.support_C, ite_eq_right_iff.mpr (fun h => (ha h).elim)]
    simp

theorem gaussNormMv_X (i : σ) : gaussNormMv (X i : MvPolynomial σ L) = 1 := by
  rw [gaussNormMv, MvPolynomial.support_X]
  simp

variable [IsUltrametricDist L]

/-- F3a-2. Ultrametric inequality. -/
theorem gaussNormMv_add_le (p q : MvPolynomial σ L) :
    gaussNormMv (p + q) ≤ max (gaussNormMv p) (gaussNormMv q) := by
  rw [gaussNormMv]
  have h4 : ∀ m ∈ (p + q).support,
      ‖(p + q).coeff m‖ ≤ max (gaussNormMv p) (gaussNormMv q) := by
    intro m hm
    rw [MvPolynomial.coeff_add]
    have h1 := IsUltrametricDist.norm_add_le_max (p.coeff m) (q.coeff m)
    have h2 := norm_coeff_le_gaussNormMv p m
    have h3 := norm_coeff_le_gaussNormMv q m
    exact le_trans h1 (max_le_max h2 h3)
  have hmax : ((max (p.support.sup fun m => ‖p.coeff m‖₊)
      (q.support.sup fun m => ‖q.coeff m‖₊) : NNReal) : ℝ) =
      max (gaussNormMv p) (gaussNormMv q) := by
    rw [NNReal.coe_max]; rfl
  have hnn : (p + q).support.sup (fun m => ‖(p + q).coeff m‖₊) ≤
      max (p.support.sup fun m => ‖p.coeff m‖₊) (q.support.sup fun m => ‖q.coeff m‖₊) := by
    rw [Finset.sup_le_iff]
    intro m hm
    rw [← NNReal.coe_le_coe]
    rw [NNReal.coe_max, coe_nnNorm]
    simpa only [gaussNormMv] using h4 m hm
  rw [← hmax]
  exact_mod_cast hnn

/-! ### Helper lemmas for F3a-3 (Gauss multiplicativity) -/

private lemma gaussNormMv_eq_sup' {p : MvPolynomial σ L} (hp : p.support.Nonempty) :
    gaussNormMv p = p.support.sup' hp (fun m => ‖p.coeff m‖) := by
  classical
  have hnn : (p.support.sup (fun m => ‖p.coeff m‖₊) : NNReal) =
      p.support.sup' hp (fun m => ‖p.coeff m‖₊) := by
    rw [Finset.sup'_eq_sup]
  rw [gaussNormMv, hnn]
  apply le_antisymm
  · obtain ⟨b, hb, hbval⟩ := Finset.exists_mem_eq_sup' hp (fun m => ‖p.coeff m‖₊)
    refine (Finset.le_sup'_iff hp).mpr ⟨b, hb, ?_⟩
    rw [hbval, coe_nnNorm]
  · refine (Finset.sup'_le_iff hp (fun m => ‖p.coeff m‖)).mpr ?_
    intro m hm
    rw [← coe_nnNorm (p.coeff m)]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup' (fun m => ‖p.coeff m‖₊) hm)

variable (L) in
private lemma gaussNormMv_finSucc (n : ℕ) (v : AbsoluteValue (MvPolynomial (Fin n) L) ℝ)
    (hv : ∀ q, v q = gaussNormMv q) (p : MvPolynomial (Fin (n + 1)) L) :
    gaussNormMv p = Polynomial.gaussNorm v 1 (MvPolynomial.finSuccEquiv L n p) := by
  classical
  by_cases hp : p = 0
  · subst hp
    have hP : MvPolynomial.finSuccEquiv L n (0 : MvPolynomial (Fin (n + 1)) L) = 0 := map_zero _
    rw [hP]
    simp [gaussNormMv, Polynomial.gaussNorm]
  set P : Polynomial (MvPolynomial (Fin n) L) := MvPolynomial.finSuccEquiv L n p with hPdef
  have hP : P ≠ 0 := by
    intro h
    apply hp
    exact (MvPolynomial.finSuccEquiv L n).injective (h.trans (map_zero _).symm)
  have hPsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  have hpsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rw [Polynomial.gaussNorm, dif_pos hPsupp]
  rw [gaussNormMv_eq_sup' hpsupp]
  simp only [one_pow, mul_one, hv]
  apply le_antisymm
  · refine (Finset.sup'_le_iff hpsupp (fun m => ‖p.coeff m‖)).mpr ?_
    intro m hm
    have hcoeff : (P.coeff (m 0)).coeff m.tail = p.coeff m := by
      rw [hPdef, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have hne : (P.coeff (m 0)).coeff m.tail ≠ 0 := by
      rw [hcoeff]
      exact mem_support_iff.mp hm
    have hmt : m.tail ∈ (P.coeff (m 0)).support := mem_support_iff.mpr hne
    have hi : m 0 ∈ P.support := by
      rw [Polynomial.mem_support_iff]
      intro hzero
      rw [hzero] at hne
      simp at hne
    calc ‖p.coeff m‖ = ‖(P.coeff (m 0)).coeff m.tail‖ := by rw [hcoeff]
      _ ≤ gaussNormMv (P.coeff (m 0)) := norm_coeff_le_gaussNormMv _ _
      _ ≤ P.support.sup' hPsupp (fun i => gaussNormMv (P.coeff i)) :=
          Finset.le_sup' (fun i => gaussNormMv (P.coeff i)) hi
  · refine (Finset.sup'_le_iff hPsupp (fun i => gaussNormMv (P.coeff i))).mpr ?_
    intro i hi
    have hPi : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    rw [gaussNormMv_eq_sup' (MvPolynomial.support_nonempty.mpr hPi)]
    refine (Finset.sup'_le_iff (MvPolynomial.support_nonempty.mpr hPi)
      (fun m => ‖(P.coeff i).coeff m‖)).mpr ?_
    intro m hm
    have hcoeff : (P.coeff i).coeff m = p.coeff (Finsupp.cons i m) := by
      rw [hPdef, MvPolynomial.finSuccEquiv_coeff_coeff]
    have hmem : Finsupp.cons i m ∈ p.support := by
      rw [← MvPolynomial.mem_support_coeff_finSuccEquiv]
      exact hm
    rw [hcoeff]
    exact Finset.le_sup' (fun m => ‖p.coeff m‖) hmem

private lemma gaussNormMv_fin_zero (p : MvPolynomial (Fin 0) L) :
    gaussNormMv p = ‖p.coeff 0‖ := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [gaussNormMv]
  · rw [gaussNormMv_eq_sup' (MvPolynomial.support_nonempty.mpr hp)]
    have hmem : (0 : Fin 0 →₀ ℕ) ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hzero
      exact hp (by
        ext m
        have hm0 : m = 0 := Finsupp.ext (fun i => Fin.elim0 i)
        rw [hm0, hzero]
        simp)
    apply le_antisymm
    · refine (Finset.sup'_le_iff (MvPolynomial.support_nonempty.mpr hp)
        (fun m => ‖p.coeff m‖)).mpr ?_
      intro m hm
      have hm0 : m = 0 := Finsupp.ext (fun i => Fin.elim0 i)
      rw [hm0]
    · exact Finset.le_sup' (fun m => ‖p.coeff m‖) hmem

private lemma gaussNormMv_rename {τ σ : Type*} (f : τ → σ) (hf : Function.Injective f)
    (p : MvPolynomial τ L) :
    gaussNormMv (MvPolynomial.rename f p) = gaussNormMv p := by
  classical
  by_cases hp : p = 0
  · subst hp; rw [map_zero]; rfl
  have hsuppp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hsupp : (MvPolynomial.rename f p).support.Nonempty := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact hsuppp.image _
  rw [gaussNormMv_eq_sup' hsupp, gaussNormMv_eq_sup' hsuppp]
  apply le_antisymm
  · refine (Finset.sup'_le_iff hsupp _).mpr ?_
    intro m hm
    rw [MvPolynomial.support_rename_of_injective hf, Finset.mem_image] at hm
    obtain ⟨d, hd, rfl⟩ := hm
    rw [MvPolynomial.coeff_rename_mapDomain f hf p d]
    exact Finset.le_sup' (fun m => ‖p.coeff m‖) hd
  · refine (Finset.sup'_le_iff hsuppp _).mpr ?_
    intro d hd
    have hm : Finsupp.mapDomain f d ∈ (MvPolynomial.rename f p).support := by
      rw [MvPolynomial.support_rename_of_injective hf]
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    have h := Finset.le_sup' (fun m => ‖(MvPolynomial.rename f p).coeff m‖) hm
    rwa [MvPolynomial.coeff_rename_mapDomain f hf p d] at h

private lemma gaussNormMv_mul_fin (m : ℕ) (p q : MvPolynomial (Fin m) L) :
    gaussNormMv (p * q) = gaussNormMv p * gaussNormMv q := by
  induction m with
  | zero =>
    rw [gaussNormMv_fin_zero (p * q), gaussNormMv_fin_zero p, gaussNormMv_fin_zero q]
    rw [MvPolynomial.coeff_mul]
    simp [MvPolynomial.coeff_mul, norm_mul]
  | succ m ih =>
    let abv : AbsoluteValue (MvPolynomial (Fin m) L) ℝ :=
      AbsoluteValue.mk
        { toFun := gaussNormMv, map_mul' := ih }
        gaussNormMv_nonneg
        gaussNormMv_eq_zero_iff
        (fun a b => (gaussNormMv_add_le a b).trans
          (max_le (le_add_of_nonneg_right (gaussNormMv_nonneg b))
                  (le_add_of_nonneg_left (gaussNormMv_nonneg a))))
    have hna : IsNonarchimedean ⇑abv := fun a b => gaussNormMv_add_le a b
    have hb := fun r : MvPolynomial (Fin (m + 1)) L =>
      gaussNormMv_finSucc L m abv (fun r : MvPolynomial (Fin m) L => rfl) r
    have hmul : Polynomial.gaussNorm abv 1 (MvPolynomial.finSuccEquiv L m (p * q)) =
        Polynomial.gaussNorm abv 1 (MvPolynomial.finSuccEquiv L m p) *
        Polynomial.gaussNorm abv 1 (MvPolynomial.finSuccEquiv L m q) := by
      rw [map_mul]
      exact Polynomial.gaussNorm_mul (c := 1) (v := abv) hna zero_lt_one _ _
    rw [hb (p * q), hmul, hb p, hb q]

/-- F3a-3. Gauss's lemma: the Gauss norm is multiplicative (ultrametric `L`). -/
theorem gaussNormMv_mul (p q : MvPolynomial σ L) :
    gaussNormMv (p * q) = gaussNormMv p * gaussNormMv q := by
  classical
  by_cases hp0 : p = 0
  · subst hp0; simp [gaussNormMv]
  by_cases hq0 : q = 0
  · subst hq0; simp [gaussNormMv]
  let s : Finset σ := p.vars ∪ q.vars
  have hsubp : ↑p.vars ⊆ Set.range (Subtype.val : ↥s → σ) := by
    intro x hx
    exact ⟨⟨x, Finset.mem_union_left _ hx⟩, rfl⟩
  have hsubq : ↑q.vars ⊆ Set.range (Subtype.val : ↥s → σ) := by
    intro x hx
    exact ⟨⟨x, Finset.mem_union_right _ hx⟩, rfl⟩
  obtain ⟨p', hp'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p (Subtype.val : ↥s → σ)
    Subtype.val_injective hsubp
  obtain ⟨q', hq'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range q (Subtype.val : ↥s → σ)
    Subtype.val_injective hsubq
  let e : ↥s ≃ Fin s.card := s.equivFin
  let P : MvPolynomial (Fin s.card) L := MvPolynomial.rename e.toFun p'
  let Q : MvPolynomial (Fin s.card) L := MvPolynomial.rename e.toFun q'
  have hval : Function.Injective (Subtype.val : ↥s → σ) := Subtype.val_injective
  have he : Function.Injective e.toFun := e.injective
  have hpq : MvPolynomial.rename (Subtype.val : ↥s → σ) (p' * q') = p * q := by
    rw [map_mul, hp', hq']
  calc gaussNormMv (p * q)
      = gaussNormMv (p' * q') := by
          rw [← hpq]
          exact gaussNormMv_rename _ hval _
    _ = gaussNormMv (P * Q) := by
          have hPQ : P * Q = MvPolynomial.rename e.toFun (p' * q') := by
            dsimp only [P, Q]; rw [map_mul]
          rw [hPQ]
          exact (gaussNormMv_rename _ he _).symm
    _ = gaussNormMv P * gaussNormMv Q := gaussNormMv_mul_fin s.card P Q
    _ = gaussNormMv p' * gaussNormMv q' := by
          dsimp only [P, Q]
          rw [gaussNormMv_rename _ he p', gaussNormMv_rename _ he q']
    _ = gaussNormMv p * gaussNormMv q := by
          have h1 : gaussNormMv p = gaussNormMv p' := by
            rw [← hp']; exact gaussNormMv_rename _ hval p'
          have h2 : gaussNormMv q = gaussNormMv q' := by
            rw [← hq']; exact gaussNormMv_rename _ hval q'
          rw [← h1, ← h2]

end GaussNormMv

section GaussAbs

variable (L : Type*) [NormedField L] [IsUltrametricDist L] (m : ℕ)

/-- `L(t_1,…,t_m)`. -/
abbrev GFrac := FractionRing (MvPolynomial (Fin m) L)

/-- The Gauss value of a fraction, computed from a chosen representative. -/
noncomputable def gaussAbsFun (x : GFrac L m) : ℝ :=
  gaussNormMv (IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin m) L)) x).1 /
    gaussNormMv ((IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin m) L)) x).2 :
      MvPolynomial (Fin m) L)

variable {L m}

/-! ### Helper lemmas for F3a-4 to F3a-6 (Gauss absolute value) -/

private lemma gaussNormMv_pos_of_ne_zero {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) :
    0 < gaussNormMv p := by
  have hne : gaussNormMv p ≠ 0 := fun h => hp ((gaussNormMv_eq_zero_iff p).mp h)
  exact lt_of_le_of_ne (gaussNormMv_nonneg p) (Ne.symm hne)

private lemma nzd_val_ne_zero (s : nonZeroDivisors (MvPolynomial (Fin m) L)) :
    (s : MvPolynomial (Fin m) L) ≠ 0 := by
  intro h
  have hmem := s.2
  rw [mem_nonZeroDivisors_iff] at hmem
  have := hmem.2 1 (by simp [h])
  exact one_ne_zero this

theorem gaussAbsFun_mk' (p : MvPolynomial (Fin m) L)
    (s : nonZeroDivisors (MvPolynomial (Fin m) L)) :
    gaussAbsFun L m (IsLocalization.mk' (GFrac L m) p s) =
      gaussNormMv p / gaussNormMv (s : MvPolynomial (Fin m) L) := by
  classical
  let R := MvPolynomial (Fin m) L
  let M : Submonoid R := nonZeroDivisors R
  let F := GFrac L m
  let z : F := IsLocalization.mk' F p s
  let a : R := (IsLocalization.sec M z).1
  let b : M := (IsLocalization.sec M z).2
  unfold gaussAbsFun
  show gaussNormMv (IsLocalization.sec M z).1 /
      gaussNormMv ((IsLocalization.sec M z).2 : R) = gaussNormMv p / gaussNormMv (s : R)
  have hrel : a * (s : R) = p * (b : R) := by
    have hz := IsLocalization.sec_spec M z
    -- hz : z * algebraMap b = algebraMap a
    have h1 : algebraMap R F a * algebraMap R F (s : R) =
        algebraMap R F p * algebraMap R F (b : R) := by
      rw [← hz]
      have hzs : z * algebraMap R F (s : R) = algebraMap R F p := IsLocalization.mk'_spec F p s
      calc z * algebraMap R F (b : R) * algebraMap R F (s : R)
          = z * algebraMap R F (s : R) * algebraMap R F (b : R) := by ring
        _ = algebraMap R F p * algebraMap R F (b : R) := by rw [hzs]
    have h2 : algebraMap R F (a * (s : R)) = algebraMap R F (p * (b : R)) := by
      rw [map_mul, map_mul]; exact h1
    exact IsFractionRing.injective R F h2
  have hnorm := congrArg gaussNormMv hrel
  rw [gaussNormMv_mul, gaussNormMv_mul] at hnorm
  have hb : (b : R) ≠ 0 := nzd_val_ne_zero b
  have hs : (s : R) ≠ 0 := nzd_val_ne_zero s
  have hbpos : gaussNormMv (b : R) ≠ 0 := fun h => hb ((gaussNormMv_eq_zero_iff (b : R)).mp h)
  have hspos : gaussNormMv (s : R) ≠ 0 := fun h => hs ((gaussNormMv_eq_zero_iff (s : R)).mp h)
  rw [div_eq_div_iff hbpos hspos]
  exact hnorm


theorem gaussAbsFun_mul (x y : GFrac L m) :
    gaussAbsFun L m (x * y) = gaussAbsFun L m x * gaussAbsFun L m y := by
  classical
  obtain ⟨px, sx, hx⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) x
  obtain ⟨py, sy, hy⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) y
  rw [← hx, ← hy, ← IsLocalization.mk'_mul (GFrac L m) px py sx sy]
  rw [gaussAbsFun_mk', gaussAbsFun_mk', gaussAbsFun_mk']
  rw [Submonoid.coe_mul]
  simp only [gaussNormMv_mul]
  rw [div_mul_div_comm]

theorem gaussAbsFun_nonneg (x : GFrac L m) : 0 ≤ gaussAbsFun L m x := by
  classical
  obtain ⟨p, s, hp⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) x
  rw [← hp, gaussAbsFun_mk']
  exact div_nonneg (gaussNormMv_nonneg p) (gaussNormMv_nonneg _)

theorem gaussAbsFun_eq_zero {x : GFrac L m} :
    gaussAbsFun L m x = 0 ↔ x = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨p, s, hp⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) x
    rw [← hp, gaussAbsFun_mk'] at h
    have hspos : gaussNormMv (s : MvPolynomial (Fin m) L) ≠ 0 :=
      fun hzero => nzd_val_ne_zero s ((gaussNormMv_eq_zero_iff _).mp hzero)
    have hp0 : gaussNormMv p = 0 := by
      rcases div_eq_zero_iff.mp h with h1 | h1
      · exact h1
      · exact absurd h1 hspos
    have hpzero : p = 0 := (gaussNormMv_eq_zero_iff p).mp hp0
    rw [← hp, hpzero]
    simp
  · intro hx
    subst hx
    have h0 : (0 : GFrac L m) = IsLocalization.mk' (GFrac L m) 0 (1 : nonZeroDivisors (MvPolynomial (Fin m) L)) := by
      rw [IsLocalization.mk'_one]
      simp
    rw [h0, gaussAbsFun_mk']
    rw [(gaussNormMv_eq_zero_iff 0).mpr rfl]
    simp

private lemma gaussAbsFun_add_le_max_aux (x y : GFrac L m) :
    gaussAbsFun L m (x + y) ≤ max (gaussAbsFun L m x) (gaussAbsFun L m y) := by
  classical
  obtain ⟨px, sx, hx⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) x
  obtain ⟨py, sy, hy⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (MvPolynomial (Fin m) L)) y
  rw [← hx, ← hy, ← IsLocalization.mk'_add px py sx sy]
  rw [gaussAbsFun_mk', gaussAbsFun_mk', gaussAbsFun_mk']
  rw [Submonoid.coe_mul, gaussNormMv_mul]
  have hgsx : 0 < gaussNormMv (sx : MvPolynomial (Fin m) L) :=
    gaussNormMv_pos_of_ne_zero (nzd_val_ne_zero sx)
  have hgsy : 0 < gaussNormMv (sy : MvPolynomial (Fin m) L) :=
    gaussNormMv_pos_of_ne_zero (nzd_val_ne_zero sy)
  have hdenpos : 0 < gaussNormMv (sx : MvPolynomial (Fin m) L) *
      gaussNormMv (sy : MvPolynomial (Fin m) L) := mul_pos hgsx hgsy
  have hsum : gaussNormMv (px * (sy : MvPolynomial (Fin m) L) +
      py * (sx : MvPolynomial (Fin m) L)) ≤
      max (gaussNormMv (px * (sy : MvPolynomial (Fin m) L)))
          (gaussNormMv (py * (sx : MvPolynomial (Fin m) L))) :=
    gaussNormMv_add_le _ _
  rw [gaussNormMv_mul, gaussNormMv_mul] at hsum
  refine le_trans (div_le_div_of_nonneg_right hsum (le_of_lt hdenpos)) ?_
  rw [div_le_iff₀ hdenpos]
  apply max_le
  · calc gaussNormMv px * gaussNormMv (sy : MvPolynomial (Fin m) L)
        = (gaussNormMv px / gaussNormMv (sx : MvPolynomial (Fin m) L)) *
            (gaussNormMv (sx : MvPolynomial (Fin m) L) *
              gaussNormMv (sy : MvPolynomial (Fin m) L)) := by
          field_simp [ne_of_gt hgsx]
      _ ≤ max (gaussNormMv px / gaussNormMv (sx : MvPolynomial (Fin m) L))
              (gaussNormMv py / gaussNormMv (sy : MvPolynomial (Fin m) L)) *
            (gaussNormMv (sx : MvPolynomial (Fin m) L) *
              gaussNormMv (sy : MvPolynomial (Fin m) L)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hdenpos)
  · calc gaussNormMv py * gaussNormMv (sx : MvPolynomial (Fin m) L)
        = (gaussNormMv py / gaussNormMv (sy : MvPolynomial (Fin m) L)) *
            (gaussNormMv (sx : MvPolynomial (Fin m) L) *
              gaussNormMv (sy : MvPolynomial (Fin m) L)) := by
          field_simp [ne_of_gt hgsy]
      _ ≤ max (gaussNormMv px / gaussNormMv (sx : MvPolynomial (Fin m) L))
              (gaussNormMv py / gaussNormMv (sy : MvPolynomial (Fin m) L)) *
            (gaussNormMv (sx : MvPolynomial (Fin m) L) *
              gaussNormMv (sy : MvPolynomial (Fin m) L)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hdenpos)

theorem gaussAbsFun_add_le (x y : GFrac L m) :
    gaussAbsFun L m (x + y) ≤ gaussAbsFun L m x + gaussAbsFun L m y :=
  (gaussAbsFun_add_le_max_aux x y).trans
    (max_le_add_of_nonneg (gaussAbsFun_nonneg x) (gaussAbsFun_nonneg y))

theorem gaussAbsFun_add_le_max (x y : GFrac L m) :
    gaussAbsFun L m (x + y) ≤ max (gaussAbsFun L m x) (gaussAbsFun L m y) :=
  gaussAbsFun_add_le_max_aux x y

variable (L m)

/-- The Gauss absolute value on `L(t_1,…,t_m)`. -/
noncomputable def gaussAbs : AbsoluteValue (GFrac L m) ℝ where
  toFun := gaussAbsFun L m
  map_mul' := gaussAbsFun_mul
  nonneg' := gaussAbsFun_nonneg
  eq_zero' _ := gaussAbsFun_eq_zero
  add_le' := gaussAbsFun_add_le

/-- The Gauss completion of `L(t_1,…,t_m)`. -/
abbrev GaussCompletion := UniformSpace.Completion (WithAbs (gaussAbs L m))

/-- `L[t] → GaussCompletion L m`. -/
noncomputable def gaussPoly : MvPolynomial (Fin m) L →+* GaussCompletion L m :=
  (UniformSpace.Completion.coeRingHom).comp
    ((WithAbs.equiv (gaussAbs L m)).symm.toRingHom.comp (algebraMap _ (GFrac L m)))

/-- `L → GaussCompletion L m`. -/
noncomputable def gaussC : L →+* GaussCompletion L m := (gaussPoly L m).comp MvPolynomial.C

/-- The variable `t_i` in the Gauss completion. -/
noncomputable def gaussVar (i : Fin m) : GaussCompletion L m := gaussPoly L m (X i)

variable {L m}

/-- F3b-1. `‖p‖ = gaussNormMv p` in the completion; in particular `gaussC` is an isometry and
`‖t_i‖ = 1`. -/
theorem norm_gaussPoly (p : MvPolynomial (Fin m) L) : ‖gaussPoly L m p‖ = gaussNormMv p := by
  rw [gaussPoly]
  change ‖(((WithAbs.equiv (gaussAbs L m)).symm.toRingHom
      ((algebraMap (MvPolynomial (Fin m) L) (GFrac L m)) p)) :
      GaussCompletion L m)‖ = gaussNormMv p
  rw [UniformSpace.Completion.norm_coe]
  change ‖(WithAbs.toAbs (gaussAbs L m)
      ((algebraMap (MvPolynomial (Fin m) L) (GFrac L m)) p))‖ = gaussNormMv p
  rw [WithAbs.norm_toAbs_eq]
  change gaussAbsFun L m ((algebraMap (MvPolynomial (Fin m) L) (GFrac L m)) p) = gaussNormMv p
  rw [← IsLocalization.mk'_one (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (GFrac L m) p]
  rw [gaussAbsFun_mk']
  have h1 : gaussNormMv ((1 : nonZeroDivisors (MvPolynomial (Fin m) L)) :
      MvPolynomial (Fin m) L) = 1 := by
    rw [Submonoid.coe_one]
    have hC1 : (1 : MvPolynomial (Fin m) L) = C (1 : L) := by simp
    rw [hC1, gaussNormMv_C, norm_one]
  rw [h1, div_one]

theorem norm_gaussC (a : L) : ‖gaussC L m a‖ = ‖a‖ := by
  rw [gaussC]
  simp only [RingHom.comp_apply]
  rw [norm_gaussPoly]
  rw [gaussNormMv_C]

/-- The completion of an ultrametric normed additive group is ultrametric. -/
private lemma isUltrametricDist_completion {E : Type*} [NormedAddCommGroup E]
    [IsUltrametricDist E] :
    IsUltrametricDist (UniformSpace.Completion E) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
  intro x y
  have hclosed : IsClosed {p : UniformSpace.Completion E × UniformSpace.Completion E |
      ‖p.1 + p.2‖ ≤ max ‖p.1‖ ‖p.2‖} := by
    apply isClosed_le
    · exact continuous_norm.comp (continuous_fst.add continuous_snd)
    · exact (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
  have hdense : DenseRange (Prod.map
      (UniformSpace.Completion.coe' : E → UniformSpace.Completion E)
      (UniformSpace.Completion.coe' : E → UniformSpace.Completion E)) :=
    UniformSpace.Completion.denseRange_coe.prodMap UniformSpace.Completion.denseRange_coe
  have hsubset : Set.range (Prod.map
      (UniformSpace.Completion.coe' : E → UniformSpace.Completion E)
      (UniformSpace.Completion.coe' : E → UniformSpace.Completion E)) ⊆
      {p : UniformSpace.Completion E × UniformSpace.Completion E |
        ‖p.1 + p.2‖ ≤ max ‖p.1‖ ‖p.2‖} := by
    rintro ⟨a, b⟩ ⟨⟨u, v⟩, h⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Set.mem_ofPred_eq, UniformSpace.Completion.norm_coe]
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max u v
  have hall := hclosed.closure_subset_iff.mpr hsubset
  rw [hdense.closure_range] at hall
  exact hall (Set.mem_univ (x, y))

/-- F3b-2. The completion is ultrametric. -/
theorem isUltrametricDist_gaussCompletion : IsUltrametricDist (GaussCompletion L m) := by
  have : IsUltrametricDist (WithAbs (gaussAbs L m)) := by
    refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
    intro a b
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    change gaussAbsFun L m (WithAbs.ofAbs a + WithAbs.ofAbs b) ≤
      max (gaussAbsFun L m (WithAbs.ofAbs a)) (gaussAbsFun L m (WithAbs.ofAbs b))
    exact gaussAbsFun_add_le_max (WithAbs.ofAbs a) (WithAbs.ofAbs b)
  exact isUltrametricDist_completion

/-! ### Helper lemmas for F3c -/

private lemma exists_norm_eq_gaussNormMv {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) :
    ∃ c : L, gaussNormMv p = ‖c‖ := by
  obtain ⟨e, he, hval⟩ := Finset.exists_mem_eq_sup'
    (MvPolynomial.support_nonempty.mpr hp) (fun e => ‖p.coeff e‖)
  refine ⟨p.coeff e, ?_⟩
  rw [gaussNormMv_eq_sup' (MvPolynomial.support_nonempty.mpr hp), hval]

private lemma exists_norm_eq_gaussAbsFun {z : GFrac L m} (hz : z ≠ 0) :
    ∃ c : L, gaussAbsFun L m z = ‖c‖ := by
  classical
  let R := MvPolynomial (Fin m) L
  let M : Submonoid R := nonZeroDivisors R
  let a : R := (IsLocalization.sec M z).1
  let b : M := (IsLocalization.sec M z).2
  have hsec : z = IsLocalization.mk' (GFrac L m) a b :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr (IsLocalization.sec_spec M z).symm).symm
  have ha : a ≠ 0 := by
    intro h0
    apply hz
    rw [hsec, h0]
    simp
  have hb : (b : R) ≠ 0 := nzd_val_ne_zero b
  have hzform : gaussAbsFun L m z = gaussNormMv a / gaussNormMv (b : R) := rfl
  obtain ⟨c, hc⟩ := exists_norm_eq_gaussNormMv ha
  obtain ⟨d, hd⟩ := exists_norm_eq_gaussNormMv hb
  have hdpos : 0 < ‖d‖ := by
    rw [← hd]; exact lt_of_le_of_ne (gaussNormMv_nonneg _)
      (Ne.symm (fun h0 => hb ((gaussNormMv_eq_zero_iff _).mp h0)))
  refine ⟨c / d, ?_⟩
  rw [hzform, hc, hd, norm_div]

/-- F3c-1. Value group: every nonzero element of the Gauss completion has the norm of an element
of `L`. -/
theorem exists_norm_eq_gaussCompletion {x : GaussCompletion L m} (hx : x ≠ 0) :
    ∃ y : L, ‖x‖ = ‖y‖ := by
  classical
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨z0, hz0⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hxpos
  haveI : IsUltrametricDist (GaussCompletion L m) := isUltrametricDist_gaussCompletion
  have hdist : ‖((z0 : GaussCompletion L m) - x)‖ < ‖x‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hz0
  have hnorm : ‖(z0 : GaussCompletion L m)‖ = ‖x‖ := by
    have he : ‖(z0 : GaussCompletion L m) - x‖ < ‖x‖ := hdist
    have h1 : ‖x‖ ≤ max ‖(z0 : GaussCompletion L m)‖ ‖x - (z0 : GaussCompletion L m)‖ := by
      have hxeq : x = (z0 : GaussCompletion L m) + (x - (z0 : GaussCompletion L m)) := by abel
      conv_lhs => rw [hxeq]
      exact IsUltrametricDist.norm_add_le_max _ _
    have h2 : ‖(z0 : GaussCompletion L m)‖ ≤ max ‖x‖ ‖(z0 : GaussCompletion L m) - x‖ := by
      have hzeq : (z0 : GaussCompletion L m) = x + ((z0 : GaussCompletion L m) - x) := by abel
      conv_lhs => rw [hzeq]
      exact IsUltrametricDist.norm_add_le_max _ _
    have hsubx : ‖x - (z0 : GaussCompletion L m)‖ < ‖x‖ := by
      rw [norm_sub_rev]; exact he
    have hle1 : ‖x‖ ≤ ‖(z0 : GaussCompletion L m)‖ := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hsubx)
    have hle2 : ‖(z0 : GaussCompletion L m)‖ ≤ ‖x‖ := by
      have h2' := h2
      rw [max_eq_left (le_of_lt he)] at h2'
      exact h2'
    exact le_antisymm hle2 hle1
  have hz0norm : ‖(z0 : GaussCompletion L m)‖ = gaussAbsFun L m (WithAbs.ofAbs z0) :=
    (UniformSpace.Completion.norm_coe z0).trans (WithAbs.norm_eq_apply_ofAbs (gaussAbs L m) z0)
  have hz0ne : WithAbs.ofAbs z0 ≠ 0 := by
    intro h0
    have : (z0 : GaussCompletion L m) = 0 := by
      have hz0zero : z0 = 0 := by
        apply WithAbs.ofAbs_injective
        rw [h0]
        rfl
      rw [hz0zero]
      simp
    have : ‖x‖ = 0 := by rw [← hnorm, this, norm_zero]
    exact hxpos.ne' this
  obtain ⟨c, hc⟩ := exists_norm_eq_gaussAbsFun hz0ne
  exact ⟨c, by rw [← hnorm, hz0norm, hc]⟩


/-- F3c-2. Density of fractions with explicit norm: every `x` with `‖x‖ ≤ 1` is within `< 1`
of `gaussPoly p / gaussPoly s` with `gaussNormMv s = 1` and `gaussNormMv p ≤ 1`. -/
private lemma norm_gaussPoly_coe (q : MvPolynomial (Fin m) L) :
    gaussPoly L m q =
      ((WithAbs.toAbs (gaussAbs L m)
        (algebraMap (MvPolynomial (Fin m) L) (GFrac L m) q)) :
        GaussCompletion L m) := by
  rw [gaussPoly]
  change ((WithAbs.equiv (gaussAbs L m)).symm (algebraMap (MvPolynomial (Fin m) L) (GFrac L m) q) :
    GaussCompletion L m) = _
  rw [WithAbs.equiv_symm_apply]

theorem exists_frac_near (x : GaussCompletion L m) (hx : ‖x‖ ≤ 1) :
    ∃ p s : MvPolynomial (Fin m) L, gaussNormMv s = 1 ∧ gaussNormMv p ≤ 1 ∧
      ‖x - gaussPoly L m p / gaussPoly L m s‖ < 1 := by
  classical
  have hultra : IsUltrametricDist (GaussCompletion L m) := isUltrametricDist_gaussCompletion
  obtain ⟨z0, hz0dist⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x zero_lt_one
  have hz0diff : ‖(z0 : GaussCompletion L m) - x‖ < 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hz0dist
  have hz0le : ‖(z0 : GaussCompletion L m)‖ ≤ 1 := by
    have h1 : ‖(z0 : GaussCompletion L m)‖ ≤
        max ‖x‖ ‖(z0 : GaussCompletion L m) - x‖ := by
      have hzeq : (z0 : GaussCompletion L m) = x + ((z0 : GaussCompletion L m) - x) := by abel
      conv_lhs => rw [hzeq]
      exact IsUltrametricDist.norm_add_le_max _ _
    exact h1.trans (max_le hx (le_of_lt hz0diff))
  have hzabsle : gaussAbsFun L m z0.ofAbs ≤ 1 := by
    have hnorm : ‖(z0 : GaussCompletion L m)‖ = gaussAbsFun L m z0.ofAbs :=
      (UniformSpace.Completion.norm_coe z0).trans (WithAbs.norm_eq_apply_ofAbs (gaussAbs L m) z0)
    rw [← hnorm]; exact hz0le
  let R := MvPolynomial (Fin m) L
  let M : Submonoid R := nonZeroDivisors R
  let z : GFrac L m := z0.ofAbs
  let a : R := (IsLocalization.sec M z).1
  let b : M := (IsLocalization.sec M z).2
  have hsec : z = IsLocalization.mk' (GFrac L m) a b :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr (IsLocalization.sec_spec M z).symm).symm
  have hb : (b : R) ≠ 0 := nzd_val_ne_zero b
  have hzform : gaussAbsFun L m z = gaussNormMv a / gaussNormMv (b : R) := rfl
  have hdenpos : 0 < gaussNormMv (b : R) := gaussNormMv_pos_of_ne_zero hb
  obtain ⟨d, hd⟩ := exists_norm_eq_gaussNormMv hb
  have hdpos : 0 < ‖d‖ := by rw [← hd]; exact hdenpos
  have hdne : d ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  let c : R := MvPolynomial.C (d⁻¹)
  have hc_norm : gaussNormMv c = ‖d‖⁻¹ := by
    change gaussNormMv (MvPolynomial.C (d⁻¹) : R) = ‖d‖⁻¹
    rw [gaussNormMv_C, norm_inv]
  have hs_norm : gaussNormMv ((b : R) * c) = 1 := by
    rw [gaussNormMv_mul, hd, hc_norm]
    exact mul_inv_cancel₀ hdpos.ne'
  have hp_le : gaussNormMv (a * c) ≤ 1 := by
    have hab : gaussNormMv a ≤ gaussNormMv (b : R) := by
      have h := hzabsle
      rw [hzform] at h
      rwa [div_le_one hdenpos] at h
    have hab' : gaussNormMv a ≤ ‖d‖ := by rw [← hd]; exact hab
    rw [gaussNormMv_mul, hc_norm]
    calc gaussNormMv a * ‖d‖⁻¹ ≤ ‖d‖ * ‖d‖⁻¹ :=
          mul_le_mul_of_nonneg_right hab' (inv_nonneg.mpr (norm_nonneg d))
      _ = 1 := mul_inv_cancel₀ hdpos.ne'
  have hc_ne : c ≠ 0 := by
    change MvPolynomial.C (d⁻¹) ≠ (0 : R)
    rw [MvPolynomial.C_ne_zero]
    exact inv_ne_zero hdne
  have hgc_ne : gaussPoly L m c ≠ 0 := by
    have hn : ‖gaussPoly L m c‖ = ‖d‖⁻¹ := by
      rw [norm_gaussPoly, hc_norm]
    refine norm_ne_zero_iff.mp ?_
    rw [hn]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hdne)
  have hgb_ne : gaussPoly L m (b : R) ≠ 0 := by
    have hn : ‖gaussPoly L m (b : R)‖ = ‖d‖ := by
      rw [norm_gaussPoly, hd]
    refine norm_ne_zero_iff.mp ?_
    rw [hn]
    exact hdpos.ne'
  have hquot : gaussPoly L m (a * c) / gaussPoly L m ((b : R) * c) =
      gaussPoly L m a / gaussPoly L m (b : R) := by
    rw [map_mul, map_mul, mul_div_mul_right _ _ hgc_ne]
  have hz0_div : z0 = WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) a) /
      WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) b) := by
    have hb0 : algebraMap R (GFrac L m) (b : R) ≠ 0 := by
      intro h0
      exact hb (IsFractionRing.injective R (GFrac L m) (h0.trans (map_zero _).symm))
    have hz_div : z = algebraMap R (GFrac L m) a / algebraMap R (GFrac L m) b := by
      rw [hsec, IsLocalization.mk'_eq_iff_eq_mul]
      field_simp [hb0]
    have h := congrArg (WithAbs.toAbs (gaussAbs L m)) hz_div
    rw [WithAbs.toAbs_ofAbs] at h
    have hdiv : WithAbs.toAbs (gaussAbs L m)
        (algebraMap R (GFrac L m) a / algebraMap R (GFrac L m) b) =
        WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) a) /
          WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) b) := by
      simp only [WithAbs.toAbs_div]
    rw [← hdiv]
    exact h
  have hquot_eq : gaussPoly L m a / gaussPoly L m (b : R) = (z0 : GaussCompletion L m) := by
    rw [norm_gaussPoly_coe a, norm_gaussPoly_coe (b : R)]
    symm
    rw [hz0_div]
    have hcoe_div : (((WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) a) /
        WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) b)) :
          WithAbs (gaussAbs L m)) : GaussCompletion L m) =
        ((WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) a) :
          WithAbs (gaussAbs L m)) : GaussCompletion L m) /
        ((WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) b) :
          WithAbs (gaussAbs L m)) : GaussCompletion L m) := by
      change UniformSpace.Completion.coeRingHom
        (WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) a) /
         WithAbs.toAbs (gaussAbs L m) (algebraMap R (GFrac L m) b)) = _
      rw [map_div₀]
      rfl
    rw [hcoe_div]
  refine ⟨a * c, (b : R) * c, hs_norm, hp_le, ?_⟩
  rw [hquot, hquot_eq, norm_sub_rev]
  exact hz0diff

end GaussAbs

section Tate

/-- The Tate algebra `K⟨Y_1,…,Y_n⟩` (restricted power series at unit polyradius). This is
definitionally Tau Ceti's `Tate (Fin n)`. -/
abbrev TateAlg (K : Type*) [NormedField K] [IsUltrametricDist K] (n : ℕ) :=
  ↥(MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => (1 : ℝ)))

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

/-- Polynomials as elements of the Tate algebra. -/
noncomputable def polyToTate : MvPolynomial (Fin n) K →+* TateAlg K n :=
  (MvPolynomial.coeToMvPowerSeries.ringHom).codRestrict _ fun p =>
    MvPowerSeries.IsRestricted.mem_subring.mpr
      (MvPowerSeries.isRestricted_of_finite_support _
        (p.support.finite_toSet.subset fun t ht => by
          simpa [MvPolynomial.coeff_coe] using ht))

/-- The Gauss norm on the Tate algebra (Mathlib's `MvPowerSeries.gaussNorm` at radius 1). -/
noncomputable def tateNorm (f : TateAlg K n) : ℝ :=
  MvPowerSeries.gaussNorm (fun x : K => ‖x‖) (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin n) K)

/-! ### Helper lemmas for F3b-3 and F3b-4 -/

private lemma coeff_polyToTate (p : MvPolynomial (Fin n) K) (t : Fin n →₀ ℕ) :
    MvPowerSeries.coeff t ((polyToTate p : TateAlg K n) : MvPowerSeries (Fin n) K) = p.coeff t := by
  change MvPowerSeries.coeff t (↑p : MvPowerSeries (Fin n) K) = p.coeff t
  exact MvPolynomial.coeff_coe p t

private lemma tateNorm_polyToTate (p : MvPolynomial (Fin n) K) :
    tateNorm (polyToTate p) = gaussNormMv p := by
  classical
  by_cases hp : p = 0
  · subst hp
    have h0 : polyToTate (0 : MvPolynomial (Fin n) K) = 0 := map_zero _
    rw [h0]
    simp [tateNorm, gaussNormMv]
  · have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    rw [gaussNormMv_eq_sup' hsupp]
    rw [tateNorm, MvPowerSeries.gaussNorm]
    have hterm : ∀ t : Fin n →₀ ℕ,
        (fun x : K => ‖x‖) (MvPowerSeries.coeff t ((polyToTate p : TateAlg K n) : MvPowerSeries (Fin n) K)) *
          t.prod (fun x e => (1 : ℝ) ^ e) = ‖p.coeff t‖ := by
      intro t
      rw [coeff_polyToTate p t]
      simp
    simp_rw [hterm]
    have hs := hsupp
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      by_cases ht : t ∈ p.support
      · exact Finset.le_sup' (fun e => ‖p.coeff e‖) ht
      · have hcoeff0 : p.coeff t = 0 := by
          by_contra hne
          exact ht (MvPolynomial.mem_support_iff.mpr hne)
        change ‖p.coeff t‖ ≤ _
        rw [hcoeff0, norm_zero]
        obtain ⟨m, hm⟩ := hs
        exact (norm_nonneg _).trans (Finset.le_sup' (fun e => ‖p.coeff e‖) hm)
    · have hbdd : BddAbove (Set.range fun t : Fin n →₀ ℕ => ‖p.coeff t‖) := by
        refine ⟨p.support.sup' hsupp (fun e => ‖p.coeff e‖), ?_⟩
        rintro _ ⟨t, rfl⟩
        by_cases ht : t ∈ p.support
        · exact Finset.le_sup' (fun e => ‖p.coeff e‖) ht
        · have hcoeff0 : p.coeff t = 0 := by
            by_contra hne
            exact ht (MvPolynomial.mem_support_iff.mpr hne)
          change ‖p.coeff t‖ ≤ _
          rw [hcoeff0, norm_zero]
          obtain ⟨m, hm⟩ := hsupp
          exact (norm_nonneg _).trans (Finset.le_sup' (fun e => ‖p.coeff e‖) hm)
      refine (Finset.sup'_le_iff hsupp (fun e => ‖p.coeff e‖)).mpr fun t ht => ?_
      exact le_ciSup hbdd t

private lemma dense_range_polyToTate :
    DenseRange (polyToTate (K := K) (n := n)) := by
  classical
  let c : Fin n → ℝ := fun _ => 1
  let gen : (Fin n →₀ ℕ) × K → TateAlg K n := fun x =>
    ⟨MvPowerSeries.monomial x.1 x.2, MvPowerSeries.isRestricted_monomial c x.1 x.2⟩
  have hgen : ∀ x, gen x ∈ Set.range (polyToTate (K := K) (n := n)) := by
    rintro ⟨t, a⟩
    refine ⟨MvPolynomial.monomial t a, ?_⟩
    apply Subtype.ext
    simp [gen, polyToTate, MvPolynomial.coe_monomial]
  let Rsub : AddSubgroup (TateAlg K n) :=
    { carrier := Set.range (polyToTate (K := K) (n := n))
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, map_add _ _ _⟩
      neg_mem' := by
        rintro a ⟨p, rfl⟩
        exact ⟨-p, map_neg _ _⟩ }
  have hsub : (↑(AddSubgroup.closure (gen '' (Set.univ ×ˢ (Set.univ : Set K)))) :
      Set (TateAlg K n)) ⊆ Set.range (polyToTate (K := K) (n := n)) := by
    have hK : (gen '' (Set.univ ×ˢ (Set.univ : Set K))) ⊆ (Rsub : Set (TateAlg K n)) := by
      rintro _ ⟨x, _, rfl⟩
      exact hgen x
    have hcl := (AddSubgroup.closure_le Rsub).mpr hK
    intro x hx
    exact hcl hx
  have hd := MvPowerSeries.dense_closure_monomial (R := K) (c := c)
    (hc := fun _ => ⟨one_pos⟩) (s := (Set.univ : Set K)) dense_univ
  have hd' : Dense (↑(AddSubgroup.closure (gen '' (Set.univ ×ˢ (Set.univ : Set K)))) :
      Set (TateAlg K n)) := by
    simpa [gen, c] using hd
  exact hd'.mono hsub

private lemma gaussNormMv_neg (p : MvPolynomial (Fin n) K) :
    gaussNormMv (-p) = gaussNormMv p := by
  classical
  rw [gaussNormMv, gaussNormMv]
  congr 1
  apply Finset.sup_congr
  · rw [MvPolynomial.support_neg]
  · intro m hm
    rw [MvPolynomial.coeff_neg]
    simp

private noncomputable def polyRingNorm : RingNorm (MvPolynomial (Fin n) K) where
  toFun := gaussNormMv
  map_zero' := (gaussNormMv_eq_zero_iff 0).mpr rfl
  add_le' := fun p q =>
    (gaussNormMv_add_le p q).trans
      (max_le_add_of_nonneg (gaussNormMv_nonneg p) (gaussNormMv_nonneg q))
  neg' := gaussNormMv_neg
  mul_le' := fun p q => by rw [gaussNormMv_mul]
  eq_zero_of_map_eq_zero' := fun p hp => (gaussNormMv_eq_zero_iff p).mp hp

private lemma tateNorm_eq_norm (f : TateAlg K n) : tateNorm f = ‖f‖ := by
  have h := MvPowerSeries.norm_eq_gaussNorm (R := K) (c := fun _ : Fin n => (1 : ℝ))
    (hc := fun _ => ⟨one_pos⟩) (f := f)
  -- h : ‖f‖ = gaussNorm norm c ↑f
  rw [tateNorm]
  change MvPowerSeries.gaussNorm (fun x : K => ‖x‖) (fun _ : Fin n => (1 : ℝ))
    (f : MvPowerSeries (Fin n) K) = ‖f‖
  rw [h]

private noncomputable def embPoly (k : ℕ) : Polynomial K →+* MvPolynomial (Fin (k + 1)) K :=
  Polynomial.eval₂RingHom (MvPolynomial.C) (MvPolynomial.X (0 : Fin (k + 1)))

private lemma embPoly_monomial (k n : ℕ) (a : K) :
    embPoly k (Polynomial.monomial n a) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin (k + 1)) n) a := by
  rw [embPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  simp [MvPolynomial.monomial_eq]

private lemma embPoly_coeff (k : ℕ) (p : Polynomial K) (t : Fin (k + 1) →₀ ℕ) :
    (embPoly k p).coeff t = ∑ n ∈ p.support,
      if t = Finsupp.single (0 : Fin (k + 1)) n then p.coeff n else 0 := by
  conv_lhs => rw [← Polynomial.sum_monomial_eq p]
  simp [embPoly_monomial, MvPolynomial.coeff_monomial, Polynomial.sum, eq_comm]

private lemma single_inj (k : ℕ) : Function.Injective
    (fun n : ℕ => Finsupp.single (0 : Fin (k + 1)) n) := by
  intro n m h
  simpa using congrArg (fun f : Fin (k + 1) →₀ ℕ => f 0) h

private lemma embPoly_coeff_single (k : ℕ) (p : Polynomial K) (n : ℕ) :
    (embPoly k p).coeff (Finsupp.single (0 : Fin (k + 1)) n) = p.coeff n := by
  rw [embPoly_coeff]
  have hconv : ∀ m, (if Finsupp.single (0 : Fin (k + 1)) n = Finsupp.single 0 m
      then p.coeff m else 0) = if n = m then p.coeff m else 0 := by
    intro m
    by_cases h : n = m
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin (k + 1)) n ≠ Finsupp.single 0 m :=
        fun he => h (single_inj k he)
      simp [h, hne]
  simp_rw [hconv]
  have hconv2 : ∀ x, (if n = x then p.coeff x else 0) =
      if x = n then p.coeff x else 0 := by
    intro x; by_cases h : n = x
    · subst h; simp
    · have h' : ¬ x = n := fun hx => h hx.symm
      simp [h, h']
  simp_rw [hconv2]
  rw [Finset.sum_ite_eq']
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma embPoly_support (k : ℕ) (p : Polynomial K) :
    (embPoly k p).support =
      p.support.image (fun n : ℕ => Finsupp.single (0 : Fin (k + 1)) n) := by
  ext t
  rw [Finset.mem_image, MvPolynomial.mem_support_iff]
  constructor
  · intro h
    rw [embPoly_coeff] at h
    by_contra hmem
    apply h
    refine Finset.sum_eq_zero fun n hn => ?_
    have hne : t ≠ Finsupp.single (0 : Fin (k + 1)) n := by
      intro he
      exact hmem ⟨n, hn, he.symm⟩
    simp [hne]
  · rintro ⟨n, hn, rfl⟩
    rw [embPoly_coeff_single]
    exact Polynomial.mem_support_iff.mp hn

private noncomputable def powerNormAbv : AbsoluteValue K ℝ where
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun x => norm_eq_zero
  add_le' := norm_add_le

private lemma gaussNormMv_embPoly (k : ℕ) (p : Polynomial K) :
    gaussNormMv (embPoly k p) = Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p := by
  classical
  by_cases hp : p = 0
  · subst hp
    simp [gaussNormMv, embPoly]
  · have hsuppp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
    have hsupp : (embPoly k p).support.Nonempty := by
      rw [embPoly_support]
      exact hsuppp.image _
    rw [gaussNormMv_eq_sup' hsupp]
    rw [Polynomial.gaussNorm, dif_pos hsuppp]
    simp only [powerNormAbv, one_pow, mul_one]
    change (embPoly k p).support.sup' hsupp (fun t => ‖(embPoly k p).coeff t‖) =
      p.support.sup' hsuppp (fun n => ‖p.coeff n‖)
    apply le_antisymm
    · refine (Finset.sup'_le_iff hsupp _).mpr ?_
      intro t ht
      rw [embPoly_support, Finset.mem_image] at ht
      obtain ⟨n, hn, rfl⟩ := ht
      rw [embPoly_coeff_single]
      exact Finset.le_sup' (fun i => ‖p.coeff i‖) hn
    · refine (Finset.sup'_le_iff hsuppp _).mpr ?_
      intro n hn
      have hmem : Finsupp.single (0 : Fin (k + 1)) n ∈ (embPoly k p).support := by
        rw [embPoly_support]
        exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
      have hle := Finset.le_sup' (fun t => ‖(embPoly k p).coeff t‖) hmem
      rwa [embPoly_coeff_single] at hle

private noncomputable def polyToPs :
    Polynomial K →+* ↥(PowerSeries.IsRestricted.subring (R := K) 1) :=
  (TauCeti.PowerSeries.polynomialToRestricted (R := K) 1).toRingHom

private noncomputable def polyToGauss (k : ℕ) :
    Polynomial K →+* GaussCompletion K (k + 1) :=
  (gaussPoly K (k + 1)).comp (embPoly k)

private lemma poly_gaussNorm_neg (p : Polynomial K) :
    Polynomial.gaussNorm (powerNormAbv (K := K)) 1 (-p) =
      Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p := by
  classical
  by_cases hp : p = 0
  · subst hp; simp
  · have hneg : -p ≠ 0 := neg_ne_zero.mpr hp
    have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
    have hsuppn : (-p).support.Nonempty := Polynomial.support_nonempty.mpr hneg
    unfold Polynomial.gaussNorm
    rw [dif_pos hsuppn, dif_pos hsupp]
    have hsuppeq : (-p).support = p.support := by
      ext n
      simp [Polynomial.mem_support_iff, Polynomial.coeff_neg]
    -- avoid rewriting under sup'
    apply le_antisymm
    · refine (Finset.sup'_le_iff hsuppn _).mpr fun n hn => ?_
      have hn' : n ∈ p.support := by
        simpa [hsuppeq] using hn
      have h := Finset.le_sup' (fun i => (powerNormAbv (K := K)) (p.coeff i) * 1 ^ i) hn'
      have hlhs : (powerNormAbv (K := K)) ((-p).coeff n) * 1 ^ n =
          (powerNormAbv (K := K)) (p.coeff n) * 1 ^ n := by
        rw [Polynomial.coeff_neg]
        exact congrArg (fun t => t * 1 ^ n) (norm_neg (p.coeff n))
      rw [hlhs]
      exact h
    · refine (Finset.sup'_le_iff hsupp _).mpr fun n hn => ?_
      have hn' : n ∈ (-p).support := by
        simpa [hsuppeq] using hn
      have h := Finset.le_sup' (fun i => (powerNormAbv (K := K)) ((-p).coeff i) * 1 ^ i) hn'
      have hlhs : (powerNormAbv (K := K)) ((-p).coeff n) * 1 ^ n =
          (powerNormAbv (K := K)) (p.coeff n) * 1 ^ n := by
        rw [Polynomial.coeff_neg]
        exact congrArg (fun t => t * 1 ^ n) (norm_neg (p.coeff n))
      rw [hlhs] at h
      exact h

private lemma hna_powerNormAbv : IsNonarchimedean ⇑(powerNormAbv (K := K)) :=
  fun a b => IsUltrametricDist.norm_add_le_max a b

private noncomputable def poly1RingNorm : RingNorm (Polynomial K) where
  toFun := Polynomial.gaussNorm (powerNormAbv (K := K)) 1
  map_zero' := Polynomial.gaussNorm_zero (powerNormAbv (K := K)) 1
  add_le' := fun p q =>
    let h := Polynomial.isNonarchimedean_gaussNorm (powerNormAbv (K := K)) hna_powerNormAbv (zero_le_one)
    (h p q).trans (max_le_add_of_nonneg
      (Polynomial.gaussNorm_nonneg (powerNormAbv (K := K)) p zero_le_one)
      (Polynomial.gaussNorm_nonneg (powerNormAbv (K := K)) q zero_le_one))
  neg' := poly_gaussNorm_neg
  mul_le' := fun p q =>
    Polynomial.gaussNorm_mul_le (powerNormAbv (K := K)) hna_powerNormAbv p q zero_le_one
  eq_zero_of_map_eq_zero' := fun p hp =>
    (Polynomial.gaussNorm_eq_zero_iff (powerNormAbv (K := K)) p
      (fun x hx => norm_eq_zero.mp hx) zero_lt_one).mp hp

private lemma norm_polyToPs (p : Polynomial K) :
    ‖polyToPs (K := K) p‖ = Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p := by
  rw [TauCeti.PowerSeries.norm_eq_gaussNorm]
  change PowerSeries.gaussNorm (fun x : K => ‖x‖) 1 (↑p : PowerSeries K) =
    Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p
  rw [← Polynomial.gaussNorm_coe_powerSeries (powerNormAbv (K := K)) p zero_le_one]
  rfl

private lemma dense_range_polyToPs :
    DenseRange (polyToPs (K := K)) := by
  intro f
  have h := TauCeti.PowerSeries.tendsto_trunc_atTop (c := (1 : ℝ)) f
  refine mem_closure_of_tendsto h (Filter.Eventually.of_forall fun n => ?_)
  refine ⟨((f : PowerSeries K).trunc n : Polynomial K), ?_⟩
  apply Subtype.ext
  simp [polyToPs, TauCeti.PowerSeries.coe_polynomialToRestricted]

/-- F3b-3. For complete `K`, the Tate algebra embeds isometrically into the Gauss completion,
compatibly with polynomials. -/
theorem exists_tateToGauss [CompleteSpace K] :
    ∃ φ : TateAlg K n →+* GaussCompletion K n,
      (∀ p, φ (polyToTate p) = gaussPoly K n p) ∧ (∀ f, ‖φ f‖ = tateNorm f) ∧
      Function.Injective φ := by
  classical
  letI : NormedRing (MvPolynomial (Fin n) K) := RingNorm.toNormedRing (polyRingNorm (K := K) (n := n))
  letI : UniformSpace (MvPolynomial (Fin n) K) := PseudoMetricSpace.toUniformSpace
  haveI : IsUltrametricDist (MvPolynomial (Fin n) K) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun p q => gaussNormMv_add_le p q)
  have hpoly_norm : ∀ p : MvPolynomial (Fin n) K,
      ‖polyToTate p‖ = ‖p‖ := by
    intro p
    rw [← tateNorm_eq_norm (polyToTate p), tateNorm_polyToTate]
    rfl
  have hgauss_norm : ∀ p : MvPolynomial (Fin n) K,
      ‖gaussPoly K n p‖ = ‖p‖ := by
    intro p
    rw [norm_gaussPoly]
    rfl
  have hpoly_isom : Isometry (polyToTate (K := K) (n := n)) := by
    apply Isometry.of_dist_eq
    intro p q
    have hsub : polyToTate (K := K) (n := n) p - polyToTate q =
        polyToTate (p - q) := (map_sub (polyToTate (K := K) (n := n)) p q).symm
    rw [dist_eq_norm, dist_eq_norm, hsub, hpoly_norm]
  have hgauss_isom : Isometry (gaussPoly K n) := by
    apply Isometry.of_dist_eq
    intro p q
    have hsub : gaussPoly K n p - gaussPoly K n q = gaussPoly K n (p - q) :=
      (map_sub (gaussPoly K n) p q).symm
    rw [dist_eq_norm, dist_eq_norm, hsub, hgauss_norm]
  have hpoly_ue : IsUniformInducing (polyToTate (K := K) (n := n)) :=
    hpoly_isom.isUniformInducing
  have hpoly_dr : DenseRange (polyToTate (K := K) (n := n)) := dense_range_polyToTate
  have hgauss_uc : UniformContinuous (gaussPoly K n) := hgauss_isom.uniformContinuous
  let φ : TateAlg K n →+* GaussCompletion K n :=
    IsDenseInducing.extendRingHom hpoly_ue hpoly_dr hgauss_uc
  have hφ_poly : ∀ p, φ (polyToTate p) = gaussPoly K n p := by
    intro p
    change (hpoly_ue.isDenseInducing hpoly_dr).extend (gaussPoly K n) (polyToTate p) = gaussPoly K n p
    exact (hpoly_ue.isDenseInducing hpoly_dr).extend_eq hgauss_uc.continuous p
  have hφ_uc : UniformContinuous φ := by
    change UniformContinuous ((hpoly_ue.isDenseInducing hpoly_dr).extend (gaussPoly K n))
    exact uniformContinuous_uniformly_extend hpoly_ue hpoly_dr hgauss_uc
  have hnorm_all : ∀ f : TateAlg K n, ‖φ f‖ = tateNorm f := by
    have hcont_norm : Continuous fun f : TateAlg K n => ‖φ f‖ :=
      continuous_norm.comp hφ_uc.continuous
    have hcont_tate : Continuous (fun f : TateAlg K n => tateNorm f) := by
      have heq : (fun f : TateAlg K n => tateNorm f) = fun f => ‖f‖ := by
        funext f; exact tateNorm_eq_norm f
      rw [heq]; exact continuous_norm
    have hclosed : IsClosed {f : TateAlg K n | ‖φ f‖ = tateNorm f} :=
      isClosed_eq hcont_norm hcont_tate
    have hsubset : Set.range (polyToTate (K := K) (n := n)) ⊆
        {f : TateAlg K n | ‖φ f‖ = tateNorm f} := by
      rintro _ ⟨p, rfl⟩
      change ‖φ (polyToTate p)‖ = tateNorm (polyToTate p)
      rw [hφ_poly p, norm_gaussPoly, tateNorm_polyToTate]
    intro f
    have hcl := hclosed.closure_subset_iff.mpr hsubset
    rw [hpoly_dr.closure_range] at hcl
    exact hcl (Set.mem_univ f)
  have hinj : Function.Injective φ := by
    intro f g hfg
    have hsub : φ (f - g) = 0 := (map_sub φ f g).trans (by rw [hfg, sub_self])
    have hnorm0 : ‖φ (f - g)‖ = 0 := by rw [hsub, norm_zero]
    have htate0 : tateNorm (f - g) = 0 := by rw [← hnorm_all (f - g)]; exact hnorm0
    have hnorm_fg : ‖f - g‖ = 0 := by
      rw [← tateNorm_eq_norm (f - g)]
      exact htate0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_fg)
  exact ⟨φ, hφ_poly, hnorm_all, hinj⟩

/-- F3b-4. Power series in `M⟨t⟩` (restricted at radius 1) embed isometrically into the Gauss
completion `GaussCompletion M (k+1)` with `t ↦ t_0` (variable `0`), compatibly with constants. -/
theorem exists_psToGauss [CompleteSpace K] (k : ℕ) :
    ∃ φ : ↥(PowerSeries.IsRestricted.subring (R := K) 1) →+* GaussCompletion K (k + 1),
      (∀ a : K, φ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
        gaussC K (k + 1) a) ∧
      φ ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ =
        gaussVar K (k + 1) 0 ∧
      (∀ f, ‖φ f‖ = (f : PowerSeries K).gaussNorm (fun x => ‖x‖) 1) ∧ Function.Injective φ := by
  classical
  letI : NormedRing (Polynomial K) := RingNorm.toNormedRing (poly1RingNorm (K := K))
  letI : UniformSpace (Polynomial K) := PseudoMetricSpace.toUniformSpace
  haveI : IsUltrametricDist (Polynomial K) := by
    refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
    exact Polynomial.isNonarchimedean_gaussNorm (powerNormAbv (K := K)) hna_powerNormAbv zero_le_one
  have hps_norm_eq (f : ↥(PowerSeries.IsRestricted.subring (R := K) 1)) :
      (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1 = ‖f‖ := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm]
  have hnorm_poly : ∀ p : Polynomial K, ‖polyToPs (K := K) p‖ = ‖p‖ := by
    intro p
    rw [norm_polyToPs]
    rfl
  have hnorm_gauss : ∀ p : Polynomial K, ‖polyToGauss k p‖ = ‖p‖ := by
    intro p
    change ‖gaussPoly K (k + 1) (embPoly k p)‖ = Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p
    rw [norm_gaussPoly, gaussNormMv_embPoly]
  have hps_isom : Isometry (polyToPs (K := K)) := by
    apply Isometry.of_dist_eq
    intro p q
    have hsub : polyToPs (K := K) p - polyToPs q = polyToPs (p - q) :=
      (map_sub (polyToPs (K := K)) p q).symm
    rw [dist_eq_norm, dist_eq_norm, hsub, hnorm_poly]
  have hgauss_isom : Isometry (polyToGauss (K := K) k) := by
    apply Isometry.of_dist_eq
    intro p q
    have hsub : polyToGauss (K := K) k p - polyToGauss (K := K) k q = polyToGauss (K := K) k (p - q) :=
      (map_sub (polyToGauss (K := K) k) p q).symm
    rw [dist_eq_norm, dist_eq_norm, hsub, hnorm_gauss]
  have hps_ue : IsUniformInducing (polyToPs (K := K)) := hps_isom.isUniformInducing
  have hps_dr : DenseRange (polyToPs (K := K)) := dense_range_polyToPs
  have hgauss_uc : UniformContinuous (polyToGauss (K := K) k) := hgauss_isom.uniformContinuous
  let φ : ↥(PowerSeries.IsRestricted.subring (R := K) 1) →+* GaussCompletion K (k + 1) :=
    IsDenseInducing.extendRingHom hps_ue hps_dr hgauss_uc
  have hφ_poly : ∀ p, φ (polyToPs p) = polyToGauss k p := by
    intro p
    change (hps_ue.isDenseInducing hps_dr).extend (polyToGauss (K := K) k) (polyToPs p) =
      polyToGauss (K := K) k p
    exact (hps_ue.isDenseInducing hps_dr).extend_eq hgauss_uc.continuous p
  have hφ_uc : UniformContinuous φ := by
    change UniformContinuous ((hps_ue.isDenseInducing hps_dr).extend (polyToGauss (K := K) k))
    exact uniformContinuous_uniformly_extend hps_ue hps_dr hgauss_uc
  have hnorm_all : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := K) 1),
      ‖φ f‖ = (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1 := by
    have hcont_norm : Continuous fun f : ↥(PowerSeries.IsRestricted.subring (R := K) 1) => ‖φ f‖ :=
      continuous_norm.comp hφ_uc.continuous
    have hcont_tate : Continuous fun f : ↥(PowerSeries.IsRestricted.subring (R := K) 1) =>
        (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1 := by
      have heq : (fun f : ↥(PowerSeries.IsRestricted.subring (R := K) 1) =>
          (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1) = fun f => ‖f‖ := by
        funext f; exact hps_norm_eq f
      rw [heq]; exact continuous_norm
    have hclosed : IsClosed {f : ↥(PowerSeries.IsRestricted.subring (R := K) 1) |
        ‖φ f‖ = (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1} :=
      isClosed_eq hcont_norm hcont_tate
    have hsubset : Set.range (polyToPs (K := K)) ⊆
        {f : ↥(PowerSeries.IsRestricted.subring (R := K) 1) |
          ‖φ f‖ = (f : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1} := by
      rintro _ ⟨p, rfl⟩
      change ‖φ (polyToPs p)‖ = (polyToPs p : PowerSeries K).gaussNorm (fun x : K => ‖x‖) 1
      rw [hφ_poly p]
      rw [hnorm_gauss p]
      -- RHS: (polyToPs p).gaussNorm = Polynomial.gaussNorm powerNormAbv 1 p
      change Polynomial.gaussNorm (powerNormAbv (K := K)) 1 p =
        PowerSeries.gaussNorm (fun x : K => ‖x‖) 1 (↑p : PowerSeries K)
      rw [← Polynomial.gaussNorm_coe_powerSeries (powerNormAbv (K := K)) p zero_le_one]
      rfl
    intro f
    have hcl := hclosed.closure_subset_iff.mpr hsubset
    rw [hps_dr.closure_range] at hcl
    exact hcl (Set.mem_univ f)
  have hinj : Function.Injective φ := by
    intro f g hfg
    have hsub : φ (f - g) = 0 := (map_sub φ f g).trans (by rw [hfg, sub_self])
    have hnorm0 : ‖φ (f - g)‖ = 0 := by rw [hsub, norm_zero]
    have htate0 : (f - g : ↥(PowerSeries.IsRestricted.subring (R := K) 1)).val.gaussNorm
        (fun x : K => ‖x‖) 1 = 0 := by
      rw [← hnorm_all (f - g)]; exact hnorm0
    have hnorm_fg : ‖f - g‖ = 0 := by
      rw [← hps_norm_eq (f - g)]
      exact htate0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_fg)
  have hCp : ∀ a : K, polyToPs (K := K) (Polynomial.C a) =
      ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ := by
    intro a
    apply Subtype.ext
    simp [polyToPs, TauCeti.PowerSeries.coe_polynomialToRestricted]
  have hmono : polyToPs (K := K) (Polynomial.monomial 1 (1 : K)) =
      ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ := by
    apply Subtype.ext
    simp [polyToPs, TauCeti.PowerSeries.coe_polynomialToRestricted]
  have hCval : ∀ a : K, polyToGauss (K := K) k (Polynomial.C a) = gaussC K (k + 1) a := by
    intro a
    simp [polyToGauss, embPoly, gaussC]
  have hXval : polyToGauss (K := K) k (Polynomial.monomial 1 (1 : K)) =
      gaussVar K (k + 1) 0 := by
    have h1 : embPoly k (Polynomial.monomial 1 (1 : K)) = MvPolynomial.X (0 : Fin (k + 1)) := by
      rw [embPoly_monomial]
      simp [MvPolynomial.X]
    simp [polyToGauss, h1, gaussVar]
  refine ⟨φ, ?_, ?_, hnorm_all, hinj⟩
  · intro a
    rw [← hCp a, hφ_poly, hCval a]
  · rw [← hmono, hφ_poly, hXval]

open scoped NNReal

private lemma finset_sup_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) (B : ℕ) (hB : 0 < B) :
    (s.sup f) ^ B = s.sup (fun i => f i ^ B) := by
  by_cases hs : s.Nonempty
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_mem_eq_sup s hs f
    apply le_antisymm
    · rw [hmax]
      exact Finset.le_sup (f := fun i => f i ^ B) hi0
    · apply Finset.sup_le
      intro i hi
      exact pow_le_pow_left₀ (zero_le : (0 : ℝ≥0) ≤ f i) (Finset.le_sup hi) B
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow hB.ne']

private lemma gaussNormMv_map_iterateFrobenius (p e k : ℕ) [ExpChar K p] [PerfectRing K p]
    (P : MvPolynomial (Fin k) K) :
    gaussNormMv (MvPolynomial.map (iterateFrobenius K p e) P) =
      gaussNormMv P ^ p ^ e := by
  have hF : Function.Injective (iterateFrobenius K p e) :=
    (bijective_iterateFrobenius K p e).1
  have hBpos : 0 < p ^ e := pow_pos (expChar_pos K p) e
  have hsupp : (MvPolynomial.map (iterateFrobenius K p e) P).support = P.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h h0; exact h (by rw [h0, map_zero])
    · intro h h0; exact h (hF (by rw [h0, map_zero]))
  have hnn : ∀ m : Fin k →₀ ℕ,
      ‖(MvPolynomial.map (iterateFrobenius K p e) P).coeff m‖₊ =
        ‖P.coeff m‖₊ ^ (p ^ e) := by
    intro m
    rw [MvPolynomial.coeff_map, iterateFrobenius_def, nnNorm_pow]
  have hsup : ((MvPolynomial.map (iterateFrobenius K p e) P).support.sup
        fun m => ‖(MvPolynomial.map (iterateFrobenius K p e) P).coeff m‖₊) =
      (P.support.sup fun m => ‖P.coeff m‖₊) ^ (p ^ e) := by
    rw [hsupp]
    simp only [hnn]
    exact (finset_sup_pow P.support (fun m => ‖P.coeff m‖₊) (p ^ e) hBpos).symm
  rw [gaussNormMv, gaussNormMv, hsup, NNReal.coe_pow]

private noncomputable def gaussFrobGFrac (p e k : ℕ) [ExpChar K p] [PerfectRing K p] :
    GFrac K k →+* GFrac K k :=
  have hF : Function.Injective (iterateFrobenius K p e) :=
    (bijective_iterateFrobenius K p e).1
  have hg : Function.Injective
      ((algebraMap (MvPolynomial (Fin k) K) (GFrac K k)).comp
        (MvPolynomial.map (iterateFrobenius K p e))) :=
    (IsFractionRing.injective (MvPolynomial (Fin k) K) (GFrac K k)).comp
      (MvPolynomial.map_injective _ hF)
  IsFractionRing.lift hg

private lemma gaussFrobGFrac_algebraMap (p e k : ℕ) [ExpChar K p] [PerfectRing K p]
    (P : MvPolynomial (Fin k) K) :
    gaussFrobGFrac (K := K) p e k
        (algebraMap (MvPolynomial (Fin k) K) (GFrac K k) P) =
      algebraMap (MvPolynomial (Fin k) K) (GFrac K k)
        (MvPolynomial.map (iterateFrobenius K p e) P) := by
  unfold gaussFrobGFrac
  rw [IsFractionRing.lift_algebraMap]
  rfl

private noncomputable def gaussInvGFrac (p e k : ℕ) [ExpChar K p] [PerfectRing K p] :
    GFrac K k →+* GFrac K k :=
  have hInv : Function.Injective (iterateFrobeniusEquiv K p e).symm.toRingHom :=
    (iterateFrobeniusEquiv K p e).symm.injective
  have hg : Function.Injective
      ((algebraMap (MvPolynomial (Fin k) K) (GFrac K k)).comp
        (MvPolynomial.map (iterateFrobeniusEquiv K p e).symm.toRingHom)) :=
    (IsFractionRing.injective (MvPolynomial (Fin k) K) (GFrac K k)).comp
      (MvPolynomial.map_injective _ hInv)
  IsFractionRing.lift hg

private lemma gaussInvGFrac_algebraMap (p e k : ℕ) [ExpChar K p] [PerfectRing K p]
    (P : MvPolynomial (Fin k) K) :
    gaussInvGFrac (K := K) p e k
        (algebraMap (MvPolynomial (Fin k) K) (GFrac K k) P) =
      algebraMap (MvPolynomial (Fin k) K) (GFrac K k)
        (MvPolynomial.map (iterateFrobeniusEquiv K p e).symm.toRingHom P) := by
  unfold gaussInvGFrac
  rw [IsFractionRing.lift_algebraMap]
  rfl

private lemma gaussInvGFrac_comp_gaussFrobGFrac (p e k : ℕ) [ExpChar K p] [PerfectRing K p] :
    (gaussInvGFrac (K := K) p e k).comp (gaussFrobGFrac (K := K) p e k) = RingHom.id _ := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin k) K)
  intro P
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [gaussFrobGFrac_algebraMap, gaussInvGFrac_algebraMap]
  have hmap : MvPolynomial.map (iterateFrobeniusEquiv K p e).symm.toRingHom
      (MvPolynomial.map (iterateFrobenius K p e) P) = P := by
    rw [MvPolynomial.map_map]
    have hcomp : ((iterateFrobeniusEquiv K p e).symm.toRingHom).comp
        (iterateFrobenius K p e) = RingHom.id K := by
      ext x
      exact (iterateFrobeniusEquiv K p e).symm_apply_apply x
    rw [hcomp, MvPolynomial.map_id]
  rw [hmap]

private lemma gaussFrobGFrac_comp_gaussInvGFrac (p e k : ℕ) [ExpChar K p] [PerfectRing K p] :
    (gaussFrobGFrac (K := K) p e k).comp (gaussInvGFrac (K := K) p e k) = RingHom.id _ := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin k) K)
  intro P
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [gaussInvGFrac_algebraMap, gaussFrobGFrac_algebraMap]
  have hmap : MvPolynomial.map (iterateFrobenius K p e)
      (MvPolynomial.map (iterateFrobeniusEquiv K p e).symm.toRingHom P) = P := by
    rw [MvPolynomial.map_map]
    have hcomp : (iterateFrobenius K p e).comp
        (iterateFrobeniusEquiv K p e).symm.toRingHom = RingHom.id K := by
      ext x
      exact (iterateFrobeniusEquiv K p e).apply_symm_apply x
    rw [hcomp, MvPolynomial.map_id]
  rw [hmap]

private lemma gaussAbsFun_gaussFrobGFrac (p e k : ℕ) [ExpChar K p] [PerfectRing K p]
    (x : GFrac K k) :
    gaussAbsFun K k (gaussFrobGFrac (K := K) p e k x) =
      gaussAbsFun K k x ^ p ^ e := by
  classical
  obtain ⟨P, S, hx⟩ := IsLocalization.exists_mk'_eq
    (nonZeroDivisors (MvPolynomial (Fin k) K)) x
  have hF : Function.Injective (iterateFrobenius K p e) :=
    (bijective_iterateFrobenius K p e).1
  have hS_mem : MvPolynomial.map (iterateFrobenius K p e) (S : MvPolynomial (Fin k) K) ∈
      nonZeroDivisors (MvPolynomial (Fin k) K) := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hzero
    have hSne : (S : MvPolynomial (Fin k) K) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp S.2
    exact hSne (MvPolynomial.map_injective _ hF (by simpa using hzero))
  have hmk : gaussFrobGFrac (K := K) p e k (IsLocalization.mk' (GFrac K k) P S) =
      IsLocalization.mk' (GFrac K k)
        (MvPolynomial.map (iterateFrobenius K p e) P)
        ⟨MvPolynomial.map (iterateFrobenius K p e) (S : MvPolynomial (Fin k) K), hS_mem⟩ := by
    rw [IsFractionRing.mk'_eq_div, map_div₀, gaussFrobGFrac_algebraMap,
      gaussFrobGFrac_algebraMap, IsFractionRing.mk'_eq_div]
  rw [← hx, hmk, gaussAbsFun_mk', gaussAbsFun_mk',
    gaussNormMv_map_iterateFrobenius, gaussNormMv_map_iterateFrobenius, div_pow]

private lemma gaussAbsFun_gaussInv_pow (p e k : ℕ) [ExpChar K p] [PerfectRing K p]
    (x : GFrac K k) :
    gaussAbsFun K k (gaussInvGFrac (K := K) p e k x) ^ p ^ e = gaussAbsFun K k x := by
  have h := gaussAbsFun_gaussFrobGFrac (K := K) p e k
    (gaussInvGFrac (K := K) p e k x)
  have hcomp : gaussFrobGFrac (K := K) p e k (gaussInvGFrac (K := K) p e k x) = x := by
    have := RingHom.congr_fun (gaussFrobGFrac_comp_gaussInvGFrac (K := K) p e k) x
    simpa using this
  rw [hcomp] at h
  exact h.symm

private lemma continuous_of_norm_pow_map {X : Type*} [NormedField X] (f : X →+* X) (B : ℕ)
    (hB : 1 ≤ B) (hf : ∀ x, ‖f x‖ = ‖x‖ ^ B) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun y hy => ?_⟩
  have hd : ‖y - x‖ < min 1 ε := by
    have h := hy
    rwa [dist_eq_norm] at h
  rw [dist_eq_norm, ← map_sub, hf]
  have hpowle : ‖y - x‖ ^ B ≤ ‖y - x‖ := by
    have hle1 : ‖y - x‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hd (min_le_left _ _))
    exact pow_le_of_le_one (norm_nonneg _) hle1 (by omega)
  exact lt_of_le_of_lt hpowle (lt_of_lt_of_le hd (min_le_right _ _))

private lemma continuous_of_norm_pow_inv {X : Type*} [NormedField X] (f : X →+* X) (B : ℕ)
    (hf : ∀ x, ‖f x‖ ^ B = ‖x‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε ^ B, pow_pos hε B, fun y hy => ?_⟩
  have hd : ‖y - x‖ < ε ^ B := by
    have h := hy
    rwa [dist_eq_norm] at h
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_pow_lt_pow_left₀ B hε.le (by rw [hf]; exact hd)

/-- F4c-5. Coefficient Frobenius on the Gauss completion of a perfect `K`: a bijective ring
endomorphism extending `x ↦ x^{p^n}` on coefficients, fixing the variables, with
`‖σ x‖ = ‖x‖^{p^n}`. -/
theorem exists_gaussFrob (p : ℕ) [ExpChar K p] [PerfectRing K p] (k n : ℕ) :
    ∃ σ : GaussCompletion K k →+* GaussCompletion K k,
      (∀ P, σ (gaussPoly K k P) = gaussPoly K k (MvPolynomial.map (iterateFrobenius K p n) P)) ∧
      (∀ x, ‖σ x‖ = ‖x‖ ^ p ^ n) ∧ Function.Bijective σ := by
  classical
  have hB : 1 ≤ p ^ n := by
    have := pow_pos (expChar_pos K p) n
    omega
  let v := gaussAbs K k
  let fracFrob := gaussFrobGFrac (K := K) p n k
  let fracInv := gaussInvGFrac (K := K) p n k
  let wFrob : WithAbs v →+* WithAbs v :=
    ((WithAbs.equiv v).symm.toRingHom).comp (fracFrob.comp (WithAbs.equiv v).toRingHom)
  let wInv : WithAbs v →+* WithAbs v :=
    ((WithAbs.equiv v).symm.toRingHom).comp (fracInv.comp (WithAbs.equiv v).toRingHom)
  have hwF_norm : ∀ a : WithAbs v, ‖wFrob a‖ = ‖a‖ ^ p ^ n := by
    intro a
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    change gaussAbsFun K k (fracFrob (WithAbs.ofAbs a)) =
      gaussAbsFun K k (WithAbs.ofAbs a) ^ p ^ n
    exact gaussAbsFun_gaussFrobGFrac (K := K) p n k (WithAbs.ofAbs a)
  have hwInv_norm_pow : ∀ a : WithAbs v, ‖wInv a‖ ^ p ^ n = ‖a‖ := by
    intro a
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    change gaussAbsFun K k (fracInv (WithAbs.ofAbs a)) ^ p ^ n =
      gaussAbsFun K k (WithAbs.ofAbs a)
    exact gaussAbsFun_gaussInv_pow (K := K) p n k (WithAbs.ofAbs a)
  have hwInv_wFrob : ∀ a : WithAbs v, wInv (wFrob a) = a := by
    intro a
    apply WithAbs.ofAbs_injective (v := v)
    change fracInv (fracFrob (WithAbs.ofAbs a)) = WithAbs.ofAbs a
    exact RingHom.congr_fun (gaussInvGFrac_comp_gaussFrobGFrac (K := K) p n k)
      (WithAbs.ofAbs a)
  have hwFrob_wInv : ∀ a : WithAbs v, wFrob (wInv a) = a := by
    intro a
    apply WithAbs.ofAbs_injective (v := v)
    change fracFrob (fracInv (WithAbs.ofAbs a)) = WithAbs.ofAbs a
    exact RingHom.congr_fun (gaussFrobGFrac_comp_gaussInvGFrac (K := K) p n k)
      (WithAbs.ofAbs a)
  have hcontF : Continuous wFrob := continuous_of_norm_pow_map wFrob (p ^ n) hB hwF_norm
  have hcontInv : Continuous wInv :=
    continuous_of_norm_pow_inv wInv (p ^ n) hwInv_norm_pow
  let fF : WithAbs v →+* GaussCompletion K k :=
    (UniformSpace.Completion.coeRingHom (α := WithAbs v)).comp wFrob
  let fI : WithAbs v →+* GaussCompletion K k :=
    (UniformSpace.Completion.coeRingHom (α := WithAbs v)).comp wInv
  have hfFcont : Continuous fF :=
    (UniformSpace.Completion.continuous_coeRingHom (α := WithAbs v)).comp hcontF
  have hfIcont : Continuous fI :=
    (UniformSpace.Completion.continuous_coeRingHom (α := WithAbs v)).comp hcontInv
  let σ : GaussCompletion K k →+* GaussCompletion K k :=
    UniformSpace.Completion.extensionHom fF hfFcont
  let τ : GaussCompletion K k →+* GaussCompletion K k :=
    UniformSpace.Completion.extensionHom fI hfIcont
  have hσ_coe : ∀ a : WithAbs v,
      σ (a : GaussCompletion K k) = (wFrob a : GaussCompletion K k) := by
    intro a
    change UniformSpace.Completion.extensionHom fF hfFcont
      (UniformSpace.Completion.coe' a) = _
    rw [UniformSpace.Completion.extensionHom_coe]
    rfl
  have hτ_coe : ∀ a : WithAbs v,
      τ (a : GaussCompletion K k) = (wInv a : GaussCompletion K k) := by
    intro a
    change UniformSpace.Completion.extensionHom fI hfIcont
      (UniformSpace.Completion.coe' a) = _
    rw [UniformSpace.Completion.extensionHom_coe]
    rfl
  have hσcont : Continuous σ := by
    change Continuous (UniformSpace.Completion.extension
      (fF : WithAbs v → GaussCompletion K k))
    exact UniformSpace.Completion.continuous_extension
  have hτcont : Continuous τ := by
    change Continuous (UniformSpace.Completion.extension
      (fI : WithAbs v → GaussCompletion K k))
    exact UniformSpace.Completion.continuous_extension
  have hpoly : ∀ P : MvPolynomial (Fin k) K,
      gaussPoly K k P =
        ((WithAbs.toAbs v (algebraMap (MvPolynomial (Fin k) K) (GFrac K k) P)) :
          GaussCompletion K k) := by
    intro P
    rfl
  have hσ_poly : ∀ P : MvPolynomial (Fin k) K,
      σ (gaussPoly K k P) =
        gaussPoly K k (MvPolynomial.map (iterateFrobenius K p n) P) := by
    intro P
    rw [hpoly P, hσ_coe]
    have hw : wFrob (WithAbs.toAbs v (algebraMap (MvPolynomial (Fin k) K) (GFrac K k) P)) =
        WithAbs.toAbs v (algebraMap (MvPolynomial (Fin k) K) (GFrac K k)
          (MvPolynomial.map (iterateFrobenius K p n) P)) := by
      apply WithAbs.ofAbs_injective (v := v)
      rw [WithAbs.ofAbs_toAbs]
      change fracFrob (algebraMap (MvPolynomial (Fin k) K) (GFrac K k) P) =
        algebraMap (MvPolynomial (Fin k) K) (GFrac K k)
          (MvPolynomial.map (iterateFrobenius K p n) P)
      exact gaussFrobGFrac_algebraMap p n k P
    rw [hw]
    exact (hpoly (MvPolynomial.map (iterateFrobenius K p n) P)).symm
  have hσ_norm : ∀ x : GaussCompletion K k, ‖σ x‖ = ‖x‖ ^ p ^ n := by
    intro x
    refine UniformSpace.Completion.induction_on
      (p := fun y : GaussCompletion K k => ‖σ y‖ = ‖y‖ ^ p ^ n) x ?_ ?_
    · exact isClosed_eq (continuous_norm.comp hσcont)
        ((continuous_norm (E := GaussCompletion K k)).pow (p ^ n))
    · intro a
      change ‖σ (a : GaussCompletion K k)‖ = ‖(a : GaussCompletion K k)‖ ^ p ^ n
      rw [hσ_coe a, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        hwF_norm]
  have hτσ : ∀ x : GaussCompletion K k, τ (σ x) = x := by
    intro x
    refine UniformSpace.Completion.induction_on
      (p := fun y : GaussCompletion K k => τ (σ y) = y) x ?_ ?_
    · exact isClosed_eq (hτcont.comp hσcont) continuous_id
    · intro a
      change τ (σ (a : GaussCompletion K k)) = (a : GaussCompletion K k)
      rw [hσ_coe a, hτ_coe (wFrob a), hwInv_wFrob a]
  have hστ : ∀ x : GaussCompletion K k, σ (τ x) = x := by
    intro x
    refine UniformSpace.Completion.induction_on
      (p := fun y : GaussCompletion K k => σ (τ y) = y) x ?_ ?_
    · exact isClosed_eq (hσcont.comp hτcont) continuous_id
    · intro a
      change σ (τ (a : GaussCompletion K k)) = (a : GaussCompletion K k)
      rw [hτ_coe a, hσ_coe (wInv a), hwFrob_wInv a]
  refine ⟨σ, hσ_poly, hσ_norm, ?_⟩
  refine ⟨fun x y hxy => ?_, fun y => ⟨τ y, hστ y⟩⟩
  have := congrArg τ hxy
  simp only [hτσ] at this
  exact this

end Tate

end DenisAxSchanuel
