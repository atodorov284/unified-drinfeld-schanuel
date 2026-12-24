/-
Vendored from Tau Ceti (https://github.com/TauCetiProject/TauCeti), commit aa3cfad.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of that repository
(https://www.apache.org/licenses/LICENSE-2.0).

Original sources:
* `TauCeti/NumberTheory/NewtonPolygon/Slopes.lean` (`PowerSeries.finite_finiteEdges_newtonPolygon_iff`)
* `TauCeti/NumberTheory/NewtonPolygon/Entire.lean`
  (`PowerSeries.IsEntire.finite_finiteEdges_newtonPolygon_iff`,
  `PowerSeries.IsEntire.exists_polynomial_or_tendsto_unitSlope_newtonPolygon`)

These lemmas were added to Tau Ceti after the tag `v4.36.0` (commit d91980b) that this library
pins. They are copied unchanged apart from the namespace `DenisAxSchanuel.Vendor` (and one
resulting name qualification).
-/

module

public import TauCeti.NumberTheory.NewtonPolygon.Entire
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.RingTheory.PowerSeries.Trunc
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Order.WithTop.Untop0
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Convex.Sequence.Basic
public import TauCeti.Analysis.Convex.Sequence.Envelope
public import TauCeti.Analysis.Convex.Sequence.Face
public import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset
public import TauCeti.Analysis.Convex.Sequence.Minkowski.Basic
public import TauCeti.Analysis.Convex.Sequence.Minkowski.Face
public import TauCeti.Analysis.Convex.Sequence.Minkowski.SlopeData
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic
public import TauCeti.Analysis.Convex.Sequence.Supporting
public import TauCeti.Analysis.Convex.Sequence.Vertex
public import TauCeti.Data.EReal.Operations
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Rat.NumDenDvd
public import TauCeti.NumberTheory.NewtonPolygon.Basic
public import TauCeti.NumberTheory.NewtonPolygon.GaussNorm
public import TauCeti.NumberTheory.NewtonPolygon.Mul
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.PowerSeries.Entire.Basic
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.GaussNorm
public import TauCeti.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.Valuation.AddValuation
public import TauCeti.Topology.Order.OrderClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

open Filter TauCeti PowerSeries

namespace DenisAxSchanuel.Vendor

section Slopes

variable {R : Type*} [Ring R] {v : AddValuation R (WithTop ℝ)}

/-- For a power series with admissible coefficient heights under an additive valuation that takes
`⊤` only at `0`, the Newton polygon has only finitely many finite unit edges if and only if the
series is a polynomial. -/
theorem finite_finiteEdges_newtonPolygon_iff (hv0 : ∀ x, v x = ⊤ → x = 0) {f : R⟦X⟧}
    (ha : IsAdmissible fun n => v (f.coeff n)) :
    (finiteEdges (f.newtonPolygon v)).Finite ↔ ∃ P : Polynomial R, (P : R⟦X⟧) = f := by
  refine ⟨fun hfin => ?_, ?_⟩
  · rcases Set.finite_or_infinite {n : ℕ | f.coeff n ≠ 0} with hS | hS
    · obtain ⟨B, hB⟩ := hS.bddAbove
      refine ⟨trunc (B + 1) f, coe_trunc_eq_self_of_coeff_eq_zero fun n hn => ?_⟩
      by_contra hne
      exact absurd (hB hne) (by omega)
    · obtain ⟨i₀, hi₀⟩ := hS.nonempty
      have hsub : Set.Ici i₀ ⊆ finiteEdges (f.newtonPolygon v) := fun n hn => by
        rw [Set.mem_Ici] at hn
        obtain ⟨k, hk, hnk⟩ := hS.exists_gt (n + 1)
        have hi₀' : v (f.coeff i₀) ≠ ⊤ := fun h => hi₀ (hv0 _ h)
        have hk' : v (f.coeff k) ≠ ⊤ := fun h => hk (hv0 _ h)
        rw [mem_finiteEdges, PowerSeries.newtonPolygon_def]
        exact ⟨(lowerConvexEnvelope_ne_top_iff ha).mpr ⟨i₀, hn, k, by omega, hi₀', hk'⟩,
          (lowerConvexEnvelope_ne_top_iff ha).mpr ⟨i₀, by omega, k, hnk.le, hi₀', hk'⟩⟩
      exact ((Set.Ici_infinite i₀) (hfin.subset hsub)).elim
  · rintro ⟨P, rfl⟩
    simpa only [Polynomial.newtonPolygon_coe] using P.finite_finiteEdges_newtonPolygon v

end Slopes

section Entire

variable {K : Type*} [NormedDivisionRing K] (v : AddValuation K (WithTop ℝ)) {b : ℝ}
  (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K⟦X⟧}

include hb hv

/-- The Newton polygon of an entire series has finitely many finite unit edges if and only if the
series is a polynomial. -/
theorem IsEntire.finite_finiteEdges_newtonPolygon_iff (hf : f.IsEntire) :
    (finiteEdges (f.newtonPolygon v)).Finite ↔ ∃ P : Polynomial K, (P : K⟦X⟧) = f :=
  Vendor.finite_finiteEdges_newtonPolygon_iff (fun _ => v.top_iff.mp)
    ((isAdmissible_addValuation_coeff_iff_exists_isRestricted f v hb hv).mpr
      ⟨1, zero_lt_one, hf.isRestricted 1⟩)

/-- **Slope dichotomy for entire series.** An entire power series is either a polynomial or has
infinitely many finite unit edges whose slopes tend to infinity. -/
theorem IsEntire.exists_polynomial_or_tendsto_unitSlope_newtonPolygon (hf : f.IsEntire) :
    (∃ P : Polynomial K, (P : K⟦X⟧) = f) ∨
      (finiteEdges (f.newtonPolygon v)).Infinite ∧
        Tendsto (unitSlope (f.newtonPolygon v)) atTop atTop := by
  rcases Set.finite_or_infinite (finiteEdges (f.newtonPolygon v)) with hfin | hinf
  · exact Or.inl ((IsEntire.finite_finiteEdges_newtonPolygon_iff v hb hv hf).mp hfin)
  · exact Or.inr ⟨hinf, hf.tendsto_unitSlope_newtonPolygon v hb hv hinf⟩

end Entire

end DenisAxSchanuel.Vendor
