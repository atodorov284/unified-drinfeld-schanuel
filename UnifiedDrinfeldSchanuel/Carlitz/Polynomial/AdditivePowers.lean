module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Exponents of a formally additive polynomial

In the iterated polynomial ring, take the inner variable to be `Y`
and the outer variable to be `Z`. The additivity identity forces
every positive-order Hasse derivative to be constant. Consequently,
for a nonzero coefficient at `n`, every intermediate binomial
coefficient of `n` vanishes in the coefficient ring.
-/

namespace Carlitz

open Polynomial

variable {R : Type*} [CommRing R]

/-- The formal identity `f(Y + Z) = f(Y) + f(Z)` in two independent
indeterminates, represented by an iterated polynomial ring. -/
def IsAdditivePolynomial (f : R[X]) : Prop :=
  taylor (X : R[X]) (f.map C) = f.map C + C f

theorem IsAdditivePolynomial.coeff_zero {f : R[X]} (hf : IsAdditivePolynomial f) :
    f.coeff 0 = 0 := by
  have he : f = C (f.coeff 0) + f := by
    simpa only [taylor_coeff_zero, eval_map, eval₂_C_X, coeff_add, coeff_map, coeff_C_zero]
      using congrArg (fun g : R[X][X] => g.coeff 0) hf
  have hC : C (f.coeff 0) = (0 : R[X]) :=
    add_right_cancel (he.symm.trans (zero_add f).symm)
  exact C_injective (hC.trans C_0.symm)

private theorem additive_hasseDeriv_const {f : R[X]} (hf : IsAdditivePolynomial f)
    {j : ℕ} (hj : 0 < j) : hasseDeriv j f = C (f.coeff j) := by
  simpa only [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X, coeff_add, coeff_map,
    coeff_C, ite_eq_right hj.ne', add_zero] using congrArg (fun g : R[X][X] => g.coeff j) hf

/-- In prime characteristic, the support of a formally additive polynomial
consists of powers of the characteristic. The statement applies over finite
fields because the hypothesis is an identity of polynomials. -/
theorem IsAdditivePolynomial.support_powers [IsDomain R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial f) {n : ℕ} (hn : n ∈ f.support) :
    ∃ r : ℕ, n = p ^ r := by
  have hcoeff := mem_support_iff.mp hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => hcoeff (h ▸ hf.coeff_zero))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hnpos ?_⟩
  intro j hj
  obtain ⟨hjpos, hjle⟩ := Finset.mem_Icc.mp hj
  have hjlt : j < n := by omega
  have hd := congrArg (fun g : R[X] => g.coeff (n - j))
    (additive_hasseDeriv_const hf hjpos)
  change (hasseDeriv j f).coeff (n - j) = (C (f.coeff j)).coeff (n - j) at hd
  rw [hasseDeriv_coeff, Nat.sub_add_cancel hjlt.le, coeff_C,
    ite_eq_right (Nat.sub_ne_zero_of_lt hjlt)] at hd
  have hcast : (n.choose j : R) = 0 := (mul_eq_zero.mp hd).resolve_right hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp hcast)

end Carlitz
