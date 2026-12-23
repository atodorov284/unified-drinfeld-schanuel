module

public import Mathlib

@[expose] public section

/-!
# Definitions

The objects in the main statement: the Carlitz factorials, the coefficient hyperderivatives of
the Carlitz exponentials and the fields `CinfField`. `Challenge.lean` restates this file
verbatim and in the same order, because Comparator compares the elaborated definitions,
including the names of their auxiliary proofs.

* `theta Fq C`: the element `θ` of a `k`-algebra `C`, where `k = RatFunc Fq`;
* `qRank r = q^r`;
* `Drank r a`: the Carlitz factorial `D_{r,a}` for `q_r = q^r`, as a polynomial over `Fq`;
* `hasseDerivRat j c`: the `j`-th hyperderivative of `c ∈ k` with respect to `θ`, the
  coefficient of `Z^j` in `c(θ + Z)`;
* `expRankCoeff r j m`: the coefficient of `X^m` in `∑_a ∂^{[j]}(D_{r,a}⁻¹) X^{q_r^a}`;
* `CinfField Fq K`: complete, algebraically closed, ultrametric fields over `k` with `‖θ‖ = q`,
  such as `C_∞`;
* `carlitzHyperExp a u = e_C^{[a]}(u)`, the coefficient hyperderivative of order `a` of the
  Carlitz exponential at `u`.
-/

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- `θ` inside a `k`-algebra `C`. -/
noncomputable def theta (C : Type*) [Field C] [Algebra (RatFunc Fq) C] : C :=
  algebraMap (RatFunc Fq) C RatFunc.X

/-- `q_r = q^r`, where `q = |Fq|`. -/
def qRank (r : ℕ) : ℕ := Fintype.card Fq ^ r

/-- `D_{r,a} = ∏_{i<a} (θ^{q_r^a} - θ^{q_r^i})`, the Carlitz factorial for `q_r = q^r`,
as a polynomial over `Fq` (its coefficients lie in the prime field). -/
noncomputable def Drank : ℕ → ℕ → Polynomial Fq
  | _, 0 => 1
  | r, a + 1 => (X ^ (qRank (Fq := Fq) r ^ (a + 1)) - X) * (Drank r a) ^ qRank (Fq := Fq) r

/-- `D_{r,a}` as a rational function over `Fq(θ)`. -/
noncomputable def DrankRat (r a : ℕ) : RatFunc Fq :=
  algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a)

/-- The Taylor substitution `θ ↦ θ + Z` on polynomials, as a ring map into `RatFunc Fq⟦Z⟧`. -/
noncomputable def taylorPoly : Polynomial Fq →+* PowerSeries (RatFunc Fq) :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
    (PowerSeries.C (RatFunc.X) + PowerSeries.X)

omit [Fintype Fq] in
@[simp] theorem taylorPoly_apply (P : Polynomial Fq) :
    taylorPoly (Fq := Fq) P =
      Polynomial.eval₂ (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
        (PowerSeries.C (RatFunc.X) + PowerSeries.X) P := rfl

omit [Fintype Fq] in
/-- Every nonzero polynomial maps to a unit of `RatFunc Fq⟦Z⟧` under `taylorPoly`
(its constant term is the nonzero rational function `P(θ)`). -/
theorem taylorPoly_isUnit {P : Polynomial Fq} (hP : P ≠ 0) : IsUnit (taylorPoly (Fq := Fq) P) := by
  classical
  have h2 : ∀ Q : Polynomial Fq,
      Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X Q =
        algebraMap (Polynomial Fq) (RatFunc Fq) Q := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
    | monomial n a => simp
  have h1 : ∀ Q : Polynomial Fq,
      PowerSeries.constantCoeff (taylorPoly (Fq := Fq) Q) =
        Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X Q := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a => simp [taylorPoly]
    | add p q hp hq =>
        calc PowerSeries.constantCoeff (taylorPoly (Fq := Fq) (p + q))
            = PowerSeries.constantCoeff (taylorPoly (Fq := Fq) p) +
                PowerSeries.constantCoeff (taylorPoly (Fq := Fq) q) := by
                rw [map_add, map_add]
          _ = Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X p +
                Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X q := by rw [hp, hq]
          _ = Polynomial.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X (p + q) := by
                rw [Polynomial.eval₂_add]
    | monomial n a => simp [taylorPoly]
  rw [PowerSeries.isUnit_iff_constantCoeff, h1 P, h2 P]
  exact isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hP)

/-- The Taylor substitution `θ ↦ θ + Z` on rational functions. -/
noncomputable def taylorHom : RatFunc Fq →+* PowerSeries (RatFunc Fq) := by
  classical
  letI : Algebra (Polynomial Fq) (PowerSeries (RatFunc Fq)) :=
    (taylorPoly (Fq := Fq)).toAlgebra
  exact IsLocalization.lift (M := nonZeroDivisors (Polynomial Fq))
    (S := RatFunc Fq) (g := taylorPoly (Fq := Fq))
    (fun y => taylorPoly_isUnit (nonZeroDivisors.ne_zero y.2))

/-- The `j`-th coefficient hyperderivative `∂^{[j]} c`: the coefficient of `Z^j` in
`c(θ + Z)`. -/
noncomputable def hasseDerivRat (j : ℕ) (c : RatFunc Fq) : RatFunc Fq :=
  (taylorHom (Fq := Fq) c).coeff j

/-- The coefficient of `X^m` in `E_{r,j}(X) = ∑_{a≥0} (∂^{[j]} D_{r,a}^{-1}) X^{q_r^a}`. -/
noncomputable def expRankCoeff (r j m : ℕ) : RatFunc Fq := by
  classical
  exact if h : ∃ a : ℕ, m = qRank (Fq := Fq) r ^ a then
    hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (Nat.find h))⁻¹
  else 0

/-- `C_∞`-like fields: complete, algebraically closed, ultrametric, with a `k`-algebra
structure such that `‖θ‖ = q` and nonzero constants have norm one. The statements quantify
over all such fields, among them `C_∞`. -/
class CinfField (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : Prop where
  ultrametric : IsUltrametricDist K
  complete : CompleteSpace K
  algClosed : IsAlgClosed K
  norm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ)
  norm_const : ∀ c : Fq, c ≠ 0 → ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)‖ = 1

/-- The Carlitz hyperderivative exponential `e_C^{[a]}(u) = ∑_m (∂^{[a]} D_m^{-1}) u^{q^m}`
at a point `u` of a `C_∞`-like field (coefficients `expRankCoeff 1 a`). -/
noncomputable def carlitzHyperExp {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (a : ℕ) (u : K) : K :=
  ∑' m, algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m

end UnifiedDrinfeldSchanuel
