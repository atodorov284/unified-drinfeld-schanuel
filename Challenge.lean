module

public import Mathlib

@[expose] public section

/-!
# Challenge: Denis's conjecture with derivatives

This file is the statement a reader should audit. It imports only Mathlib, restates verbatim
every definition that the main theorems mention, and states them with `sorry`. `Solution.lean`
imports the full development. Comparator checks that the development defines these objects
identically and proves exactly these statements, using only the standard axioms.

For a finite field `Fq` with `q` elements and `k = RatFunc Fq`:
* `Drank 1 a`: the Carlitz factorials `D_0 = 1`, `D_{a+1} = (θ^{q^{a+1}} − θ) D_a^q`;
* `hasseDerivRat j c`: the `j`-th hyperderivative of `c ∈ k` with respect to `θ`, the
  coefficient of `Z^j` in `c(θ + Z)`;
* `expRankCoeff 1 a m`: the coefficient `∂^{[a]}(D_h⁻¹)` of `X^m` in `e_C^{[a]}` when
  `m = q^h`, and zero otherwise;
* `CinfField Fq K`: `K` is complete, algebraically closed and ultrametric over `k`, with
  `‖θ‖ = q` and `‖c‖ = 1` for nonzero constants `c ∈ Fq`, such as `C_∞`;
* `carlitzHyperExp a u = ∑_m expRankCoeff 1 a m · u^m = e_C^{[a]}(u)`.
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

/-- **Denis's conjecture with derivatives** (Corollary 2 of the preprint; Pellarin,
Conjectures 2.1 (`l_i = 1`) and 2.2 (`l_i = p`), and the strengthening for every `N` with
`l_i = N + 1`). If `u_1,…,u_n ∈ K` are linearly independent over `k` and `l_i ≥ 1`, then among
the `u_i` and `e_C^{[a]}(u_i)` (`0 ≤ a < l_i`) there are `l_1 + ⋯ + l_n` elements algebraically
independent over `k`. -/
theorem denis_schanuel {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) (l : Fin n → ℕ) :
    ∃ s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))), s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => u i
        | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)) := by
  sorry

/-- **Denis's analogue of Schanuel's conjecture** (Pellarin, Conjecture 2.1). If
`u_1,…,u_n ∈ K` are linearly independent over `k`, then
`trdeg_k k(u_1,…,u_n, e_C(u_1),…,e_C(u_n)) ≥ n`, where `e_C = carlitzHyperExp 0` is the
Carlitz exponential. -/
theorem denis_schanuel_conjecture {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    (n : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ Set.range (fun i => carlitzHyperExp (Fq := Fq) 0 (u i)))) := by
  sorry

/-- **Denis's conjecture with derivatives** (Pellarin, Conjecture 2.2). If `u_1,…,u_n ∈ K` are
linearly independent over `k` and `p` is the characteristic of `Fq`, then the `u_i` and the
hyperderivatives `e_C^{[a]}(u_i)` with `0 ≤ a < p` generate a field of transcendence degree at
least `p n` over `k`. For `a < p` the hyperderivative `e_C^{[a]}` is `1/a!` times the `a`-th
derivative of `e_C` with respect to `θ`, so this field is the one in Pellarin's statement. -/
theorem denis_schanuel_derivatives {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    ((ringChar Fq * n : ℕ) : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ {x | ∃ i, ∃ a < ringChar Fq, x = carlitzHyperExp (Fq := Fq) a (u i)})) := by
  sorry

/-- **Fields of type `C_∞` exist.** For every finite field `Fq` there is a complete, algebraically
closed, ultrametric field over `k = Fq(θ)` with `‖θ‖ = q` and nonzero constants of norm one, so
the hypotheses of the theorems above can be satisfied. -/
theorem exists_cinfField (Fq : Type) [Field Fq] [Fintype Fq] :
    ∃ (K : Type) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K := by
  sorry

/-- **The series `e_C^{[a]}(u)` converges.** In every `C_∞`-like field, the series
`∑_m expRankCoeff 1 a m · u^m` whose sum is `carlitzHyperExp a u` is summable, for every `a`
and `u`. -/
theorem carlitzHyperExp_summable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (a : ℕ) (u : K) :
    Summable (fun m => algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m) := by
  sorry

end UnifiedDrinfeldSchanuel
