module

public import Mathlib

@[expose] public section

/-!
# Definitions

All objects in the statements, in four parts: the Carlitz exponentials and the fields
`CinfField` (Corollary 2), families of Drinfeld modules (Theorem 8, Theorem 1(b)), the count of
Theorem 1(a) with its hypotheses and the objects of Corollaries 5 and 7, and the objects of
Corollaries 4 and 9. `Challenge.lean` restates this file verbatim and in the same order up to the
definitions its statements use, because Comparator compares the elaborated definitions,
including the names of their auxiliary proofs.

The first part:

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

set_option autoImplicit false

/-!
## Families of Drinfeld modules (Theorem 8, Theorem 1(b), Corollary 3)

* `DrinfeldData Fq C`: `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with
  `κ_j` algebraic over `k` and `κ_r ≠ 0`;
* `expCoeff`: the coefficients `c_n` of `e_φ(Z) = ∑ c_n Z^{Q₀^n}` (recursion `crec`);
* `inputCoeff`, `colCoeff`, `funCoeff`: the additive series of `Z`, of the entries
  `γ_{φ,j,a}` (`eq:gamma`) and of `u ↦ e_φ(u/θ^{b+1})`;
* an additive series `a : ℕ → C` stands for `∑_m a_m Z^{Q^m}`. At an input `ξ_i = c_i + x_i` of
  `S = C⟦X_1,…,X_n⟧/𝔭` its value is the constant part `ev Q a i` plus the formal series
  `addX Q a i` in `x_i = X_i mod 𝔭`. In setting (N) the constant part is `arithEv c`
  (`∑' m, a_m c_i^{Q^m}`), in setting (F) it is `relEv = 0`;
* `Family Fq C`: the inputs, modules and lengths `l_i`; `Family.obs` are the observations
  `𝒴_{φ_i,l_i}(ξ_i)` and `Family.funCol` the functional columns `𝒢_{φ_i,l_i}(ξ_i)`;
* the second assertion of `thm:transfer`: `algEmb`, `mapAlgSeries`, `evalEntire`, `AlgEntire`,
  `FiniteCoeffs`, `shiftSeries`, `Family.numCol`, `Family.NumColHyp`;
* `thm:main`(b) and `cor:carlitz`: `carlitzRankData r` (the module `C^{(r)}`), `carlitzKr`
  (`k_r = 𝔽_{q^r}(θ)`), `carlitzDelta` (`Δ`) and `Family.hyperObs` (`e_{r_i}^{[a]}(ξ_i)`).
-/

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- A Drinfeld module `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with
`κ_j ∈ C` algebraic over `k`, `κ_r ≠ 0` and `κ_j = 0` for `j ∉ [1, r]`. -/
structure DrinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  s : ℕ
  s_pos : 0 < s
  r : ℕ
  r_pos : 0 < r
  κ : ℕ → C
  κ_alg : ∀ j, IsAlgebraic (RatFunc Fq) (κ j)
  κ_top : κ r ≠ 0
  κ_supp : ∀ j, (j = 0 ∨ r < j) → κ j = 0

namespace DrinfeldData

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `Q₀ = q^s`. -/
def Q0 (φ : DrinfeldData Fq C) : ℕ := Fintype.card Fq ^ φ.s

/-- The coefficients of `e_φ(Z) = ∑ c_n Z^{Q₀^n}`: `c_0 = 1` and
`(θ^{Q₀^n} - θ) c_n = ∑_{j=1}^{min(n,r)} κ_j c_{n-j}^{Q₀^j}` (`crec`). -/
noncomputable def expCoeff (φ : DrinfeldData Fq C) : ℕ → C
  | 0 => 1
  | n + 1 => (theta Fq C ^ (φ.Q0 ^ (n + 1)) - theta Fq C)⁻¹ *
      ∑ j ∈ Finset.range (min (n + 1) φ.r),
        φ.κ (j + 1) * expCoeff φ (n - j) ^ (φ.Q0 ^ (j + 1))
  decreasing_by omega

/-- The additive series of the input itself, `Z = Z^{Q^0}`. -/
def inputCoeff : ℕ → C := fun m => if m = 0 then 1 else 0

/-- The additive series of `γ_{φ,j+1,a}` (`eq:gamma`, `0 ≤ j < r`):
`∑_n c_n^{Q₀^{j+1}} Z^{Q₀^{n+j+1}} / (θ^{Q₀^{n+j+1}} - θ)^{a+1}`, indexed by `m = n + j + 1`. -/
noncomputable def colCoeff (φ : DrinfeldData Fq C) (a j : ℕ) : ℕ → C := fun m =>
  if j + 1 ≤ m then
    φ.expCoeff (m - (j + 1)) ^ (φ.Q0 ^ (j + 1)) /
      (theta Fq C ^ (φ.Q0 ^ m) - theta Fq C) ^ (a + 1)
  else 0

/-- The additive series of `u ↦ e_φ(u / θ^{b+1})`. -/
noncomputable def funCoeff (φ : DrinfeldData Fq C) (b : ℕ) : ℕ → C := fun m =>
  φ.expCoeff m * (theta Fq C)⁻¹ ^ ((b + 1) * φ.Q0 ^ m)

end DrinfeldData

/-- The additive series `∑ a_m Z^{Q^m}` at `Z = X_i`, as a formal power series. -/
noncomputable def addX {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (a : ℕ → C) (i : Fin n) :
    MvPowerSeries (Fin n) C := fun m =>
  if h : ∃ k, m = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0

/-- The additive series `∑ a_m Z^{Q^m}` at a point `c`: `∑' m, a_m c^{Q^m}`. -/
noncomputable def addConst {C : Type*} [Field C] [TopologicalSpace C] (Q : ℕ) (a : ℕ → C)
    (c : C) : C :=
  ∑' m, a m * c ^ (Q ^ m)

/-- Constant parts in setting (N), for centres `c : Fin n → C`. -/
noncomputable def arithEv {C : Type*} [Field C] [TopologicalSpace C] {n : ℕ} (c : Fin n → C) :
    ℕ → (ℕ → C) → Fin n → C :=
  fun Q a i => addConst Q a (c i)

/-- Constant parts in setting (F): all zero. -/
def relEv {C : Type*} [Field C] {n : ℕ} : ℕ → (ℕ → C) → Fin n → C := fun _ _ _ => 0

variable (Fq) in
/-- The data of `thm:transfer`: `n` inputs, a Drinfeld module `φ i` and a length `l i ≥ 1` for
each input. -/
structure Family (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq C
  l : Fin n → ℕ
  l_pos : ∀ i, 0 < l i

namespace Family

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- Observation indices at input `i`: `inl ()` is `ξ_i`, `inr (inl ())` is `e_φ(ξ_i)` and
`inr (inr (a, j))` is `γ_{φ_i,j+1,a}(ξ_i)` (`a < l i`, `j < r_i`). -/
abbrev ObsIdx := Σ i : Fin F.n, Unit ⊕ (Unit ⊕ (Fin (F.l i) × Fin (F.φ i).r))

/-- Functional indices: `(i, a, j)` is entry `j+1` of `𝒟_t^{[a]} G_{φ_i,ξ_i}(t)`. -/
abbrev FunIdx := Σ i : Fin F.n, Fin (F.l i) × Fin (F.φ i).r

/-- `S = C⟦X_1,…,X_n⟧ ⧸ 𝔭`. -/
abbrev S (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) := MvPowerSeries (Fin F.n) C ⧸ 𝔭

/-- `L = Frac(S)`. -/
abbrev L (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) := FractionRing (F.S 𝔭)

/-- The value of an additive series of base `Q` at `ξ_i = c_i + x_i`, in `L`. -/
noncomputable def addVal (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (Q : ℕ) (a : ℕ → C) (i : Fin F.n) : F.L 𝔭 :=
  algebraMap (F.S 𝔭) (F.L 𝔭)
    (algebraMap C (F.S 𝔭) (ev Q a i) + Ideal.Quotient.mk 𝔭 (addX Q a i))

/-- The observations `𝒴_{φ_i,l_i}(ξ_i)`: `ξ_i`, `e_φ(ξ_i)` and the `γ_{φ_i,j,a}(ξ_i)`. -/
noncomputable def obs (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.ObsIdx → F.L 𝔭
  | ⟨i, Sum.inl _⟩ => F.addVal ev 𝔭 (F.φ i).Q0 DrinfeldData.inputCoeff i
  | ⟨i, Sum.inr (Sum.inl _)⟩ => F.addVal ev 𝔭 (F.φ i).Q0 (F.φ i).expCoeff i
  | ⟨i, Sum.inr (Sum.inr (a, j))⟩ =>
      F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).colCoeff a.1 j.1) i

/-- The functional columns `𝒢_{φ_i,l_i}(ξ_i)`: entry `(i, a, j)` is
`𝒟_t^{[a]} σ^{j+1} f_{φ_i,ξ_i}(t) ∈ L⟦t⟧`, with coefficient of `t^b` equal to
`binom(b+a, a) · e_φ(ξ_i/θ^{b+a+1})^{Q₀^{j+1}}`. -/
noncomputable def funCol (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.FunIdx → PowerSeries (F.L 𝔭)
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b =>
      ((b + a).choose a : F.L 𝔭) *
        F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).funCoeff (b + a)) i ^ ((F.φ i).Q0 ^ (j.1 + 1))

end Family

/-- A `k`-embedding `ι : k̄_C → M` of the algebraic closure of `k` in `C`, extended by `0` to
`C`. -/
noncomputable def algEmb {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*} [Field M]
    [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (x : C) : M :=
  letI := Classical.propDecidable (IsAlgebraic (RatFunc Fq) x)
  if h : IsAlgebraic (RatFunc Fq) x then ι ⟨x, mem_algebraicClosure_iff.2 h⟩
  else 0

/-- Coefficientwise transport of a power series along `algEmb ι`. -/
noncomputable def mapAlgSeries {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [Field M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {n : ℕ}
    (D : MvPowerSeries (Fin n) C) : MvPowerSeries (Fin n) M :=
  fun m => algEmb ι (MvPowerSeries.coeff m D)

/-- The value `D(u) = ∑' m, ι(D_m) u^m` at `u ∈ M^n`. -/
noncomputable def evalEntire {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {n : ℕ}
    (D : MvPowerSeries (Fin n) C) (u : Fin n → M) : M :=
  ∑' m : Fin n →₀ ℕ, algEmb ι (MvPowerSeries.coeff m D) * ∏ i, u i ^ (m i)

/-- `D` is entire: for every `C_∞`-like field `M` and every `k`-embedding `ι : k̄_C → M` the
transported series converges at every radius `r > 0`. -/
def AlgEntire (Fq : Type*) [Field Fq] [Fintype Fq] {C : Type v} [Field C]
    [Algebra (RatFunc Fq) C] {n : ℕ} (D : MvPowerSeries (Fin n) C) : Prop :=
  ∀ (M : Type u) [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (r : ℝ), 0 < r →
    MvPowerSeries.IsRestricted (fun _ : Fin n => r) (mapAlgSeries ι D)

/-- All coefficients of all `D j` lie in one finite extension of `k` inside `C`. -/
def FiniteCoeffs (Fq : Type*) [Field Fq] [Fintype Fq] {C : Type v} [Field C]
    [Algebra (RatFunc Fq) C] {n : ℕ} {J : Type*} (D : J → MvPowerSeries (Fin n) C) : Prop :=
  ∃ k₀ : IntermediateField (RatFunc Fq) C, FiniteDimensional (RatFunc Fq) k₀ ∧
    ∀ j m, MvPowerSeries.coeff m (D j) ∈ k₀

/-- The Taylor expansion `D(c + X)`: the coefficient of `X^β` is
`∑' m, D_m ∏_i binom(m_i, β_i) c_i^{m_i - β_i}`. -/
noncomputable def shiftSeries {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K)
    (D : MvPowerSeries (Fin n) K) : MvPowerSeries (Fin n) K :=
  fun β => ∑' m : Fin n →₀ ℕ,
    MvPowerSeries.coeff m D * ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i)

namespace Family

variable {C : Type v} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- The functional columns `𝒢_{φ_i,l_i}(u_i)` at a point `u ∈ M^n`, coefficients transported
along `ι`: entry `(i, a, j)` has `t^b`-coefficient
`binom(b+a, a) · (∑' m, ι(funCoeff_{b+a, m}) u_i^{Q₀^m})^{Q₀^{j+1}}`. -/
noncomputable def numCol {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (u : Fin F.n → M) : F.FunIdx → PowerSeries M
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b => ((b + a.1).choose a.1 : M) *
      addConst (F.φ i).Q0 (fun m => algEmb ι ((F.φ i).funCoeff (b + a.1) m)) (u i) ^
        ((F.φ i).Q0 ^ (j.1 + 1))

/-- The hypothesis of the second assertion of `thm:transfer`: at every point `u` of every
`C_∞`-like field `M` (for every `k`-embedding `ι : k̄_C → M`) where no `D j` vanishes, `d`
entries of `𝒢(u)` are algebraically independent over `M(t)` inside `M((t))`. -/
def NumColHyp (Fq : Type*) [Field Fq] [Fintype Fq] {C : Type v} [Field C]
    [Algebra (RatFunc Fq) C] (F : Family Fq C) {J : Type*}
    (D : J → MvPowerSeries (Fin F.n) C) (d : ℕ) : Prop :=
  ∀ (M : Type u) [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (u : Fin F.n → M), (∀ j, evalEntire ι (D j) u ≠ 0) →
    ∃ s : Finset F.FunIdx, s.card = d ∧
      AlgebraicIndependent (RatFunc M)
        (fun j : s => (HahnSeries.ofPowerSeries ℤ M (F.numCol ι u j.1) : LaurentSeries M))

end Family

/-- The Carlitz module `C^{(r)}` of `𝔽_{q^r}`: `φ_T(Z) = θZ + Z^{q^r}` (`s = r`, rank one). -/
noncomputable def carlitzRankData {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (r : ℕ) (hr : 0 < r) : DrinfeldData Fq C where
  s := r
  s_pos := hr
  r := 1
  r_pos := Nat.one_pos
  κ := fun j => if j = 1 then 1 else 0
  κ_alg := fun j => by
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  κ_top := by simp
  κ_supp := fun j hj => by
    rcases hj with h | h
    · simp [h]
    · have : j ≠ 1 := Nat.ne_of_gt h
      simp [this]

/-- `k_r = 𝔽_{q^r}(θ) ⊆ L`: the subfield generated over `k` by the roots of `x^{q^r} = x`. -/
noncomputable def carlitzKr (Fq : Type*) [Field Fq] [Fintype Fq] (L : Type*) [Field L]
    [Algebra (RatFunc Fq) L] (ρ : ℕ) : IntermediateField (RatFunc Fq) L :=
  IntermediateField.adjoin (RatFunc Fq) {x : L | x ^ (Fintype.card Fq ^ ρ) = x}

/-- `Δ = ∑_r ∑_{j ≥ 1} dim_{k_r} Span_{k_r} {ξ_i : r_i = r, l_i ≥ j}` of `thm:main`(b). -/
noncomputable def carlitzDelta {L : Type*} [Field L] [Algebra (RatFunc Fq) L] {n : ℕ}
    (r l : Fin n → ℕ) (ξ : Fin n → L) : ℕ :=
  ∑ ρ ∈ Finset.univ.image r, ∑ j ∈ Finset.Icc 1 (Finset.univ.sup l),
    Module.finrank (carlitzKr Fq L ρ)
      (Submodule.span (carlitzKr Fq L ρ) {x : L | ∃ i, r i = ρ ∧ j ≤ l i ∧ x = ξ i})

/-- `e_{r_i}^{[a]}(ξ_i) ∈ L`: the additive series `∑_m (∂^{[a]} D_{r_i,m}^{-1}) Z^{q_{r_i}^m}` at
`ξ_i = c_i + x_i`. -/
noncomputable def Family.hyperObs {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) (a : ℕ) : F.L 𝔭 :=
  F.addVal ev 𝔭 (qRank (Fq := Fq) (r i))
    (fun m => algebraMap (RatFunc Fq) C
      (expRankCoeff (Fq := Fq) (r i) a (qRank (Fq := Fq) (r i) ^ m))) i

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

/-!
## Theorem 1(a), several period fields, Corollaries 5 and 7

* Morphisms over `𝔽_q[T]`, over any field `C ⊇ k`: the composition `addComp` of additive series,
  the coefficients `DrinfeldData.phiCoeffs` of `φ_T`, `IsInterSeq`, `IsMorphG` (`P ∘ φ_T = ψ_T ∘ P`),
  the endomorphism field `endField φ = E_φ` and the normalization data `NormData φ`
  (`φ'`, `D`, `φ^♮` of §`ssec:intro-drinfeld`);
* the two external inputs as propositions: `H_Pink` (Pink's open image theorem) and `H_Tate`
  (the Tate conjecture for Drinfeld modules, surjectivity), with the Tate towers `TateTower`;
* the count of `thm:main`(a): `ClassData` (isogeny classes, representatives `ψ_λ`, isogenies),
  `Family.xi`, `u_i`, `b_i`, `W_{λj}`, `dCount`, `sumD`, `DeltaF` (setting (F)) and, over a normed
  field, `expVal`, `kerExp`, `obsConst`, `periodSpace`, `periodConsts`, `periodField`, `gPeriod`,
  `DeltaN` (setting (N));
* several period fields: `Family.jointPeriodField`, `Family.jointPeriodFieldL`;
* `cor:periods`: hyperderivative extensions `HyperDeriv`, `HyperDeriv.Bounded`, `kinfLambda`;
* `cor:intersections`: `polydiscRing`, `graphCoord`, `graphSeries`, `graphEval`, `LinIndepOnPrime`.
-/

namespace UnifiedDrinfeldSchanuel

open Classical
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Morphisms, endomorphism fields and normalizations (`sec:norm`) -/

section Morphisms

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Composition of additive series: `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}`, the coefficients
of `∑ a_i (∑ b_j Z^{Q^j})^{Q^i}`. -/
noncomputable def addComp (Q : ℕ) (a b : ℕ → C) : ℕ → C := fun n =>
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i) ^ (Q ^ i)

/-- The identity series `Z`. -/
def addId : ℕ → C := fun n => if n = 0 then 1 else 0

/-- The `m`-fold composite `D ∘ ⋯ ∘ D` (`m = 0` gives `Z`). -/
noncomputable def addCompPow (Q : ℕ) (D : ℕ → C) : ℕ → ℕ → C
  | 0 => addId
  | m + 1 => addComp Q D (addCompPow Q D m)

/-- The coefficients of `φ_T(Z) = θ Z + ∑_j κ_j Z^{Q₀^j}`. -/
noncomputable def DrinfeldData.phiCoeffs (φ : DrinfeldData Fq C) : ℕ → C :=
  fun j => if j = 0 then theta Fq C else φ.κ j

/-- `b` has finite support and intertwines the additive polynomials with coefficients `c`, `c'`:
`b ∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addComp Q b c = addComp Q c' b

/-- `b` is a morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (both with `Q₀ = q`): an
additive polynomial `P = ∑ b_i Z^{q^i}` with `P ∘ φ_T = ψ_T ∘ P`. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffs ψ.phiCoeffs b

/-- The differentials `dP = b_0` of the endomorphisms `P` of `φ`. -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ ⊆ C`: the field generated over `k` by the differentials of the
endomorphisms of `φ` (the fraction field of the ring of differentials). -/
noncomputable def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- A normalization of `φ` (§`ssec:intro-drinfeld`, §`sec:norm`): `m = m_φ` is the inseparable
degree of `E_φ/k`; `P : φ → φ'` is an isogeny with differential one; `D` is an endomorphism of
`φ'` whose `m`-fold composite is `φ'_T`; and `φ^♮ = φnat` is the module over `𝔽_q[T]` with
`φ^♮_T = D^{(m)}` (the coefficients of `D` raised to the power `m`). -/
structure NormData (φ : DrinfeldData Fq C) where
  m : ℕ
  m_eq : m = Field.finInsepDegree (RatFunc Fq) (endField φ)
  φ' : DrinfeldData Fq C
  P : ℕ → C
  P_morph : IsMorphG φ φ' P
  P_zero : P 0 = 1
  D : ℕ → C
  D_morph : IsMorphG φ' φ' D
  D_pow : addCompPow (Fintype.card Fq) D m = φ'.phiCoeffs
  φnat : DrinfeldData Fq C
  φnat_s : φnat.s = 1
  φnat_coeff : ∀ j, φnat.phiCoeffs j = D j ^ m

end Morphisms

/-! ### The external inputs (§`sec:galois`) -/

section Galois

/-- The value at `x ∈ Ω` of the additive polynomial `∑ a_i Z^{Q^i}` (finite support) with
coefficients in `K₀ ⊆ Ω`. -/
noncomputable def evalAdd {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] (Q : ℕ)
    (a : ℕ → K₀) (x : Ω) : Ω :=
  ∑ᶠ i, algebraMap K₀ Ω (a i) * x ^ (Q ^ i)

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω]

/-- An additive polynomial `a` over `K₀` applied to each term of a sequence in `Ω`. -/
noncomputable def mapPoly (a : ℕ → K₀) (x : ℕ → Ω) : ℕ → Ω :=
  fun b => evalAdd (Fintype.card Fq) a (x b)

/-- The `T`-adic Tate module of `ψ` (with `Q₀ = q`) as the set of towers `x = (x_b)` in `Ω` with
`ψ_T(x_0) = 0` and `ψ_T(x_{b+1}) = x_b`. -/
def TateTower (ψ : DrinfeldData Fq K₀) : Set (ℕ → Ω) :=
  {x | evalAdd (Fintype.card Fq) ψ.phiCoeffs (x 0) = (0 : Ω) ∧
    ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffs (x (b + 1)) = x b}

/-- `g` is an additive bijection of the Tate towers of `ψ` commuting with every endomorphism of
`ψ` defined over `K₀`: an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`. -/
structure IsTowerAut (ψ : DrinfeldData Fq K₀) (g : (ℕ → Ω) → (ℕ → Ω)) : Prop where
  bij : Set.BijOn g (TateTower Ω ψ) (TateTower Ω ψ)
  add : ∀ x ∈ TateTower Ω ψ, ∀ y ∈ TateTower Ω ψ, g (x + y) = g x + g y
  comm : ∀ e : ℕ → K₀, IsMorphG ψ ψ e → ∀ x ∈ TateTower Ω ψ,
    g (mapPoly (Fq := Fq) Ω e x) = mapPoly (Fq := Fq) Ω e (g x)

end Galois

/-- **Pink's open image theorem** (R. Pink, *The Mumford-Tate conjecture for Drinfeld-modules*,
Publ. RIMS 33 (1997), Theorem 0.2), at the place `T`, as used in §`sec:galois`: for a Drinfeld
module `ψ` over `𝔽_q[T]` defined over a finitely generated extension `K₀` of `k`, all of whose
endomorphisms over `K̄₀` are defined over `K₀`, the image of `Gal(K̄₀/K₀)` in the centralizer of
`End_{K₀}(ψ)` in `Aut(T_T ψ)` is open: it contains every element of the centralizer that is the
identity on the first `b` levels of the towers, for some `b`. -/
def H_Pink (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ ψ : DrinfeldData Fq K₀, ψ.s = 1 →
      (∀ e : ℕ → AlgebraicClosure K₀,
        IsInterSeq (Fintype.card Fq)
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffs j))
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffs j)) e →
        ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) →
      ∃ b : ℕ, ∀ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        IsTowerAut (AlgebraicClosure K₀) ψ g →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ c < b, g x c = x c) →
        ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x = fun c => σ (x c)

section Galois2

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- The `𝔽_q⟦T⟧`-module structure of the Tate towers: `(α · y)_b = ∑_{j ≤ b} α_j ψ_T^j(y_b)`. -/
noncomputable def actPS (ψ : DrinfeldData Fq K₀) (α : PowerSeries Fq) (y : ℕ → Ω) : ℕ → Ω :=
  fun b => ∑ j ∈ Finset.range (b + 1),
    algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j α)) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffs z)^[j] (y b)

/-- Multiplication of a tower by a constant `c ∈ 𝔽_q`. -/
noncomputable def towerConst (c : Fq) (x : ℕ → Ω) : ℕ → Ω :=
  fun b => algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * x b

end Galois2

/-- **The Tate conjecture for Drinfeld modules**, surjectivity at the place `T` (Taguchi,
Tamagawa; R. Pink and E. Rütsche, J. Number Theory 129 (2009), Theorem 1.1), as used in
§`sec:galois`: for Drinfeld modules `φ, ψ` over `𝔽_q[T]` defined over a finitely generated
extension `K₀` of `k`, every additive, `𝔽_q`-linear, `T`-equivariant and Galois-equivariant map
`T_T φ → T_T ψ` is an `𝔽_q⟦T⟧`-linear combination of finitely many morphisms `φ → ψ` over `K₀`. -/
def H_Tate (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ φ ψ : DrinfeldData Fq K₀, φ.s = 1 → ψ.s = 1 →
      ∀ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
          f (x + y) = f x + f y) →
        (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (towerConst _ c x) = towerConst _ c (f x)) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffs x) =
            mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffs (f x)) →
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b)) →
        ∃ (k : ℕ) (e : Fin k → ℕ → K₀) (α : Fin k → PowerSeries Fq),
          (∀ i, IsMorphG φ ψ (e i)) ∧
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
            f x = ∑ i, actPS (AlgebraicClosure K₀) ψ (α i)
              (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e i) x)

/-! ### The count `Δ` of `thm:main`(a) (§`ssec:intro-main`) -/

section Counting

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The argument `ξ_i = c_i + x_i ∈ S`, `x_i = X_i mod 𝔭` (`c = 0` in setting (F)). -/
noncomputable def Family.xi (F : Family Fq C) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) : F.S 𝔭 :=
  algebraMap C (F.S 𝔭) (c i) + Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)

/-- A choice of isogeny classes (§`ssec:intro-main`): `ℓ` classes, `cls i` the class of the
normalization `φ_i^♮`, pairwise non-isogenous representatives `ψ_λ` (modules over `𝔽_q[T]`), and
isogenies `iso i : φ_i^♮ → ψ_{cls i}`, whose differentials are the `β_i`. -/
structure ClassData (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) where
  ℓ : ℕ
  cls : Fin F.n → Fin ℓ
  cls_surj : Function.Surjective cls
  ψ : Fin ℓ → DrinfeldData Fq C
  ψ_s : ∀ lam, (ψ lam).s = 1
  iso : Fin F.n → ℕ → C
  iso_morph : ∀ i, IsMorphG (N i).φnat (ψ (cls i)) (iso i)
  iso_ne : ∀ i, iso i ≠ 0
  sep : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0

namespace ClassData

variable {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))

/-- `b_i = m_i l_i`. -/
def b (_cd : ClassData F N) (i : Fin F.n) : ℕ := (N i).m * F.l i

/-- `u_i = β_i ξ_i^{m_i} ∈ S`. -/
noncomputable def u (i : Fin F.n) : F.S 𝔭 :=
  algebraMap C (F.S 𝔭) (cd.iso i 0) * (F.xi c 𝔭 i) ^ (N i).m

/-- `W_{λj}`: the `E_λ`-span in `S` of the `u_i` with `i` in the class `λ` and `b_i ≥ j`. -/
noncomputable def W (lam : Fin cd.ℓ) (j : ℕ) : Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam))
    {y | ∃ i, cd.cls i = lam ∧ j ≤ cd.b i ∧ y = cd.u c 𝔭 i}

end ClassData

/-- `dim_E (W / (W ∩ P))`. -/
noncomputable def dCount {E M : Type*} [Field E] [AddCommGroup M] [Module E M]
    (W P : Submodule E M) : ℕ :=
  Module.finrank E (↥W ⧸ P.comap W.subtype)

/-- `∑_λ n_λ ∑_{j ≥ 1} d_{λj}` for period spaces `P_λ ⊆ S`, with `n_λ` the rank of `ψ_λ`
(levels `j > max b_i` contribute nothing). -/
noncomputable def sumD {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (P : ∀ lam : Fin cd.ℓ, Submodule (endField (cd.ψ lam)) (F.S 𝔭)) : ℕ :=
  ∑ lam, (cd.ψ lam).r *
    ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b), dCount (cd.W c 𝔭 lam j) (P lam)

/-- `Δ` in setting (F): `g = 0` and `P_λ = 0`. -/
noncomputable def ClassData.DeltaF {F : Family Fq C} {N : ∀ i, NormData (F.φ i)}
    (cd : ClassData F N) (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : ℕ :=
  sumD cd c 𝔭 (fun _ => ⊥)

end Counting

section Arith

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- `e_φ(u) = ∑' n, c_n u^{Q₀^n}`. -/
noncomputable def DrinfeldData.expVal (φ : DrinfeldData Fq K) (u : K) : K :=
  addConst φ.Q0 φ.expCoeff u

/-- The period lattice `Λ_φ = ker e_φ`. -/
def DrinfeldData.kerExp (φ : DrinfeldData Fq K) : Set K := {u | φ.expVal u = 0}

/-- The observation `𝒴_{ψ,l}(x)` at a constant `x ∈ K`, indexed as `Family.obs`. -/
noncomputable def obsConst (ψ : DrinfeldData Fq K) (l : ℕ) (x : K) :
    Unit ⊕ (Unit ⊕ (Fin l × Fin ψ.r)) → K
  | Sum.inl _ => addConst ψ.Q0 DrinfeldData.inputCoeff x
  | Sum.inr (Sum.inl _) => addConst ψ.Q0 ψ.expCoeff x
  | Sum.inr (Sum.inr (a, j)) => addConst ψ.Q0 (ψ.colCoeff a.1 j.1) x

variable {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))

/-- `P_λ = k Λ_{ψ_λ}`, as the `E_λ`-span of the periods inside `S`. -/
noncomputable def ClassData.periodSpace (lam : Fin cd.ℓ) :
    Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam)) (algebraMap K (F.S 𝔭) '' (cd.ψ lam).kerExp)

/-- The constants `x ∈ k Λ_{ψ_λ}` whose image in `S` lies in `W_{λj}`, i.e. `x ∈ C_{λj}`. -/
def ClassData.periodConsts (lam : Fin cd.ℓ) (j : ℕ) : Set K :=
  {x | x ∈ Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp ∧
    algebraMap K (F.S 𝔭) x ∈ cd.W c 𝔭 lam j}

/-- The field generated over `k` by the observations `𝒴_{ψ_λ,j}(x)`, `x ∈ C_{λj}`, `j ≥ 1`. -/
noncomputable def ClassData.periodField : IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq)
    {y | ∃ (lam : Fin cd.ℓ) (j : ℕ) (x : K), 1 ≤ j ∧ x ∈ cd.periodConsts c 𝔭 lam j ∧
      ∃ idx, y = obsConst (cd.ψ lam) j x idx}

/-- The period term `g`: the transcendence degree of `periodField` over `k` (equal to that
over `k̄`; it is finite). -/
noncomputable def ClassData.gPeriod : ℕ := (Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭)).toNat

/-- `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` in setting (N), with `P_λ = k Λ_{ψ_λ}`. -/
noncomputable def ClassData.DeltaN : ℕ := cd.gPeriod c 𝔭 + sumD cd c 𝔭 (cd.periodSpace 𝔭)

end Arith

/-! ### Several period fields (§`sec:consequences`) -/

section PeriodFields

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- The joint field of periods and quasi-periods `P = k̄(𝒴_{φ_i,1}(ω) : ω ∈ Λ_{φ_i}, i)` of the
modules of a family, inside `K`. -/
noncomputable def Family.jointPeriodField (F : Family Fq K) : IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq)
    ((algebraicClosure (RatFunc Fq) K : Set K) ∪
      {y | ∃ i, ∃ ω ∈ (F.φ i).kerExp, ∃ idx, y = obsConst (F.φ i) 1 ω idx})

/-- The joint period field `P`, mapped into `L = Frac(K⟦X⟧/𝔭)`. -/
noncomputable def Family.jointPeriodFieldL (F : Family Fq K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    IntermediateField (RatFunc Fq) (F.L 𝔭) :=
  F.jointPeriodField.map (IsScalarTower.toAlgHom (RatFunc Fq) K (F.L 𝔭))

end PeriodFields

/-! ### Hyperderivatives of values (`cor:periods`) -/

section Periods

variable (Fq) in
/-- A hyperderivative extension on a `k`-subalgebra `A ⊆ C`: a ring map `D : A → C⟦w⟧` with
`D(f) = f + O(w)` that is the Taylor map `c(θ) ↦ c(θ + w) = ∑_j ∂^{[j]} c · w^j` on `k`. The
coefficient of `w^a` in `D f` is the hyperderivative `f^{(a)}`. -/
structure HyperDeriv {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (A : Subalgebra (RatFunc Fq) C) where
  /-- The map `f ↦ ∑_j f^{(j)} w^j`. -/
  toHom : A →+* PowerSeries C
  constantCoeff_toHom : ∀ f : A, PowerSeries.constantCoeff (toHom f) = f
  coeff_algebraMap : ∀ (c : RatFunc Fq) (j : ℕ),
    PowerSeries.coeff j (toHom (algebraMap (RatFunc Fq) A c)) =
      algebraMap (RatFunc Fq) C (hasseDerivRat (Fq := Fq) j c)

/-- Each coefficient map `f ↦ f^{(j)}` of a hyperderivative extension is bounded. -/
def HyperDeriv.Bounded {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    {A : Subalgebra (RatFunc Fq) K} (D : HyperDeriv Fq A) : Prop :=
  ∀ j : ℕ, ∃ M : ℝ, ∀ f : A, ‖PowerSeries.coeff j (D.toHom f)‖ ≤ M * ‖(f : K)‖

variable (Fq) in
/-- `F₁ = k_∞(λ)`: the `k`-algebra generated by the closure `k_∞` of `k` in `K` and `λ`. -/
noncomputable def kinfLambda (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] (lam : K) :
    Subalgebra (RatFunc Fq) K :=
  Algebra.adjoin (RatFunc Fq)
    (((algebraMap (RatFunc Fq) K).range.topologicalClosure : Set K) ∪ {lam})

end Periods

/-! ### Analytic subvarieties of graphs (`cor:intersections`) -/

section Intersections

/-- The affinoid algebra `K⟨U/ρ⟩` of the closed polydisc of radii `ρ`. -/
abbrev polydiscRing (K : Type*) [NormedField K] [IsUltrametricDist K] {n : ℕ} (ρ : Fin n → ℝ) :=
  ↥(MvPowerSeries.IsRestricted.subring (R := K) ρ)

/-- The coordinates `(U, φ)`: `inl i` is `U_i`, `inr ⟨i, a⟩` is `φ_{i,a} = e_{r_i}^{[a]}(U_i)`. -/
abbrev graphCoord (n : ℕ) (l : Fin n → ℕ) := Fin n ⊕ (Σ i : Fin n, Fin (l i))

/-- The coordinate functions `U_i` and `e_{r_i}^{[a]}(U_i)` as power series in `U`. -/
noncomputable def graphSeries (K : Type*) [Field K] [Algebra (RatFunc Fq) K] {n : ℕ}
    (r l : Fin n → ℕ) : graphCoord n l → MvPowerSeries (Fin n) K
  | Sum.inl i => MvPowerSeries.X i
  | Sum.inr ⟨i, a⟩ => addX (qRank (Fq := Fq) (r i))
      (fun m => algebraMap (RatFunc Fq) K
        (expRankCoeff (Fq := Fq) (r i) a.1 (qRank (Fq := Fq) (r i) ^ m))) i

/-- `P(U, φ(U)) ∈ K⟦U⟧` for a polynomial `P` over `k̄ = algebraicClosure k K`. -/
noncomputable def graphEval (K : Type*) [Field K] [Algebra (RatFunc Fq) K] {n : ℕ}
    (r l : Fin n → ℕ) (P : MvPolynomial (graphCoord n l) (algebraicClosure (RatFunc Fq) K)) :
    MvPowerSeries (Fin n) K :=
  MvPolynomial.eval₂
    ((algebraMap K (MvPowerSeries (Fin n) K)).comp
      (algebraicClosure (RatFunc Fq) K).val.toRingHom)
    (graphSeries (Fq := Fq) K r l) P

/-- For every `ρ'`, the coordinates `U_i` with `r_i = ρ'` are linearly independent over `k_{ρ'}`
as functions on `V(𝔓)`: a `k_{ρ'}`-combination `∑ e_i U_i` supported on `{i : r_i = ρ'}` that
lies in `𝔓` is trivial. -/
def LinIndepOnPrime (Fq : Type*) [Field Fq] [Fintype Fq] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [Algebra (RatFunc Fq) K] {n : ℕ} (ρ : Fin n → ℝ) (r : Fin n → ℕ)
    (𝔓 : Ideal (polydiscRing K ρ)) : Prop :=
  ∀ (ρ' : ℕ) (e : Fin n → K), (∀ i, r i ≠ ρ' → e i = 0) → (∀ i, e i ∈ carlitzKr Fq K ρ') →
    (∀ f : polydiscRing K ρ,
      (f : MvPowerSeries (Fin n) K) = ∑ i, MvPowerSeries.C (e i) * MvPowerSeries.X i → f ∈ 𝔓) →
    e = 0

end Intersections

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

/-!
## Corollaries 4 and 9

* `Family.argSpanRank` (`ρ_j`), `Family.singleSum` (`∑_j ρ_j`), `DrinfeldData.coeffField`
  (`k(κ)`), `DrinfeldData.hyperExpCoeff` (coefficients of `e_φ^{[a]}`);
* trees: `DrinfeldData.algExpSet` (`H`), `DrinfeldData.treeBaseField` (`B_φ`),
  `DrinfeldData.treeOutput`, `DrinfeldData.treeValAux`, `DrinfeldData.treeVal`, `IsTreeVertex`.
-/

namespace UnifiedDrinfeldSchanuel

open Classical
open scoped RatFunc



section Single

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `ρ_j = dim_E Span_E {ξ_i : l_i ≥ j}` (in `S`). -/
noncomputable def Family.argSpanRank (F : Family Fq C) (E : IntermediateField (RatFunc Fq) C)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (j : ℕ) : ℕ :=
  Module.finrank E (Submodule.span E {y : F.S 𝔭 | ∃ i, j ≤ F.l i ∧ y = F.xi c 𝔭 i})

/-- `∑_{j ≥ 1} ρ_j` for `E = E_φ` (terms with `j > max l_i` vanish). -/
noncomputable def Family.singleSum (F : Family Fq C) (φ : DrinfeldData Fq C) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (Finset.univ.sup F.l), F.argSpanRank (endField φ) c 𝔭 j

/-- The field `k(κ_1, …, κ_r)` of coefficients of `φ`. -/
noncomputable def DrinfeldData.coeffField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (Set.range φ.κ)

/-- Coefficients of `e_φ^{[a]}(Z) = ∑_n c_n^{[a]} Z^{Q₀^n}`, where `c_n^{[a]}` is the coefficient
of `w^a` in `D(c_n)` for a hyperderivative extension `D` on `k(κ)`. -/
noncomputable def DrinfeldData.hyperExpCoeff (φ : DrinfeldData Fq C)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (a : ℕ) : ℕ → C := fun m =>
  if h : φ.expCoeff m ∈ φ.coeffField then PowerSeries.coeff a (D.toHom ⟨φ.expCoeff m, h⟩) else 0

end Single

/-! ## 4. Trees of values (`cor:trees`) -/

section Trees

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- `H = {u : e_φ(u) ∈ k̄}`. -/
def DrinfeldData.algExpSet (φ : DrinfeldData Fq K) : Set K :=
  {u | IsAlgebraic (RatFunc Fq) (φ.expVal u)}

/-- `B_φ = k̄(𝒴_{φ,l}(w) : w ∈ H, l ≥ 1)` (as a subfield of `K` over `k`). -/
noncomputable def DrinfeldData.treeBaseField (φ : DrinfeldData Fq K) : IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq)
    ((algebraicClosure (RatFunc Fq) K : Set K) ∪
      {y | ∃ w ∈ φ.algExpSet, ∃ l : ℕ, 1 ≤ l ∧ ∃ idx, y = obsConst φ l w idx})

/-- Output number `c` (`c < r·l`) of an input `u` at length `l`: `c = 0` is `e_φ(u)`;
`1 ≤ c < r` is `F_c(u)` (`Fval`, `= γ_{φ,c,0}(u)`); `c = r + (a-1) r + j` (`1 ≤ a < l`,
`0 ≤ j < r`) is `γ_{φ,j+1,a}(u)`, entry `j+1` of `𝒟_t^{[a]}G_{φ,u}(θ)`. (The length `l` only
bounds the admissible `c`.) -/
noncomputable def DrinfeldData.treeOutput (φ : DrinfeldData Fq K) (u : K) (c : ℕ) : K :=
  if c = 0 then φ.expVal u
  else if c < φ.r then addConst φ.Q0 (φ.colCoeff 0 (c - 1)) u
  else addConst φ.Q0 (φ.colCoeff (1 + (c - φ.r) / φ.r) ((c - φ.r) % φ.r)) u

/-- Value at the end of the path `cs`, starting from the value `u` at the vertex `path`. -/
noncomputable def DrinfeldData.treeValAux (φ : DrinfeldData Fq K) : K → List ℕ → K
  | u, [] => u
  | u, c :: cs => φ.treeValAux (φ.treeOutput u c) cs

/-- The value at the vertex `i :: cs` of the tree with roots `α`. -/
noncomputable def DrinfeldData.treeVal (φ : DrinfeldData Fq K) {m : ℕ} (α : Fin m → K) : List ℕ → K
  | [] => 0
  | i :: cs => if h : i < m then φ.treeValAux (α ⟨i, h⟩) cs else 0

/-- `p` is a vertex of the tree with `m` roots and lengths `len`: `p = i :: c₁ :: ⋯ :: c_d` with
`i < m` and `c_{k+1} < r · len(i :: c₁ :: ⋯ :: c_k)`. -/
def IsTreeVertex (m r : ℕ) (len : List ℕ → ℕ) : List ℕ → Prop
  | [] => False
  | i :: cs => i < m ∧ ∀ k (hk : k < cs.length), cs[k] < r * len ((i :: cs).take (k + 1))

end Trees

end UnifiedDrinfeldSchanuel
