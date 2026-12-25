module

public import Mathlib

@[expose] public section

/-!
# Challenge: A Unified Schanuel Inequality for Drinfeld Modules

The statements a reader should audit. This file imports only Mathlib, restates every
definition the theorems mention, and states the theorems with `sorry`. `Solution.lean` imports
the development, and Comparator checks that it defines these objects identically and proves
exactly these statements with the standard axioms. Theorem numbers refer to the preprint.
Theorem 1(a) and Theorem 11.1 assume `H_Pink` (Pink's open image theorem) and `H_Tate` (the Tate conjecture for
Drinfeld modules), which enter as hypotheses of the statements.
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

/-- `D_{r,a} = ∏_{i<a} (θ^{q_r^a} - θ^{q_r^i})`, the Carlitz factorial for `q_r = q^r`, as a
polynomial over `Fq` (its coefficients lie in the prime field). -/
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
/-- Every nonzero polynomial maps to a unit of `RatFunc Fq⟦Z⟧` under `taylorPoly` (its constant term
is the nonzero rational function `P(θ)`). -/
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

/-- The `j`-th coefficient hyperderivative `∂^{[j]} c`: the coefficient of `Z^j` in `c(θ + Z)`. -/
noncomputable def hasseDerivRat (j : ℕ) (c : RatFunc Fq) : RatFunc Fq :=
  (taylorHom (Fq := Fq) c).coeff j

/-- The coefficient of `X^m` in `E_{r,j}(X) = ∑_{a≥0} (∂^{[j]} D_{r,a}^{-1}) X^{q_r^a}`. -/
noncomputable def expRankCoeff (r j m : ℕ) : RatFunc Fq := by
  classical
  exact if h : ∃ a : ℕ, m = qRank (Fq := Fq) r ^ a then
    hasseDerivRat (Fq := Fq) j (DrankRat (Fq := Fq) r (Nat.find h))⁻¹
  else 0

/-- `C_∞`-like fields: complete, algebraically closed, ultrametric, with a `k`-algebra structure
such that `‖θ‖ = q` and nonzero constants have norm one. -/
class CinfField (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : Prop where
  ultrametric : IsUltrametricDist K
  complete : CompleteSpace K
  algClosed : IsAlgClosed K
  norm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ)
  norm_const : ∀ c : Fq, c ≠ 0 → ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)‖ = 1

/-- The Carlitz hyperderivative exponential `e_C^{[a]}(u) = ∑_m (∂^{[a]} D_m^{-1}) u^{q^m}` at a
point `u` of a `C_∞`-like field (coefficients `expRankCoeff 1 a`). -/
noncomputable def carlitzHyperExp {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (a : ℕ) (u : K) : K :=
  ∑' m, algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- A Drinfeld module `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with `κ_j
∈ C` algebraic over `k`, `κ_r ≠ 0` and `κ_j = 0` for `j ∉ [1, r]`. -/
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

/-- The coefficients of `e_φ(Z) = ∑ c_n Z^{Q₀^n}`: `c_0 = 1` and `(θ^{Q₀^n} - θ) c_n =
∑_{j=1}^{min(n,r)} κ_j c_{n-j}^{Q₀^j}` (`crec`). -/
noncomputable def expCoeff (φ : DrinfeldData Fq C) : ℕ → C
  | 0 => 1
  | n + 1 => (theta Fq C ^ (φ.Q0 ^ (n + 1)) - theta Fq C)⁻¹ *
      ∑ j ∈ Finset.range (min (n + 1) φ.r),
        φ.κ (j + 1) * expCoeff φ (n - j) ^ (φ.Q0 ^ (j + 1))
  decreasing_by omega

/-- The additive series of the input itself, `Z = Z^{Q^0}`. -/
def inputCoeff : ℕ → C := fun m => if m = 0 then 1 else 0

/-- The additive series of `γ_{φ,j+1,a}` (`eq:gamma`, `0 ≤ j < r`): `∑_n c_n^{Q₀^{j+1}}
Z^{Q₀^{n+j+1}} / (θ^{Q₀^{n+j+1}} - θ)^{a+1}`, indexed by `m = n + j + 1`. -/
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
/-- The data of `thm:transfer`: `n` inputs, a Drinfeld module `φ i` and a length `l i ≥ 1` for each
input. -/
structure Family (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq C
  l : Fin n → ℕ
  l_pos : ∀ i, 0 < l i

namespace Family

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- Observation indices at input `i`: `inl ()` is `ξ_i`, `inr (inl ())` is `e_φ(ξ_i)` and `inr (inr
(a, j))` is `γ_{φ_i,j+1,a}(ξ_i)` (`a < l i`, `j < r_i`). -/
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

/-- The functional columns `𝒢_{φ_i,l_i}(ξ_i)`: entry `(i, a, j)` is `𝒟_t^{[a]} σ^{j+1}
f_{φ_i,ξ_i}(t) ∈ L⟦t⟧`, with coefficient of `t^b` equal to `binom(b+a, a) ·
e_φ(ξ_i/θ^{b+a+1})^{Q₀^{j+1}}`. -/
noncomputable def funCol (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.FunIdx → PowerSeries (F.L 𝔭)
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b =>
      ((b + a).choose a : F.L 𝔭) *
        F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).funCoeff (b + a)) i ^ ((F.φ i).Q0 ^ (j.1 + 1))

end Family

/-- A `k`-embedding `ι : k̄_C → M` of the algebraic closure of `k` in `C`, extended by `0` to `C`.
-/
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

/-- The Taylor expansion `D(c + X)`: the coefficient of `X^β` is `∑' m, D_m ∏_i binom(m_i, β_i)
c_i^{m_i - β_i}`. -/
noncomputable def shiftSeries {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K)
    (D : MvPowerSeries (Fin n) K) : MvPowerSeries (Fin n) K :=
  fun β => ∑' m : Fin n →₀ ℕ,
    MvPowerSeries.coeff m D * ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i)

namespace Family

variable {C : Type v} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- The functional columns `𝒢_{φ_i,l_i}(u_i)` at a point `u ∈ M^n`, coefficients transported along
`ι`: entry `(i, a, j)` has `t^b`-coefficient `binom(b+a, a) · (∑' m, ι(funCoeff_{b+a, m})
u_i^{Q₀^m})^{Q₀^{j+1}}`. -/
noncomputable def numCol {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (u : Fin F.n → M) : F.FunIdx → PowerSeries M
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b => ((b + a.1).choose a.1 : M) *
      addConst (F.φ i).Q0 (fun m => algEmb ι ((F.φ i).funCoeff (b + a.1) m)) (u i) ^
        ((F.φ i).Q0 ^ (j.1 + 1))

/-- The hypothesis of the second assertion of `thm:transfer`: at every point `u` of every `C_∞`-like
field `M` (for every `k`-embedding `ι : k̄_C → M`) where no `D j` vanishes, `d` entries of `𝒢(u)`
are algebraically independent over `M(t)` inside `M((t))`. -/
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

namespace UnifiedDrinfeldSchanuel

open Classical
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Morphisms

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Composition of additive series: `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}`, the coefficients of
`∑ a_i (∑ b_j Z^{Q^j})^{Q^i}`. -/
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

/-- `b` has finite support and intertwines the additive polynomials with coefficients `c`, `c'`: `b
∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addComp Q b c = addComp Q c' b

/-- `b` is a morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (both with `Q₀ = q`): an additive
polynomial `P = ∑ b_i Z^{q^i}` with `P ∘ φ_T = ψ_T ∘ P`. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffs ψ.phiCoeffs b

/-- The differentials `dP = b_0` of the endomorphisms `P` of `φ`. -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ ⊆ C`: the field generated over `k` by the differentials of the
endomorphisms of `φ` (the fraction field of the ring of differentials). -/
noncomputable def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- A normalization of `φ` (§`ssec:intro-drinfeld`, §`sec:norm`): `m = m_φ` is the inseparable
degree of `E_φ/k`; `P : φ → φ'` is an isogeny with differential one; `D` is an endomorphism of `φ'`
whose `m`-fold composite is `φ'_T`; and `φ^♮ = φnat` is the module over `𝔽_q[T]` with `φ^♮_T =
D^{(m)}` (the coefficients of `D` raised to the power `m`). -/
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

/-- `g` is an additive bijection of the Tate towers of `ψ` commuting with every endomorphism of `ψ`
defined over `K₀`: an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`. -/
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

/-- **The Tate conjecture for Drinfeld modules**, surjectivity at the place `T` (Taguchi, Tamagawa;
R. Pink and E. Rütsche, J. Number Theory 129 (2009), Theorem 1.1), as used in §`sec:galois`: for
Drinfeld modules `φ, ψ` over `𝔽_q[T]` defined over a finitely generated extension `K₀` of `k`, every
additive, `𝔽_q`-linear, `T`-equivariant and Galois-equivariant map `T_T φ → T_T ψ` is an
`𝔽_q⟦T⟧`-linear combination of finitely many morphisms `φ → ψ` over `K₀`. -/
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

/-- `∑_λ n_λ ∑_{j ≥ 1} d_{λj}` for period spaces `P_λ ⊆ S`, with `n_λ` the rank of `ψ_λ` (levels `j
> max b_i` contribute nothing). -/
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

/-- The period term `g`: the transcendence degree of `periodField` over `k` (equal to that over
`k̄`; it is finite). -/
noncomputable def ClassData.gPeriod : ℕ := (Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭)).toNat

/-- `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}` in setting (N), with `P_λ = k Λ_{ψ_λ}`. -/
noncomputable def ClassData.DeltaN : ℕ := cd.gPeriod c 𝔭 + sumD cd c 𝔭 (cd.periodSpace 𝔭)

end Arith

end UnifiedDrinfeldSchanuel

namespace UnifiedDrinfeldSchanuel

open Family
open scoped RatFunc

universe u v w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **Denis's conjecture with derivatives** (Corollary 2 of the preprint; Pellarin, Conjectures 2.1
(`l_i = 1`) and 2.2 (`l_i = p`), and the strengthening for every `N` with `l_i = N + 1`). If
`u_1,…,u_n ∈ K` are linearly independent over `k`, then among the `u_i` and `e_C^{[a]}(u_i)` (`0 ≤ a
< l_i`) there are `l_1 + ⋯ + l_n` elements algebraically independent over `k`. -/
theorem denis_schanuel {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) (l : Fin n → ℕ) :
    ∃ s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))), s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => u i
        | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)) := by
  sorry

/-- **Denis's analogue of Schanuel's conjecture** (Pellarin, Conjecture 2.1). If `u_1,…,u_n ∈ K` are
linearly independent over `k`, then `trdeg_k k(u_1,…,u_n, e_C(u_1),…,e_C(u_n)) ≥ n`, where `e_C =
carlitzHyperExp 0` is the Carlitz exponential. -/
theorem denis_schanuel_conjecture {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    (n : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ Set.range (fun i => carlitzHyperExp (Fq := Fq) 0 (u i)))) := by
  sorry

/-- **Denis's conjecture with derivatives** (Pellarin, Conjecture 2.2). If `u_1,…,u_n ∈ K` are
linearly independent over `k` and `p` is the characteristic of `Fq`, then the `u_i` and the
hyperderivatives `e_C^{[a]}(u_i)` with `0 ≤ a < p` generate a field of transcendence degree at least
`p n` over `k`. For `a < p` the hyperderivative `e_C^{[a]}` is `1/a!` times the `a`-th derivative of
`e_C` with respect to `θ`, so this field is the one in Pellarin's statement. -/
theorem denis_schanuel_derivatives {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u) :
    ((ringChar Fq * n : ℕ) : Cardinal) ≤ Algebra.trdeg (RatFunc Fq)
      (IntermediateField.adjoin (RatFunc Fq)
        (Set.range u ∪ {x | ∃ i, ∃ a < ringChar Fq, x = carlitzHyperExp (Fq := Fq) a (u i)})) := by
  sorry

/-- **Fields of type `C_∞` exist.** For every finite field `Fq` there is a complete, algebraically
closed, ultrametric field over `k = Fq(θ)` with `‖θ‖ = q` and nonzero constants of norm one, so the
hypotheses of the theorems above can be satisfied. The development constructs `C_∞` as the
completion of an algebraic closure of `Fq((1/θ))`. -/
theorem exists_cinfField (Fq : Type) [Field Fq] [Fintype Fq] :
    ∃ (K : Type) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K := by
  sorry

/-- **The series `e_C^{[a]}(u)` converges.** In every `C_∞`-like field, the series `∑_m expRankCoeff
1 a m · u^m` whose sum is `carlitzHyperExp a u` is summable, for every `a` and `u`. -/
theorem carlitzHyperExp_summable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (a : ℕ) (u : K) :
    Summable (fun m => algebraMap (RatFunc Fq) K (expRankCoeff (Fq := Fq) 1 a m) * u ^ m) := by
  sorry

/-- **Theorem 8 (`thm:transfer`), first assertion, setting (F).** Let `C` be algebraically closed
containing `k`, `S = C⟦X_1,…,X_n⟧/𝔭` with `𝔭` prime, `L = Frac(S)` and `ξ_i = X_i mod 𝔭`. If `D₀`
entries of the functional columns `𝒢_{φ_i,l_i}(ξ_i)` are algebraically independent over `L(t)`
inside `L((t))`, then for every `h ≤ dim S` some `h + D₀` of the observations `𝒴_{φ_i,l_i}(ξ_i)` are
algebraically independent over `C`. -/
theorem transfer_relative {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (D₀ : ℕ) (hD : ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
          LaurentSeries (F.L 𝔭)))) :
    ∃ s : Finset F.ObsIdx, s.card = h + D₀ ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  sorry

/-- **Theorem 8 (`thm:transfer`), first assertion, setting (N).** The same for a `C_∞`-like field
`K` (`CinfField`), arguments `ξ_i = c_i + x_i` with centres `c_i ∈ K` and base field `k`. -/
theorem transfer_arithmetic {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (D₀ : ℕ) (hD : ∃ s : Finset F.FunIdx, s.card = D₀ ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
          LaurentSeries (F.L 𝔭)))) :
    ∃ s : Finset F.ObsIdx, s.card = h + D₀ ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  sorry

/-- **Theorem 8 (`thm:transfer`), second assertion, setting (N).** Let `K`, `S`, `ξ` be as in
`transfer_arithmetic` and let `D_j` (`j ∈ J`) be entire power series with coefficients in one finite
extension of `k` (`FiniteCoeffs`, `AlgEntire`) and `D_j(ξ) ≠ 0`. Suppose that for every `C_∞`-like
`M` in the universe of `K`, every `k`-embedding of the algebraic closure of `k` in `K` into `M` and
every `u ∈ M^n` with all `D_j(u) ≠ 0`, some `d` entries of `𝒢_{φ_i,l_i}(u_i)` are algebraically
independent over `M(t)` (`NumColHyp`). Then for every `h ≤ dim S` some `h + d` observations are
algebraically independent over `k`. -/
theorem transfer2_arithmetic {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) K)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, shiftSeries c (D j) ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  sorry

/-- **Theorem 8 (`thm:transfer`), second assertion, setting (F).** Same as `transfer2_arithmetic`
with `C` algebraically closed containing `k`, `ξ_i = x_i`, `D_j(ξ) = D_j mod 𝔭` and base field `C`.
The field `C` carries no norm, so the series `D_j` are entire through their transports to `C_∞`-like
fields (`AlgEntire`). -/
theorem transfer2_relative {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) C)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, D j ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  sorry

/-- **Theorem 1(b) (`thm:main`), setting (N).** Every `φ_i` is the Carlitz module `C^{(r_i)}`
(`carlitzRankData`). With `K`, `S`, `ξ` as in `transfer_arithmetic`, for every `h ≤ dim S` some `h +
Δ` observations are algebraically independent over `k`, where `Δ = ∑_r ∑_{j≥1} dim_{k_r}
Span_{k_r}{ξ_i : r_i = r, l_i ≥ j}`, `k_r = 𝔽_{q^r}(θ)` (`carlitzDelta`). -/
theorem mainB_carlitz_arith {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  sorry

/-- **Theorem 1(b) (`thm:main`), setting (F).** Same as `mainB_carlitz_arith` with `C` algebraically
closed containing `k`, `ξ_i = x_i` and base field `C`. -/
theorem mainB_carlitz_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  sorry

/-- **Corollary 6 (`cor:iterations`, iterated exponentials).** Let `z_0 = 1` and `z_{i+1} =
e_C(z_i)` in a `C_∞`-like field, where `e_C = carlitzHyperExp 0` is the Carlitz exponential. Then
`z_1,…,z_n` are algebraically independent over `k` for every `n`. -/
theorem iterated_exponentials {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (z : ℕ → K) (hz0 : z 0 = 1)
    (hz : ∀ i, z (i + 1) = carlitzHyperExp (Fq := Fq) 0 (z i)) (n : ℕ) :
    AlgebraicIndependent (RatFunc Fq) (fun i : Fin n => z (i + 1)) := by
  sorry

/-- **Theorem 1(a) (`thm:main`), setting (N).** Let `K` be a `C_∞`-like field and `φ_1, …, φ_n`
Drinfeld modules over `𝔽_q[T]` with coefficients algebraic over `k`. For every choice of
normalizations `N` and isogeny classes `cd`, and every `h ≤ dim S`, some `h + Δ` of the observations
`𝒴_{φ_i,l_i}(ξ_i)` are algebraically independent over `k`, where `Δ = g + ∑_λ n_λ ∑_{j ≥ 1} d_{λj}`
(`DeltaN`). Assumes `H_Pink` and `H_Tate` in the universe of `K`. -/
theorem mainA_drinfeld_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaN c 𝔭 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  sorry

/-- **Theorem 1(a) (`thm:main`), setting (F).** `C` algebraically closed, `ξ_i = x_i`: some `h + Δ`
observations are algebraically independent over `C`, where `g = 0`, `P_λ = 0` and `Δ = ∑_λ n_λ ∑_{j
≥ 1} d_{λj}` (`DeltaF`). Assumes `H_Pink` and `H_Tate` in the universe of `C`. -/
theorem mainA_drinfeld_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx, s.card = h + cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  sorry

/-- **Theorem 11.1 (`joint`), setting (N).** With the data of `mainA_drinfeld_arith`, the
transcendence degree over `L(t)` of the functional columns `𝒢_{φ_i,l_i}(ξ_i)` equals `Δ` (`DeltaN`):
some `Δ` columns are algebraically independent and every independent set has at most `Δ` elements.
Every other choice `(N', cd')` gives the same `Δ`. -/
theorem joint_exact_arith {K : Type w} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq K) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaN c 𝔭 ∧ AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    (∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaN c 𝔭) ∧
    ∀ (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N'), cd'.DeltaN c 𝔭 = cd.DeltaN c 𝔭 := by
  sorry

/-- **Theorem 11.1 (`joint`), setting (F).** The same with `C` algebraically closed, `ξ_i = x_i` and
`DeltaF`. -/
theorem joint_exact_rel {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] :
    (∃ s : Finset F.FunIdx, s.card = cd.DeltaF (fun _ => (0 : C)) 𝔭 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭)))) ∧
    (∀ s : Finset F.FunIdx, AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol relEv 𝔭 j.1) :
        LaurentSeries (F.L 𝔭))) → s.card ≤ cd.DeltaF (fun _ => (0 : C)) 𝔭) ∧
    ∀ (N' : ∀ i, NormData (F.φ i)) (cd' : ClassData F N'),
      cd'.DeltaF (fun _ => (0 : C)) 𝔭 = cd.DeltaF (fun _ => (0 : C)) 𝔭 := by
  sorry

/-- **Normalizations exist** (§`sec:norm`): every Drinfeld module over `𝔽_q[T]` with coefficients in
an algebraically closed field has a normalization, so Theorem 1(a) is not vacuous. -/
theorem exists_normData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) : Nonempty (NormData φ) := by
  sorry

/-- **Isogeny classes exist** (§`ssec:intro-main`): for every family and every choice of
normalizations there is a choice of classes, representatives and isogenies. -/
theorem exists_classData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) : Nonempty (ClassData F N) := by
  sorry

/-- **The period term `g` is finite** (Lemma 9.1 `isog`), so `gPeriod` (a `toNat`) is the
transcendence degree itself. -/
theorem gPeriod_finite {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭) < Cardinal.aleph0 := by
  sorry

/-- **Drinfeld data of every rank exist.** For every field `C ⊇ k`, every `s > 0` and every `r > 0`
there are Drinfeld data with `Q₀ = q^s` and rank `r`, namely `φ_T(Z) = θZ + Z^{Q₀^r}` (`κ_r = 1`).
-/
theorem exists_drinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (s r : ℕ)
    (hs : 0 < s) (hr : 0 < r) :
    ∃ φ : DrinfeldData Fq C, φ.s = s ∧ φ.r = r ∧ φ.κ r = 1 := by
  sorry

section Summable

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- The exponential `e_φ(z) = ∑ c_m z^{Q₀^m}` converges at every `z` of a `C_∞`-like field. -/
theorem summable_expCoeff (φ : DrinfeldData Fq K) (z : K) :
    Summable fun m => φ.expCoeff m * z ^ (φ.Q0 ^ m) := by
  sorry

/-- **The constant parts of the observations are genuine sums.** In setting (N), every observation
`obs (arithEv c) 𝔭 x` is the value `addVal` of an additive series `a` whose constant part `∑' m, a_m
c_i^{Q₀^m}` is the sum of a summable family. -/
theorem summable_obs_coeff (F : Family Fq K) (c : Fin F.n → K) (x : F.ObsIdx) :
    ∃ a : ℕ → K, Summable (fun m => a m * c x.1 ^ ((F.φ x.1).Q0 ^ m)) ∧
      ∀ 𝔭 : Ideal (MvPowerSeries (Fin F.n) K),
        F.obs (arithEv c) 𝔭 x = F.addVal (arithEv c) 𝔭 (F.φ x.1).Q0 a x.1 := by
  sorry

/-- **The constant parts of the functional columns are genuine sums.** In setting (N), the
coefficient of `t^b` in the functional column `funCol (arithEv c) 𝔭 ⟨i, (a, j)⟩` is `binom(b+a, a) ·
addVal(funCoeff (b+a))^{Q₀^{j+1}}`, and the constant part `∑' m, funCoeff_{b+a, m} c_i^{Q₀^m}` of
that `addVal` is the sum of a summable family. -/
theorem summable_funCol_coeff (F : Family Fq K) (c : Fin F.n → K) (i : Fin F.n)
    (a : Fin (F.l i)) (j : Fin (F.φ i).r) (b : ℕ) :
    Summable (fun m => (F.φ i).funCoeff (b + a.1) m * c i ^ ((F.φ i).Q0 ^ m)) ∧
      ∀ 𝔭 : Ideal (MvPowerSeries (Fin F.n) K),
        PowerSeries.coeff b (F.funCol (arithEv c) 𝔭 ⟨i, (a, j)⟩) =
          ((b + a.1).choose a.1 : F.L 𝔭) *
            F.addVal (arithEv c) 𝔭 (F.φ i).Q0 ((F.φ i).funCoeff (b + a.1)) i ^
              ((F.φ i).Q0 ^ (j.1 + 1)) := by
  sorry

/-- **The coefficients of `e_r^{[a]}` give a convergent series** (`Family.hyperObs`): for `r > 0`,
`∑_m (∂^{[a]} D_{r,m}^{-1}) z^{q_r^m}` converges at every `z` of a `C_∞`-like field. -/
theorem summable_hyperObs_coeff {r : ℕ} (hr : 0 < r) (a : ℕ) (z : K) :
    Summable fun m => algebraMap (RatFunc Fq) K
        (expRankCoeff (Fq := Fq) r a (qRank (Fq := Fq) r ^ m)) * z ^ (qRank (Fq := Fq) r ^ m) := by
  sorry

end Summable

/-- **The series inside `numCol` converge:** for every `C_∞`-like field `M`, every `k`-embedding `ι
: k̄_C → M`, every module `φ` over `C`, every `b` and every `z ∈ M`, `∑_m ι(funCoeff_{b, m})
z^{Q₀^m}` converges. -/
theorem summable_numCol_coeff {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (φ : DrinfeldData Fq C) (b : ℕ)
    (z : M) : Summable fun m => algEmb ι (φ.funCoeff b m) * z ^ (φ.Q0 ^ m) := by
  sorry

/-- **The series `evalEntire ι D u` converges** for an entire series `D` (`AlgEntire`), at every
point `u` of every `C_∞`-like field `M` (in the universe of `AlgEntire`) and every `ι`. -/
theorem summable_evalEntire {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    {D : MvPowerSeries (Fin n) C} (hD : AlgEntire.{u, v} Fq D) (M : Type u) [NormedField M]
    [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (u : Fin n → M) :
    Summable fun m : Fin n →₀ ℕ => algEmb ι (MvPowerSeries.coeff m D) * ∏ i, u i ^ (m i) := by
  sorry

/-- **The coefficients of `shiftSeries c D` are genuine sums.** In setting (N), for a collection `D`
with `FiniteCoeffs` and entire (`AlgEntire`, `K : Type u`), every coefficient `∑' m, D_m ∏
binom(m_i, β_i) c_i^{m_i - β_i}` of the Taylor expansion `D(c + X)` is the sum of a summable family.
-/
theorem summable_shiftSeries_coeff {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} {J : Type*} {D : J → MvPowerSeries (Fin n) K}
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j)) (c : Fin n → K)
    (j : J) (β : Fin n →₀ ℕ) :
    Summable fun m : Fin n →₀ ℕ => MvPowerSeries.coeff m (D j) *
      ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i) := by
  sorry

/-- **Non-vacuity of `transfer_arithmetic` with `D₀ > 0`.** For every `C_∞`-like field `K` all
premises of `transfer_arithmetic` hold with a positive `D₀`. (The witness: one Carlitz module,
length one, `c = 1`, `𝔭` maximal, `h = 0`, `D₀ = 1`.) -/
theorem transfer_hyps_nonvacuous_arith (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] :
    ∃ (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))
      (_ : 𝔭.IsPrime) (h : ℕ) (_ : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) (D₀ : ℕ),
      0 < D₀ ∧ ∃ s : Finset F.FunIdx, s.card = D₀ ∧
        AlgebraicIndependent (RatFunc (F.L 𝔭))
          (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (arithEv c) 𝔭 j.1) :
            LaurentSeries (F.L 𝔭))) := by
  sorry

/-- **Non-vacuity of `transfer2_relative` with `d > 0`.** For every algebraically closed `C ⊇ k` in
`Type u` and every `n > 0`, all premises of `transfer2_relative` hold at once with `d = n`, `h = 0`
and `𝔭 = 0`. (The witness: Carlitz modules, lengths one, `𝒟` the nonzero linear forms with
coefficients in `k = 𝔽_q(θ)`.) -/
theorem transfer2_hyps_nonvacuous_rel (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] (n : ℕ) (hn : 0 < n) :
    ∃ (F : Family Fq C) (_ : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) C),
      (⊥ : Ideal (MvPowerSeries (Fin F.n) C)).IsPrime ∧
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧
        (∀ j, D j ∉ (⊥ : Ideal (MvPowerSeries (Fin F.n) C))) ∧ F.NumColHyp.{u, u} Fq D n := by
  sorry

/-- **Non-vacuity of `transfer2_arithmetic` with `d > 0`.** For every `C_∞`-like field `K` in `Type
u`, every `n > 0` and all centres `c ∈ K^n`, all premises of `transfer2_arithmetic` hold at once
with `d = n`, `h = 0` and `𝔭 = 0`. -/
theorem transfer2_hyps_nonvacuous_arith (K : Type u) [NormedField K]
    [Algebra (RatFunc Fq) K] [CinfField Fq K] (n : ℕ) (hn : 0 < n) (c : Fin n → K) :
    ∃ (F : Family Fq K) (hF : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) K),
      (⊥ : Ideal (MvPowerSeries (Fin F.n) K)).IsPrime ∧
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧
        (∀ j, shiftSeries (hF ▸ c) (D j) ∉ (⊥ : Ideal (MvPowerSeries (Fin F.n) K))) ∧
        F.NumColHyp.{u, u} Fq D n := by
  sorry

end UnifiedDrinfeldSchanuel
