module

public import UnifiedDrinfeldSchanuel.Foundations.Setup

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Definitions for the second assertion of Theorem `thm:transfer`

The definitions used by the frozen statements of `StatementA2.lean` (`theoremA2_arithmetic`,
`theoremA2_relative`), split off so that proofs can import them without importing the sorried
statement file. The formalization choices are documented in `StatementA2.lean`.
-/

namespace DenisAxSchanuel

open Family
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `ι` extended by `0` to the whole ground field `C`: on the algebraic elements it is the
embedding `ι : k̄_C → M`, elsewhere `0`. -/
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

/-- The value `D(u)` of a series with algebraic coefficients at a point `u ∈ M^n`
(`∑' m, ι(D_m) u^m`, an unconditional sum). -/
noncomputable def evalEntire {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) {n : ℕ}
    (D : MvPowerSeries (Fin n) C) (u : Fin n → M) : M :=
  ∑' m : Fin n →₀ ℕ, algEmb ι (MvPowerSeries.coeff m D) * ∏ i, u i ^ (m i)

/-- `D` is entire with algebraic coefficients: for every `C_∞`-like `M` and every embedding `ι`
the transported series is restricted of every radius `r > 0`. -/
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

/-- The Taylor expansion `D(c + X)` of a series `D` at the centre `c`, in setting (N):
the coefficient of `X^β` is `∑' m, D_m ∏_i binom(m_i, β_i) c_i^{m_i - β_i}`. -/
noncomputable def shiftSeries {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K)
    (D : MvPowerSeries (Fin n) K) : MvPowerSeries (Fin n) K :=
  fun β => ∑' m : Fin n →₀ ℕ,
    MvPowerSeries.coeff m D * ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i)

namespace Family

variable {C : Type v} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- The numerical functional columns `𝒢_{φ_i,l_i}(u_i)` at a point `u ∈ M^n`, coefficients
transported along `ι`: entry `(i, a, j)` has `t^b`-coefficient
`binom(b+a, a) · (∑' m, ι(funCoeff_{b+a, m}) u_i^{Q₀^m})^{Q₀^{j+1}}` (compare `funCol`). -/
noncomputable def numCol {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (u : Fin F.n → M) : F.FunIdx → PowerSeries M
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b => ((b + a.1).choose a.1 : M) *
      addConst (F.φ i).Q0 (fun m => algEmb ι ((F.φ i).funCoeff (b + a.1) m)) (u i) ^
        ((F.φ i).Q0 ^ (j.1 + 1))

/-- The numerical hypothesis of the second assertion of `thm:transfer`: at every point `u` of
every `C_∞`-like `M` (and every embedding `ι` of `k̄_C`) where all `D j` are nonzero, `d` entries
of `𝒢(u)` are algebraically independent over `M(t)` inside `M((t))`. -/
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

end DenisAxSchanuel
