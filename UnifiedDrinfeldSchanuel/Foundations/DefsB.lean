module

public import UnifiedDrinfeldSchanuel.Foundations.Setup
public import UnifiedDrinfeldSchanuel.Denis.MultiRank

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Definitions for the Phase B statements (`thm:main`(b), `cor:carlitz`)

The definitions used by the frozen statements of `StatementB.lean`, split off so that proofs can
import them without importing the sorried statement file. The formalization choices are
documented in `StatementB.lean`.
-/

namespace DenisAxSchanuel

open Family
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `C^{(r)}` over an arbitrary field `C ⊇ k` (no norm): the module `φ_T(Z) = θ Z + Z^{q^r}`.
Same data as `carlitzRankData`; `carlitzRankData_eq_F` is `rfl`. (If the owner generalizes the
typeclass of `carlitzRankData` from `NormedField` to `Field`, this definition can be removed.) -/
noncomputable def carlitzRankDataF {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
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
    · have : j ≠ 1 := by omega
      simp [this]

omit [Fintype Fq] in
theorem carlitzRankData_eq_F {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (r : ℕ) (hr : 0 < r) :
    (carlitzRankData (Fq := Fq) (K := K) r hr) = carlitzRankDataF r hr := rfl

/-- `k_r = 𝔽_{q^r}(θ) ⊆ L`: the subfield generated over `k` by the `x` with `x^{q^r} = x`. -/
noncomputable def carlitzKr (Fq : Type*) [Field Fq] [Fintype Fq] (L : Type*) [Field L]
    [Algebra (RatFunc Fq) L] (ρ : ℕ) : IntermediateField (RatFunc Fq) L :=
  IntermediateField.adjoin (RatFunc Fq) {x : L | x ^ (Fintype.card Fq ^ ρ) = x}

/-- `Δ = ∑_r ∑_{j ≥ 1} dim_{k_r} Span_{k_r} {ξ_i : r_i = r, l_i ≥ j}` of `thm:main`(b). -/
noncomputable def carlitzDelta {L : Type*} [Field L] [Algebra (RatFunc Fq) L] {n : ℕ}
    (r l : Fin n → ℕ) (ξ : Fin n → L) : ℕ :=
  ∑ ρ ∈ Finset.univ.image r, ∑ j ∈ Finset.Icc 1 (Finset.univ.sup l),
    Module.finrank (carlitzKr Fq L ρ)
      (Submodule.span (carlitzKr Fq L ρ) {x : L | ∃ i, r i = ρ ∧ j ≤ l i ∧ x = ξ i})

/-- The coefficient sequence of `e_r^{[a]}(Z) = ∑_m (∂^{[a]} D_{r,m}^{-1}) Z^{q^{rm}}`, read as an
additive series of base `Q = q^r` (the coefficient of `Z^{Q^m}`). -/
noncomputable def carlitzRankHyperCoeff (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (r a : ℕ) : ℕ → C := fun m =>
  algebraMap (RatFunc Fq) C
    (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) r a (CarlitzAxSchanuelB.qRank (Fq := Fq) r ^ m))

namespace Family

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- `e_{r_i}^{[a]}(ξ_i) ∈ L` (the additive series of `carlitzRankHyperCoeff` evaluated at
`ξ_i = c_i + x_i` by `addVal`). -/
noncomputable def hyperObs (r : Fin F.n → ℕ) (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) (a : ℕ) : F.L 𝔭 :=
  F.addVal ev 𝔭 (Fintype.card Fq ^ r i) (carlitzRankHyperCoeff (Fq := Fq) C (r i) a) i

end Family

end DenisAxSchanuel
