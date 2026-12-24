module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodMatrix

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The cancellation matrix of [P, §4.3] (Theorem 1.1, `α = 1`)

Rows are the triples `(W, a, μ)` with `W ∈ Γ` (in practice `Γ*_g = {W ∈ Γ_g : W ≤ W*}`),
`|a| < D` and `μ ≤ T`; columns are Frobenius indices `r`. With `α = 1` and `K = k` the basis
`η` of [P, (4.4)] is `θ^μ`, `μ ≤ T`, which absorbs the twisted `U`-values of the expansion
(`twEval r U = U(θ)^{q^r}`). The entries are given in normalized form, the entry
`K_{W,r}(n) X_a^{q^r} θ^{μ q^r}` divided by `θ^{q^n W r}`, as `BlockSystem` expects; block `W`
holds the rows of weight `W`.

The target row is any row `y₀` (the paper deletes `(W*, a₀)`): Lemma 3.1 holds for every
choice of the deleted row (`t11_cancellation`). The analytic inputs are the hypotheses `hK`
(R1) and `hX` (E3, `approxConv`), and the block independence is the hypothesis `hmon`: the elements `x^a θ^μ`
are independent over `F` (from the independence of the `x^a`, `|a| < D`, over `k`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F) (Γ : Finset ℕ) (D T : ℕ)

/-- The rows `(W, a, μ)` of the matrix (4.4). -/
abbrev T11Row := {W // W ∈ Γ} × R.LowMono D × Fin (T + 1)

/-- The block of a row is its weight. -/
def t11Block (y : R.T11Row Γ D T) : ℕ := y.1.1

/-- The normalized entry `θ^{-q^n W r} K_{W,r}(n) X_a^{q^r} θ^{μ q^r}`. -/
def t11Norm (n : ℕ) (y : R.T11Row Γ D T) (r : ℕ) : KInf F :=
  (u : KInf F) ^ (q F ^ n * (y.1.1 * r)) * polynomialMap (Kcan r n y.1.1) *
    R.mono y.2.1 (R.approx r n) * periodCoeffMap r (X ^ (y.2.2 : ℕ))

/-- The limits: `x^a θ^μ` for the row `(W, a, μ)`. -/
def t11Limit (y : R.T11Row Γ D T) : KInf F := R.mono y.2.1 R.x * polynomialMap (X ^ (y.2.2 : ℕ))

variable {R Γ D T}

theorem tendsto_t11Norm
    (hK : ∀ W ∈ Γ, ∀ r, Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (W * r)) *
      polynomialMap (Kcan r n W)) atTop (𝓝 1))
    (hX : ApproxConv R) (y : R.T11Row Γ D T) (r : ℕ) :
    Tendsto (fun n => R.t11Norm Γ D T n y r) atTop (𝓝 (R.t11Limit Γ D T y ^ (q F ^ r))) := by
  have h := ((hK y.1.1 y.1.2 r).mul (tendsto_mono hX y.2.1 r)).mul
    (tendsto_const_nhds (x := polynomialMap (X ^ (y.2.2 : ℕ)) ^ (q F ^ r)))
  rw [one_mul, ← mul_pow] at h
  simp only [t11Norm, t11Limit, periodCoeffMap_pow]
  exact h

/-- Within a block the limits are the independent monomials `x^a`. -/
theorem linearIndependent_t11Block
    (hmon : LinearIndependent F (fun a : R.LowMono D × Fin (T + 1) =>
      R.mono a.1 R.x * polynomialMap (X ^ (a.2 : ℕ)))) (β : ℕ) :
    LinearIndependent F (fun y : {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} =>
      R.t11Limit Γ D T y.1) := by
  classical
  by_cases hβ : β ∈ Γ
  · let φ : {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} → R.LowMono D × Fin (T + 1) :=
      fun y => y.1.2
    have hφ : Function.Injective φ := by
      rintro ⟨⟨⟨W, hW⟩, a⟩, hy⟩ ⟨⟨⟨W', hW'⟩, a'⟩, hy'⟩ h
      simp only [t11Block] at hy hy'
      subst hy hy'
      simp only [φ] at h
      subst h
      rfl
    exact hmon.comp φ hφ
  · have : IsEmpty {y : R.T11Row Γ D T // R.t11Block Γ D T y = β} :=
      ⟨fun ⟨y, hy⟩ => hβ (by simp only [t11Block] at hy; rw [← hy]; exact y.1.2)⟩
    exact linearIndependent_empty_type

/-! ### Lemma 3.1 for the matrix (4.4) -/

variable (R Γ D T)

/-- The number of rows, minus one. -/
def t11Dim : ℕ := Fintype.card (R.T11Row Γ D T) - 1

variable {R Γ D T}

theorem card_t11Row (y₀ : R.T11Row Γ D T) :
    Fintype.card (R.T11Row Γ D T) = R.t11Dim Γ D T + 1 := by
  have : 0 < Fintype.card (R.T11Row Γ D T) := Fintype.card_pos_iff.mpr ⟨y₀⟩
  unfold t11Dim
  omega

variable (y₀ : R.T11Row Γ D T)

/-- The normalized cofactor vector of the deleted row `y₀`. -/
def t11Cof (n : ℕ) (r : Fin (R.t11Dim Γ D T + 1)) : KInf F :=
  BlockSystem.coeffVec (R.t11Block Γ D T) (card_t11Row y₀) id
    (fun n y r => R.t11Norm Γ D T n y r) y₀ n r

/-- The matrix entry `K_{W,r}(n) X_a^{q^r}` (up to `θ^{q^n W r} θ^{-q^n W r} = 1`). -/
def t11Entry (n : ℕ) (y : R.T11Row Γ D T) (r : ℕ) : KInf F :=
  BlockSystem.entry (R.t11Block Γ D T) id (fun n y r => R.t11Norm Γ D T n y r) n y r

/-- The cofactor vector annihilates every retained row. -/
theorem sum_t11Entry_mul_cof (y : R.T11Row Γ D T) (hy : y ≠ y₀) (n : ℕ) :
    ∑ r : Fin (R.t11Dim Γ D T + 1), R.t11Entry n y r.val * t11Cof y₀ n r = 0 :=
  BlockSystem.sum_entry_mul_coeffVec (R.t11Block Γ D T) (card_t11Row y₀) id _ y₀ y hy n

/-- **[P, (4.8)] and boundedness of the cofactors.** -/
theorem t11_cancellation
    (hK : ∀ W ∈ Γ, ∀ r, Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (W * r)) *
      polynomialMap (Kcan r n W)) atTop (𝓝 1))
    (hX : ApproxConv R) (hmon : LinearIndependent F (fun a : R.LowMono D × Fin (T + 1) =>
      R.mono a.1 R.x * polynomialMap (X ^ (a.2 : ℕ)))) :
    (∃ c : KInf F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.t11Dim Γ D T + 1),
      R.t11Entry n y₀ r.val * t11Cof y₀ n r) atTop (𝓝 c)) ∧
    ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, w (t11Cof y₀ n r) ≤ WithZero.exp C := by
  have ha := tendsto_t11Norm (R := R) (Γ := Γ) (D := D) (T := T) hK hX
  refine ⟨BlockSystem.exists_target_limit (R.t11Block Γ D T) (card_t11Row y₀) id strictMono_id
    _ (R.t11Limit Γ D T) ha y₀ (linearIndependent_t11Block hmon), fun r => ?_⟩
  exact BlockSystem.coeffVec_bounded (R.t11Block Γ D T) (card_t11Row y₀) id strictMono_id _
    (R.t11Limit Γ D T) ha y₀ r

end KernelRel

end

end Carlitz
