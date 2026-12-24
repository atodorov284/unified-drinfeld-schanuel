module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodRel
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.ApproxLimit
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.BlockToolkit
public import UnifiedDrinfeldSchanuel.Carlitz.Cancellation.PeriodRows
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Combinations
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The cancellation matrix of [P, §5.2] (`α = 1`)

Rows: the target row (5.14), the period rows `(b, i)` (5.11) in block `0`, and the
exponential rows `(W, a, b, μ)` (5.12) in block `W`. Columns are Frobenius indices `r`.
The entries are given here in normalized form `a_n(x, r)` (the entry divided by
`θ^{q^n W r}`), as `BlockSystem` expects.

The analytic inputs enter as hypotheses: the canonical kernels normalize to `1` (`hK`,
from R1), the column multipliers converge (`hC`, from E2), and the approximants converge
(`hX`, from E3). Under them every normalized entry converges to the `q^r`-th power of
`limitVec` (`tendsto_normEntry`).
-/

namespace Carlitz

open Polynomial Filter Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F)

/-- The positive period degrees of the relation. -/
def Iplus : Finset ℕ := R.P.support.filter (0 < ·)

/-- Exponent vectors of total degree below `D`. -/
abbrev LowMono (D : ℕ) := {f : Fin R.t → Fin D // ∑ i, (f i : ℕ) < D}

/-- The monomial `y^a`. -/
def mono {D : ℕ} (a : R.LowMono D) (y : Fin R.t → KInf F) : KInf F := ∏ i, y i ^ (a.1 i : ℕ)

/-- Period rows `(b, i)`, `b ∈ I₊`, `1 ≤ i ≤ L`. -/
abbrev PRow (L : ℕ) := {b // b ∈ R.Iplus} × Fin L

/-- Exponential rows `(W, a, b, μ)`. -/
abbrev ERow (Γ : Finset ℕ) (D B T : ℕ) := {W // W ∈ Γ} × R.LowMono D × Fin (B + 1) × Fin (T + 1)

/-- All rows; `none` is the target row. -/
abbrev Row (L : ℕ) (Γ : Finset ℕ) (D B T : ℕ) := Option (R.PRow L) ⊕ R.ERow Γ D B T

variable {R}

/-- The block of a row: `0` for target and period rows, the weight `W` otherwise. -/
def rowBlock {L : ℕ} {Γ : Finset ℕ} {D B T : ℕ} : R.Row L Γ D B T → ℕ
  | Sum.inl _ => 0
  | Sum.inr y => y.1.1

variable (R)

/-- The column multiplier `C_r = θ^{-Λ_n} Q_r^D`, `Λ_n = D deg_T Q ∑_{1 ≤ j ≤ g} q^{n+j}`. -/
def colMul (D g n r : ℕ) : KInf F :=
  (u : KInf F) ^ (D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)) *
    Qtw (Qtot R.Q n g) r ^ D

/-- `P_b^{(r)}(X_r)`. -/
def pval (r n b : ℕ) : KInf F := R.evalTw r (R.approx r n) (R.P.coeff b)

/-- The relation term `u_b = P_b(x) H^b`. -/
def relTerm (b : ℕ) : KInf F := R.evalTw 0 R.x (R.P.coeff b) * H ^ b

/-- The normalized entry `a_n(x, r)`: the entry divided by `θ^{q^n W r}`. -/
def normEntry (L ν D g : ℕ) {Γ : Finset ℕ} {B T : ℕ} (n : ℕ) :
    R.Row L Γ D B T → ℕ → KInf F
  | Sum.inl none, r => R.colMul D g n r * ∑ b ∈ R.Iplus,
      R.pval r n b * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b ν)
  | Sum.inl (some (b, i)), r => R.colMul D g n r * R.pval r n b.1 * prefixPow n r ^ b.1 *
      periodCoeffMap r (X ^ (i.val + 1))
  | Sum.inr ⟨W, a, b, μ⟩, r => (u : KInf F) ^ (q F ^ n * (W.1 * r)) *
      polynomialMap (Kcan r n W.1) * R.mono a (R.approx r n) * prefixPow n r ^ (b : ℕ) *
      periodCoeffMap r (X ^ (μ : ℕ))

/-- The limits whose `q^r`-th powers are the normalized limits; `β = lc(Q)^{Dg}`. -/
def limitVec (L ν : ℕ) {Γ : Finset ℕ} {D B T : ℕ} (β : KInf F) :
    R.Row L Γ D B T → KInf F
  | Sum.inl none => β * ∑ b ∈ R.Iplus, R.relTerm b * polynomialMap (periodCoeff F b ν)
  | Sum.inl (some (b, i)) => β * R.relTerm b.1 * polynomialMap (X ^ (i.val + 1))
  | Sum.inr ⟨_, a, b, μ⟩ => R.mono a R.x * H ^ (b : ℕ) * polynomialMap (X ^ (μ : ℕ))

/-! ### Convergence of the normalized entries -/

theorem continuous_evalTw (r : ℕ) (p : MvPolynomial (Fin R.t) (A F)) :
    Continuous fun y : Fin R.t → KInf F => R.evalTw r y p := by
  have : (fun y : Fin R.t → KInf F => R.evalTw r y p) =
      fun y => MvPolynomial.eval y (p.map (twHom r)) := by
    funext y
    rw [evalTw, MvPolynomial.eval₂_eq_eval_map]
  rw [this]
  exact MvPolynomial.continuous_eval _

variable {R}

/-- The approximants converge to the twisted values (E3, as a hypothesis here). -/
def ApproxConv (R : KernelRel F) : Prop :=
  ∀ r i, Tendsto (fun n => R.approx r n i) atTop (𝓝 (R.x i ^ (q F ^ r)))

/-- E3 discharges `ApproxConv`. -/
theorem approxConv (R : KernelRel F) : ApproxConv R := fun r i =>
  e3_approximants_converge (R.N i) R.Q R.h₀ r

theorem tendsto_pval (hX : ApproxConv R) (r b : ℕ) :
    Tendsto (fun n => R.pval r n b) atTop (𝓝 (R.evalTw 0 R.x (R.P.coeff b) ^ (q F ^ r))) := by
  rw [← R.evalTw_pow]
  exact ((R.continuous_evalTw r _).tendsto _).comp (tendsto_pi_nhds.mpr (hX r))

theorem tendsto_mono (hX : ApproxConv R) {D : ℕ} (a : R.LowMono D) (r : ℕ) :
    Tendsto (fun n => R.mono a (R.approx r n)) atTop (𝓝 (R.mono a R.x ^ (q F ^ r))) := by
  have : R.mono a R.x ^ (q F ^ r) = ∏ i, (R.x i ^ (q F ^ r)) ^ (a.1 i : ℕ) := by
    rw [mono, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this]
  exact tendsto_finsetProd _ fun i _ => (hX r i).pow _

theorem periodCoeffMap_pow (r : ℕ) (P : A F) :
    periodCoeffMap r P = polynomialMap P ^ (q F ^ r) := periodCoeffMap_eq_pow r P

/-- Every normalized entry converges to the `q^r`-th power of its limit. -/
theorem tendsto_normEntry (L ν D g : ℕ) {Γ : Finset ℕ} {B T : ℕ} (β : KInf F)
    (hK : ∀ W ∈ Γ, ∀ r, Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (W * r)) *
      polynomialMap (Kcan r n W)) atTop (𝓝 1))
    (hC : ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r))))
    (hX : ApproxConv R) (x : R.Row L Γ D B T) (r : ℕ) :
    Tendsto (fun n => R.normEntry L ν D g n x r) atTop
      (𝓝 (R.limitVec L ν β x ^ (q F ^ r))) := by
  rcases x with (_ | ⟨b, i⟩) | ⟨W, a, b, μ⟩
  · have hlim : R.limitVec L ν β (Sum.inl none : R.Row L Γ D B T) ^ (q F ^ r) =
        β ^ (q F ^ r) * ∑ b ∈ R.Iplus, R.evalTw 0 R.x (R.P.coeff b) ^ (q F ^ r) *
          (H ^ (q F ^ r)) ^ b * polynomialMap (periodCoeff F b ν) ^ (q F ^ r) := by
      simp only [limitVec, relTerm]
      rw [mul_pow, ← tailFrobenius_apply r (∑ b ∈ R.Iplus, _), map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_mul, map_pow, tailFrobenius_apply]
    rw [hlim]
    show Tendsto (fun n => R.colMul D g n r * ∑ b ∈ R.Iplus,
      R.pval r n b * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b ν)) atTop _
    refine (hC r).mul (tendsto_finsetSum _ fun b _ => ?_)
    refine ((tendsto_pval hX r b).mul ((tendsto_prefixPow r).pow b)).mul ?_
    rw [periodCoeffMap_pow]
    exact tendsto_const_nhds
  · have hlim : R.limitVec L ν β (Sum.inl (some (b, i)) : R.Row L Γ D B T) ^ (q F ^ r) =
        β ^ (q F ^ r) * R.evalTw 0 R.x (R.P.coeff b.1) ^ (q F ^ r) *
          (H ^ (q F ^ r)) ^ b.1 * polynomialMap (X ^ (i.val + 1)) ^ (q F ^ r) := by
      simp only [limitVec, relTerm]
      ring
    rw [hlim]
    show Tendsto (fun n => R.colMul D g n r * R.pval r n b.1 * prefixPow n r ^ b.1 *
      periodCoeffMap r (X ^ (i.val + 1))) atTop _
    refine (((hC r).mul (tendsto_pval hX r b.1)).mul ((tendsto_prefixPow r).pow b.1)).mul ?_
    rw [periodCoeffMap_pow]
    exact tendsto_const_nhds
  · have hlim : R.limitVec L ν β (Sum.inr ⟨W, a, b, μ⟩ : R.Row L Γ D B T) ^ (q F ^ r) =
        1 * R.mono a R.x ^ (q F ^ r) * (H ^ (q F ^ r)) ^ (b : ℕ) *
          polynomialMap (X ^ (μ : ℕ)) ^ (q F ^ r) := by
      simp only [limitVec]
      ring
    rw [hlim]
    show Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (W.1 * r)) *
      polynomialMap (Kcan r n W.1) * R.mono a (R.approx r n) * prefixPow n r ^ (b : ℕ) *
      periodCoeffMap r (X ^ (μ : ℕ))) atTop _
    refine (((hK W.1 W.2 r).mul (tendsto_mono hX a r)).mul
      ((tendsto_prefixPow r).pow _)).mul ?_
    rw [periodCoeffMap_pow]
    exact tendsto_const_nhds

/-! ### Independence of the limits within each block -/

omit [Fintype F] in
/-- Multiplying an `F`-independent family by a nonzero constant keeps it independent. -/
theorem linearIndependent_mul_left {ι : Type*} {v : ι → KInf F} (hv : LinearIndependent F v)
    {β : KInf F} (hβ : β ≠ 0) : LinearIndependent F (fun i => β * v i) := by
  classical
  have hsmul (c : F) (y : KInf F) : c • y = algebraMap F (KInf F) c * y := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  apply hv s g _ i hi
  simp only [hsmul] at hg ⊢
  have : β * ∑ i ∈ s, algebraMap F (KInf F) (g i) * v i = 0 := by
    rw [Finset.mul_sum, ← hg]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (mul_eq_zero.mp this).resolve_left hβ

section

local instance periodMatrixFractionAlgebra : Algebra (k F) (KInf F) := fractionAlgebra

variable {L ν D B T : ℕ} {Γ : Finset ℕ}

/-- The rows of block `0` are the target and period rows. -/
def toPeriodRow (h0Γ : 0 ∉ Γ) : {x : R.Row L Γ D B T // rowBlock x = 0} → Option (R.PRow L)
  | ⟨Sum.inl o, _⟩ => o
  | ⟨Sum.inr y, h⟩ => (h0Γ (by simp only [rowBlock] at h; rw [← h]; exact y.1.2)).elim

theorem toPeriodRow_injective (h0Γ : 0 ∉ Γ) :
    Function.Injective (toPeriodRow (R := R) (L := L) (D := D) (B := B) (T := T) h0Γ) := by
  rintro ⟨(o | y), hx⟩ ⟨(o' | y'), hx'⟩ h
  · simp only [toPeriodRow] at h
    subst h
    rfl
  · exact (h0Γ (by simp only [rowBlock] at hx'; rw [← hx']; exact y'.1.2)).elim
  · exact (h0Γ (by simp only [rowBlock] at hx; rw [← hx]; exact y.1.2)).elim
  · exact (h0Γ (by simp only [rowBlock] at hx; rw [← hx]; exact y.1.2)).elim

/-- The rows of an exponential block `W` are its triples `(a, b, μ)`. -/
def toExpRow (W : ℕ) (_h0Γ : 0 ∉ Γ) (hW : W ≠ 0) :
    {x : R.Row L Γ D B T // rowBlock x = W} → R.LowMono D × Fin (B + 1) × Fin (T + 1)
  | ⟨Sum.inl _, h⟩ => absurd h.symm (by simpa [rowBlock] using hW)
  | ⟨Sum.inr ⟨_, a, b, μ⟩, _⟩ => (a, b, μ)

theorem toExpRow_injective (W : ℕ) (h0Γ : 0 ∉ Γ) (hW : W ≠ 0) :
    Function.Injective (toExpRow (R := R) (L := L) (D := D) (B := B) (T := T) W h0Γ hW) := by
  rintro ⟨(o | ⟨W₁, a, b, μ⟩), hx⟩ ⟨(o' | ⟨W₂, a', b', μ'⟩), hx'⟩ h
  · exact absurd hx.symm (by simpa [rowBlock] using hW)
  · exact absurd hx.symm (by simpa [rowBlock] using hW)
  · exact absurd hx'.symm (by simpa [rowBlock] using hW)
  · simp only [toExpRow, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hW₁ : W₁ = W₂ := Subtype.ext (by simp only [rowBlock] at hx hx'; omega)
    subst hW₁
    rfl

/-- Lemma 3.1's hypothesis for the matrix of [P, §5.2]: the limits are `F`-linearly
independent within every block. -/
theorem linearIndependent_block {β : KInf F} (hβ : β ≠ 0) (h0Γ : 0 ∉ Γ)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono y.1 R.x * H ^ (y.2.1 : ℕ) * polynomialMap (X ^ (y.2.2 : ℕ))))
    (β' : ℕ) :
    LinearIndependent F (fun x : {x : R.Row L Γ D B T // rowBlock x = β'} =>
      R.limitVec L ν β x.1) := by
  classical
  rcases Nat.eq_zero_or_pos β' with rfl | hβ'
  · obtain ⟨b, hb, hL⟩ := hsurv
    have hP := linearIndependent_periodPolynomialRows (F := F) L
      (fun b : {b // b ∈ R.Iplus} => R.relTerm b) hu (fun b => periodCoeff F b ν)
      ⟨⟨b, hb⟩, hL⟩
    have hP' := (linearIndependent_mul_left hP hβ).comp
      (toPeriodRow (R := R) (L := L) (Γ := Γ) (D := D) (B := B) (T := T) h0Γ)
      (toPeriodRow_injective h0Γ)
    convert hP' using 1
    funext ⟨x, hx⟩
    rcases x with (_ | ⟨b, i⟩) | y
    · simp only [toPeriodRow, Function.comp_apply, Option.casesOn'_none, limitVec,
        algebraMap_smul_eq]
      rw [← Finset.sum_coe_sort R.Iplus]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      ring
    · simp only [toPeriodRow, Function.comp_apply, Option.casesOn'_some, limitVec,
        algebraMap_smul_eq]
      ring
    · exact (h0Γ (by simp only [rowBlock] at hx; rw [← hx]; exact y.1.2)).elim
  · by_cases hΓ : β' ∈ Γ
    · have hE := hexp.comp
        (toExpRow (R := R) (L := L) (Γ := Γ) (D := D) (B := B) (T := T) β' h0Γ hβ'.ne')
        (toExpRow_injective β' h0Γ hβ'.ne')
      convert hE using 1
      funext ⟨x, hx⟩
      rcases x with o | ⟨W, a, b, μ⟩
      · exact absurd hx.symm (by simpa [rowBlock] using hβ'.ne')
      · simp [toExpRow, limitVec]
    · have : IsEmpty {x : R.Row L Γ D B T // rowBlock x = β'} := by
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        rcases x with o | y
        · exact absurd hx.symm (by simpa [rowBlock] using hβ'.ne')
        · exact hΓ (by simp only [rowBlock] at hx; rw [← hx]; exact y.1.2)
      exact linearIndependent_empty_type

end

/-! ### Lemma 3.1 for the matrix of [P, §5.2] -/

section Cancellation

attribute [local instance] periodMatrixFractionAlgebra

variable (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The number of rows, minus one. -/
def dim : ℕ := Fintype.card (R.Row L Γ D B T) - 1

theorem card_row : Fintype.card (R.Row L Γ D B T) = R.dim L D Γ B T + 1 := by
  have : 0 < Fintype.card (R.Row L Γ D B T) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl none⟩
  unfold dim
  omega

/-- The normalized cofactor vector of the target row. -/
def cof (n : ℕ) (r : Fin (R.dim L D Γ B T + 1)) : KInf F :=
  BlockSystem.coeffVec rowBlock (R.card_row L D Γ B T) id
    (fun n x r => R.normEntry L ν D g n x r) (Sum.inl none) n r

/-- The matrix entry `θ^{q^n W r} a_n(x, r)`. -/
def matEntry (n : ℕ) (x : R.Row L Γ D B T) (r : ℕ) : KInf F :=
  BlockSystem.entry rowBlock id (fun n x r => R.normEntry L ν D g n x r) n x r

/-- The cofactor vector annihilates every row other than the target row. -/
theorem sum_matEntry_mul_cof (x : R.Row L Γ D B T) (hx : x ≠ Sum.inl none) (n : ℕ) :
    ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n x r.val * R.cof L ν D g Γ B T n r = 0 :=
  BlockSystem.sum_entry_mul_coeffVec rowBlock (R.card_row L D Γ B T) id _ _ x hx n

variable {L ν D g Γ B T}

/-- Under the analytic inputs and the independence hypotheses, the target row pairs with
the cofactor vector to a nonzero limit, and the cofactors stay bounded ([P, (5.16)]). -/
theorem cancellation {β : KInf F} (hβ : β ≠ 0) (h0Γ : 0 ∉ Γ)
    (hu : LinearIndependent (k F) (fun b : {b // b ∈ R.Iplus} => R.relTerm b))
    (hsurv : ∃ b ∈ R.Iplus, L < (periodCoeff F b ν).natDegree)
    (hexp : LinearIndependent F (fun y : R.LowMono D × Fin (B + 1) × Fin (T + 1) =>
      R.mono y.1 R.x * H ^ (y.2.1 : ℕ) * polynomialMap (X ^ (y.2.2 : ℕ))))
    (hK : ∀ W ∈ Γ, ∀ r, Tendsto (fun n => (u : KInf F) ^ (q F ^ n * (W * r)) *
      polynomialMap (Kcan r n W)) atTop (𝓝 1))
    (hC : ∀ r, Tendsto (fun n => R.colMul D g n r) atTop (𝓝 (β ^ (q F ^ r))))
    (hX : ApproxConv R) :
    (∃ c : KInf F, c ≠ 0 ∧ Tendsto (fun n => ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n (Sum.inl none) r.val * R.cof L ν D g Γ B T n r) atTop (𝓝 c)) ∧
    ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, w (R.cof L ν D g Γ B T n r) ≤ WithZero.exp C := by
  have ha := tendsto_normEntry (R := R) (Γ := Γ) (B := B) (T := T) L ν D g β hK hC hX
  refine ⟨BlockSystem.exists_target_limit rowBlock (R.card_row L D Γ B T) id strictMono_id
    _ (R.limitVec L ν β) ha (Sum.inl none)
    (linearIndependent_block (R := R) hβ h0Γ hu hsurv hexp), fun r => ?_⟩
  exact BlockSystem.coeffVec_bounded rowBlock (R.card_row L D Γ B T) id strictMono_id _
    (R.limitVec L ν β) ha (Sum.inl none) r

end Cancellation

end KernelRel

end

end Carlitz
