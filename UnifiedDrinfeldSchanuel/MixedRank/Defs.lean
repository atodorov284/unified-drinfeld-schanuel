module

public import Mathlib
public import UnifiedDrinfeldSchanuel.Carlitz.Skew.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Theorem B: definitions

Frozen definitions for the Phase B goal (`goals/carlitz-ax-schanuel-phase-b/README.md`).
Blocks of ranks `r`, the Carlitz factorials `D_{r,a}` for `q_r = q^r`, coefficient
hyperderivatives `∂^{[j]}`, the exponentials `E_{r,j}`, and the block graph.
-/

namespace CarlitzAxSchanuelB

open Polynomial CarlitzAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `q_r = q^r`, where `q = |Fq|`. -/
def qRank (r : ℕ) : ℕ := Fintype.card Fq ^ r

/-- `D_{r,a} = ∏_{i<a} (θ^{q_r^a} - θ^{q_r^i})`, the Carlitz factorial for `q_r = q^r`,
as a polynomial over `Fq` (its coefficients lie in the prime field). -/
noncomputable def Drank (r : ℕ) : ℕ → Polynomial Fq
  | 0 => 1
  | a + 1 => (X ^ (qRank (Fq := Fq) r ^ (a + 1)) - X) * (Drank r a) ^ qRank (Fq := Fq) r

/-- `D_{r,a}` as a rational function over `Fq(θ)`. -/
noncomputable def DrankRat (r a : ℕ) : RatFunc Fq :=
  algebraMap (Polynomial Fq) (RatFunc Fq) (Drank (Fq := Fq) r a)

/-- The Taylor substitution `θ ↦ θ + Z` on polynomials, as a ring map into `RatFunc Fq⟦Z⟧`. -/
noncomputable def taylorPoly : Polynomial Fq →+* PowerSeries (RatFunc Fq) :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
    (PowerSeries.C (RatFunc.X) + PowerSeries.X)

@[simp] theorem taylorPoly_apply (P : Polynomial Fq) :
    taylorPoly (Fq := Fq) P =
      Polynomial.eval₂ (PowerSeries.C.comp (algebraMap Fq (RatFunc Fq)))
        (PowerSeries.C (RatFunc.X) + PowerSeries.X) P := rfl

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

/-- The one-variable exponential series `E_{r,j}(X)`. -/
noncomputable def expRankSeries (r j : ℕ) : PowerSeries (RatFunc Fq) :=
  PowerSeries.mk (expRankCoeff (Fq := Fq) r j)

/-- The skew-series operator of `E_{r,j}` over any coefficient field `C ⊇ k`. -/
noncomputable def expRankOp (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (p r j : ℕ) :
    SkewSeries C p :=
  ⟨fun t => algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (p ^ t))⟩

/-- Data of finitely many blocks: positive distinct ranks `r`, tuple widths `n_r`, and maximal
derivative orders `J_r`. -/
structure Blocks where
  num : ℕ
  num_pos : 0 < num
  rank : Fin num → ℕ
  rank_pos : ∀ i, 0 < rank i
  rank_injective : Function.Injective rank
  width : Fin num → ℕ
  order : Fin num → ℕ

namespace Blocks

variable (B : Blocks)

/-- Input coordinates: `(i, ν)` for block `i` and `ν < n_i`. -/
abbrev InputIdx : Type := Σ i : Fin B.num, Fin (B.width i)

/-- Output coordinates: `(i, j, ν)` with `j ≤ J_i`. -/
abbrev OutputIdx : Type := Σ i : Fin B.num, Fin (B.order i + 1) × Fin (B.width i)

/-- Total number of input coordinates. -/
def totalInputs : ℕ := ∑ i : Fin B.num, B.width i

/-- Total number of output coordinates. -/
def totalOutputs : ℕ := ∑ i : Fin B.num, (B.order i + 1) * B.width i

/-- Weight `w_i = J_i + 1` of block `i`. -/
def weight (i : Fin B.num) : ℕ := B.order i + 1

theorem card_inputIdx : Fintype.card (InputIdx B) = B.totalInputs := by
  simp [InputIdx, totalInputs, Fintype.card_sigma]

theorem card_outputIdx : Fintype.card (OutputIdx B) = B.totalOutputs := by
  simp [OutputIdx, totalOutputs, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_mul, mul_comm]

/-- A fixed equivalence between input coordinates and `Fin (totalInputs B)`. -/
noncomputable def inputEquiv : InputIdx B ≃ Fin B.totalInputs :=
  Fintype.equivFinOfCardEq B.card_inputIdx

/-- A fixed equivalence between output coordinates and `Fin (totalOutputs B)`. -/
noncomputable def outputEquiv : OutputIdx B ≃ Fin B.totalOutputs :=
  Fintype.equivFinOfCardEq B.card_outputIdx

end Blocks

/-- The subfield `k_r = F_{q^r}(θ)` of any field `L ⊇ k`, realized as the subfield generated
by the image of `k = F_q(θ)` and the roots of `X^{q^r} - X`. -/
noncomputable def kBlock (L : Type*) [Field L] [Algebra (RatFunc Fq) L] (r : ℕ) : Subfield L :=
  Subfield.closure (Set.range (algebraMap (RatFunc Fq) L) ∪
    {y : L | y ^ (qRank (Fq := Fq) r) = y})

/-- A single variable's `E_{r,j}` series in the multivariate power series ring. -/
noncomputable def expXRank (C : Type*) [Field C] [Algebra (RatFunc Fq) C] {N : ℕ}
    (v : Fin N) (r j : ℕ) : MvPowerSeries (Fin N) C := fun m =>
  if m = Finsupp.single v (m v) then
    algebraMap (RatFunc Fq) C (expRankCoeff (Fq := Fq) r j (m v))
  else 0

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The input coordinate in `S = C⟦X⟧/𝔭` attached to `a : InputIdx B`. -/
noncomputable def xBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    (a : Blocks.InputIdx B) : MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭 (MvPowerSeries.X (B.inputEquiv a))

/-- The output coordinate in `S = C⟦X⟧/𝔭` attached to `o = (i, j, ν)`. -/
noncomputable def outputBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    (o : Blocks.OutputIdx B) : MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭 :=
  Ideal.Quotient.mk 𝔭
    (expXRank (Fq := Fq) C (B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B)) (B.rank o.1) o.2.1)

/-- The block graph in `Frac(S)`. -/
noncomputable def graphBlock (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    [𝔭.IsPrime] :
    (Blocks.InputIdx B ⊕ Blocks.OutputIdx B) →
      FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  | Sum.inl a => algebraMap _ _ (xBlock B 𝔭 a)
  | Sum.inr o => algebraMap _ _ (outputBlock (Fq := Fq) B 𝔭 o)

/-- The operator matrix of all outputs `E_{r,j}(u_{i,ν})` against all inputs. -/
noncomputable def blockOp (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (p : ℕ) :
    Matrix (Fin B.totalOutputs) (Fin B.totalInputs) (SkewSeries C p) :=
  Matrix.of fun row col =>
    let o := (B.outputEquiv).symm row
    if col = B.inputEquiv (⟨o.1, o.2.2⟩ : Blocks.InputIdx B) then
      expRankOp (Fq := Fq) C p (B.rank o.1) o.2.1
    else 0

/-- The exceptional rows: nonzero rows supported in one block with coefficients in `k_r`. -/
def blockRows (B : Blocks) (C : Type*) [Field C] [Algebra (RatFunc Fq) C] :
    Set (Fin B.totalInputs → C) :=
  { c | c ≠ 0 ∧ ∃ i : Fin B.num, ∀ a : Blocks.InputIdx B,
      (a.1 ≠ i → c (B.inputEquiv a) = 0) ∧
      (a.1 = i → c (B.inputEquiv a) ∈ kBlock (Fq := Fq) C (B.rank i)) }

/-- The rank `ρ_i` of block `i`: the dimension over `k_{r_i}` of the span of its inputs. -/
noncomputable def blockRank (B : Blocks) (𝔭 : Ideal (MvPowerSeries (Fin B.totalInputs) C))
    [𝔭.IsPrime] (i : Fin B.num) : ℕ := by
  classical
  let L := FractionRing (MvPowerSeries (Fin B.totalInputs) C ⧸ 𝔭)
  let k := kBlock (Fq := Fq) L (B.rank i)
  let v : Fin (B.width i) → L := fun ν => graphBlock (Fq := Fq) B 𝔭 (Sum.inl ⟨i, ν⟩)
  let S : Submodule k L := Submodule.span k (Set.range v)
  haveI : Module.Finite k S := Module.Finite.span_of_finite k (Set.finite_range v)
  exact Module.finrank k S

end CarlitzAxSchanuelB
