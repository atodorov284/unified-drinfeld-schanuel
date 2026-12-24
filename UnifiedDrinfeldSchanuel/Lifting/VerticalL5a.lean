module

public import UnifiedDrinfeldSchanuel.Lifting.Chain
public import UnifiedDrinfeldSchanuel.Lifting.GenericNoether
public import UnifiedDrinfeldSchanuel.Varieties.DegreeFacts
public import TauCeti.RingTheory.KrullDimension.Equidimensional
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.RingTheory.Ideal.GoingDown
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Ideal.MinimalPrime.TensorProduct
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Vertical relations, contraction and control (owner task S1b; worker tasks L5–L7, L9)

Preprint `body.tex`, §`sec:lifting`: Lemma `lem:vertical`, Lemma `lem:contract`,
Lemma `lem:control`, proof of Theorem `thm:lifting`.

Polynomials in `(x, t, z, Z)` use the same coordinates as `FrobSystem.NN` (the `Y`-block is
renamed `Z`). `powY J P` substitutes `Z ↦ Y^{[J]}`. The "vertical data" `(J, H, P_j)` of
`lem:vertical` is packaged in `IsVerticalData`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

namespace FrobSystem

variable (S : FrobSystem 𝔽)

/-- `P(x,t,z,Z) ↦ P(x,t,z,Y^{[J]})`. -/
noncomputable def powY (J : ℕ) : MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.NN) 𝔽 :=
  aeval fun i => if (i : ℕ) < S.m + (S.h + 1) then MvPolynomial.X i else MvPolynomial.X i ^ J

/-- The polynomials in `(x, t, z)` only (no `Z`-variables). -/
def IsBase (f : MvPolynomial (Fin S.NN) 𝔽) : Prop :=
  ∀ μ ∈ f.support, ∀ k : Fin S.D, μ (S.iY k) = 0

end FrobSystem

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

/-- The conclusions of `lem:vertical` for one `ℓ`: `J` a power of `p`, `H`, polynomials
`P_1..P_n` such that (a) `P_j(x,t,z,Y^{[J]}) ∈ I(W)`; (b) the `P_j` form a basis over
`𝖥 = 𝔽(V)(t,z)` of the space `𝒥_{J,H}` (independence: no combination with base coefficients
not all in `I(V × 𝔸^d)` lies in `I(V × 𝔸^d)[Z]`; spanning: every `P` of `Z`-degree `≤ H` with
`P(Y^{[J]}) ∈ I(W)` satisfies `φP - ∑ c_j P_j ∈ I(V × 𝔸^d)[Z]` for some base `φ ∉ I(V×𝔸^d)`);
(c) some `c × c` minor (`c = D - μ`) of `(∂P_j/∂Z_i)(x,t,z,Y^{[J]})` is not in `I(W)`.
`IVA` is the ideal of `V × 𝔸^d` in `𝔽[x,t,z,Z]` (polynomials whose `Z`-coefficients vanish
on `V × 𝔸^d`), passed explicitly. -/
structure IsVerticalData (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (W : Set (Fin S.NN → M))
    (μ J H : ℕ) (n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) : Prop where
  powJ : ∃ k, J = ringChar 𝔽 ^ k
  vanish : ∀ j, S.powY J (P j) ∈ vanishingIdeal 𝔽 W
  degZ : ∀ j, ∀ μ' ∈ (P j).support, ∑ k : Fin S.D, μ' (S.iY k) ≤ H
  indep : ∀ c : Fin n → MvPolynomial (Fin S.NN) 𝔽, (∀ j, S.IsBase (c j)) →
    (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (∑ j, c j * P j) = 0) →
      ∀ j, ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (c j) = 0
  span : ∀ Q : MvPolynomial (Fin S.NN) 𝔽,
    (∀ μ' ∈ Q.support, ∑ k : Fin S.D, μ' (S.iY k) ≤ H) → S.powY J Q ∈ vanishingIdeal 𝔽 W →
    ∃ (φ : MvPolynomial (Fin S.NN) 𝔽) (c : Fin n → MvPolynomial (Fin S.NN) 𝔽),
      S.IsBase φ ∧ (∀ j, S.IsBase (c j)) ∧
      (∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w φ ≠ 0) ∧
      ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (φ * Q - ∑ j, c j * P j) = 0
  minor : ∃ (rows : Fin (S.D - μ) ↪ Fin n) (cols : Fin (S.D - μ) ↪ Fin S.D),
    S.powY J (Matrix.det (fun a b => pderiv (S.iY (cols b)) (P (rows a)))) ∉ vanishingIdeal 𝔽 W

/-- The fields of `IsVerticalData` other than the minor (owner split of L5). -/
structure IsVerticalCore (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (W : Set (Fin S.NN → M))
    (J H : ℕ) (n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) : Prop where
  powJ : ∃ k, J = ringChar 𝔽 ^ k
  vanish : ∀ j, S.powY J (P j) ∈ vanishingIdeal 𝔽 W
  degZ : ∀ j, ∀ μ' ∈ (P j).support, ∑ k : Fin S.D, μ' (S.iY k) ≤ H
  indep : ∀ c : Fin n → MvPolynomial (Fin S.NN) 𝔽, (∀ j, S.IsBase (c j)) →
    (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (∑ j, c j * P j) = 0) →
      ∀ j, ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (c j) = 0
  span : ∀ Q : MvPolynomial (Fin S.NN) 𝔽,
    (∀ μ' ∈ Q.support, ∑ k : Fin S.D, μ' (S.iY k) ≤ H) → S.powY J Q ∈ vanishingIdeal 𝔽 W →
    ∃ (φ : MvPolynomial (Fin S.NN) 𝔽) (c : Fin n → MvPolynomial (Fin S.NN) 𝔽),
      S.IsBase φ ∧ (∀ j, S.IsBase (c j)) ∧
      (∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w φ ≠ 0) ∧
      ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (φ * Q - ∑ j, c j * P j) = 0

/-- `(x, t, z, Gk) ∈ 𝒦^{m+d+D}` for a point `x ∈ M^m`. -/
noncomputable def frobPointKM (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (Gk : Fin S.D → GaussCompletion M (S.h + 1)) : Fin S.NN → GaussCompletion M (S.h + 1) :=
  Fin.append (Fin.append (fun i => gaussC M (S.h + 1) (x i)) (gaussVar M (S.h + 1))) Gk

variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-- L5-a bookkeeping: a sequence eventually bounded by `(ℓ^Cv + ℓ^Cw + 2)^K` is polynomially
bounded (free ultrafilter, so eventually `2 ≤ ℓ`). -/
theorem l5a_polyBounded_of_le (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    (f : ℕ → ℕ) (Cv Cw K : ℕ)
    (hf : ∀ᶠ ℓ in (𝒰 : Filter ℕ), f ℓ ≤ (ℓ ^ Cv + ℓ ^ Cw + 2) ^ K) :
    PolyBounded 𝒰 f := by
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  refine ⟨(Cv + Cw + 4) * K, ?_⟩
  filter_upwards [hf, hge] with ℓ hfℓ hℓ
  have h1 : ℓ ^ Cv ≤ ℓ ^ (Cv + Cw + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : ℓ ^ Cw ≤ ℓ ^ (Cv + Cw + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ≤ ℓ ^ (Cv + Cw + 2) := le_trans hℓ (Nat.le_self_pow (by omega) ℓ)
  have h4 : ℓ ^ (Cv + Cw + 4) = ℓ ^ (Cv + Cw + 2) * ℓ ^ 2 := by ring
  have h5 : 4 ≤ ℓ ^ 2 := by nlinarith
  have h7 := Nat.mul_le_mul_left (ℓ ^ (Cv + Cw + 2)) h5
  have h6 : ℓ ^ Cv + ℓ ^ Cw + 2 ≤ ℓ ^ (Cv + Cw + 4) := by
    rw [h4]
    nlinarith [h7]
  calc f ℓ ≤ (ℓ ^ Cv + ℓ ^ Cw + 2) ^ K := hfℓ
    _ ≤ (ℓ ^ (Cv + Cw + 4)) ^ K := Nat.pow_le_pow_left h6 K
    _ = ℓ ^ ((Cv + Cw + 4) * K) := (pow_mul ℓ _ _).symm

/-- L5-a1 (definition). `Rel` for `Q` over `V`, with the fixed equations `F` of `W`, the power `J`
and the multiplier degree bound `Bd`: for some base `φ` not vanishing on `V`, `φ · Q(x,t,z,Y^{[J]})`
is, at every point over `V`, an `𝔽`-combination of the `F i` with multipliers of total degree
`≤ Bd` (paper `lem:vertical`, paragraph 3, the relation (EN) after clearing denominators). -/
def l5a1_Rel (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {r : ℕ}
    (F : Fin r → MvPolynomial (Fin S.NN) 𝔽) (J Bd : ℕ) (Q : MvPolynomial (Fin S.NN) 𝔽) : Prop :=
  ∃ φ : MvPolynomial (Fin S.NN) 𝔽, S.IsBase φ ∧
    (∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w φ ≠ 0) ∧
    ∃ g : Fin r → MvPolynomial (Fin S.NN) 𝔽,
      (∀ i, ∀ μ' ∈ (g i).support, ∑ k : Fin S.D, μ' (S.iY k) ≤ Bd) ∧
      ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
        aeval w (φ * S.powY J Q) = ∑ i, aeval w (g i) * aeval w (F i)

/-- L5-a1 (definition): the independence field of `IsVerticalCore` (base-linear independence of
`P` over the coordinate ring of `V × 𝔸^{h+1}`). -/
def l5a1_Indep (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) : Prop :=
  ∀ c : Fin n → MvPolynomial (Fin S.NN) 𝔽, (∀ j, S.IsBase (c j)) →
    (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (∑ j, c j * P j) = 0) →
      ∀ j, ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (c j) = 0

/-- L5-a1 (definition): the spanning field of `IsVerticalCore`. -/
def l5a1_Span (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (W : Set (Fin S.NN → M)) (J H : ℕ) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) : Prop :=
  ∀ Q : MvPolynomial (Fin S.NN) 𝔽,
    (∀ μ' ∈ Q.support, ∑ k : Fin S.D, μ' (S.iY k) ≤ H) → S.powY J Q ∈ vanishingIdeal 𝔽 W →
    ∃ (φ : MvPolynomial (Fin S.NN) 𝔽) (c : Fin n → MvPolynomial (Fin S.NN) 𝔽),
      S.IsBase φ ∧ (∀ j, S.IsBase (c j)) ∧
      (∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w φ ≠ 0) ∧
      ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (φ * Q - ∑ j, c j * P j) = 0

abbrev l5a1e_A (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Type _ :=
  MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V

abbrev l5a1e_B (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Type _ :=
  MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)

noncomputable def l5a1e_baseMap (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →ₐ[𝔽] l5a1e_B S V :=
  MvPolynomial.aeval fun k : Fin (S.m + (S.h + 1)) =>
    Fin.addCases
      (fun i => MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.X i)))
      (fun j => (MvPolynomial.X j : MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)))
      k

noncomputable def l5a1e_toB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.D) (l5a1e_B S V) :=
  MvPolynomial.aeval fun k : Fin S.NN =>
    if h : (k : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X ⟨k, h⟩))
    else
      (MvPolynomial.X ⟨k - (S.m + (S.h + 1)), by
        have hk : (k : ℕ) < S.m + (S.h + 1) + S.D := k.isLt
        omega⟩ : MvPolynomial (Fin S.D) (l5a1e_B S V))

lemma l5a1e_toB_X_base (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (k : Fin (S.m + (S.h + 1))) :
    l5a1e_toB S V (MvPolynomial.X (Fin.castAdd S.D k)) =
      MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X k)) := by
  simp only [l5a1e_toB, MvPolynomial.aeval_X, Fin.val_castAdd]
  rw [dif_pos k.isLt]

lemma l5a1e_toB_X_Y (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (k : Fin S.D) :
    l5a1e_toB S V (MvPolynomial.X (S.iY k)) =
      MvPolynomial.X k := by
  simp only [l5a1e_toB, MvPolynomial.aeval_X, FrobSystem.iY]
  have hnot : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp
  rw [dif_neg hnot]
  congr 1
  exact Fin.ext (by simp)

lemma l5a1e_toB_rename_base (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    l5a1e_toB S V (MvPolynomial.rename (Fin.castAdd S.D) p) =
      MvPolynomial.C (l5a1e_baseMap S V p) := by
  have hcomp : (l5a1e_toB S V).toRingHom.comp
        (MvPolynomial.rename (Fin.castAdd S.D)).toRingHom =
      MvPolynomial.C.comp (l5a1e_baseMap S V).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro k
      change l5a1e_toB S V (MvPolynomial.rename (Fin.castAdd S.D) (MvPolynomial.X k)) =
        MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X k))
      rw [MvPolynomial.rename_X, l5a1e_toB_X_base]
  exact DFunLike.congr_fun hcomp p



private lemma l5a1e_baseMap_X_x (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (i : Fin S.m) :
    l5a1e_baseMap S V (MvPolynomial.X (Fin.castAdd (S.h + 1) i)) =
      MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.X i)) := by
  simp [l5a1e_baseMap, MvPolynomial.aeval_X, Fin.addCases_left]

private lemma l5a1e_baseMap_X_tz (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (j : Fin (S.h + 1)) :
    l5a1e_baseMap S V (MvPolynomial.X (Fin.natAdd S.m j)) =
      (MvPolynomial.X j : MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)) := by
  simp [l5a1e_baseMap, MvPolynomial.aeval_X, Fin.addCases_right]

private lemma l5a1e_baseMap_rename_x (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (p : MvPolynomial (Fin S.m) 𝔽) :
    l5a1e_baseMap S V (MvPolynomial.rename (Fin.castAdd (S.h + 1)) p) =
      MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) p) := by
  have hcomp : (l5a1e_baseMap S V).toRingHom.comp
        (MvPolynomial.rename (Fin.castAdd (S.h + 1))).toRingHom =
      MvPolynomial.C.comp (Ideal.Quotient.mk (vanishingIdeal 𝔽 V)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change l5a1e_baseMap S V
          (MvPolynomial.rename (Fin.castAdd (S.h + 1)) (MvPolynomial.C a)) =
        MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a))
      rw [MvPolynomial.rename_C]
      have hCa : (MvPolynomial.C a : MvPolynomial (Fin S.m) 𝔽) =
          algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽) a := by
        rw [MvPolynomial.C_eq_algebraMap]
      rw [hCa, Ideal.Quotient.mk_algebraMap, MvPolynomial.C_eq_algebraMap]
      simp [l5a1e_baseMap]
    · intro i
      change l5a1e_baseMap S V (MvPolynomial.rename (Fin.castAdd (S.h + 1)) (MvPolynomial.X i)) =
        MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, l5a1e_baseMap_X_x]
  exact DFunLike.congr_fun hcomp p

lemma l5a1e_baseMap_surjective (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Function.Surjective (l5a1e_baseMap S V) := by
  intro b
  induction b using MvPolynomial.induction_on' with
  | monomial u a =>
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal 𝔽 V) a
      let mon : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 :=
        ∏ j : Fin (S.h + 1),
          (MvPolynomial.X (Fin.natAdd S.m j) : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) ^ u j
      refine ⟨MvPolynomial.rename (Fin.castAdd (S.h + 1)) p * mon, ?_⟩
      have hmon : l5a1e_baseMap S V mon =
          (MvPolynomial.monomial u (1 : l5a1e_A S V)) := by
        rw [MvPolynomial.monomial_eq, map_one]
        simp only [l5a1e_baseMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [mon, l5a1e_baseMap, MvPolynomial.aeval_X, Fin.addCases_right]
      rw [map_mul, l5a1e_baseMap_rename_x, hp, hmon]
      rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]
      simp
  | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨p' + q', map_add _ _ _⟩



noncomputable def l5a1e_evalA (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V) :
    l5a1e_A S V →+* M :=
  Ideal.Quotient.lift (vanishingIdeal 𝔽 V)
    (MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.m => w (S.ix i))).toRingHom
    (fun p hp => by
      have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) (fun i : Fin S.m => w (S.ix i)) hx
      exact h)


private lemma l5a1e_evalA_algebraMap (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V) (a : 𝔽) :
    l5a1e_evalA S V w hx (algebraMap 𝔽 (l5a1e_A S V) a) = algebraMap 𝔽 M a := by
  rw [l5a1e_evalA]
  have h : algebraMap 𝔽 (l5a1e_A S V) a =
      Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a) := by
    rw [MvPolynomial.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap]
  rw [h]
  simp

noncomputable def l5a1e_evalB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V) :
    l5a1e_B S V →+* M :=
  MvPolynomial.eval₂Hom (l5a1e_evalA S V w hx) (fun j : Fin (S.h + 1) => w (S.itz j))

noncomputable def l5a1e_evalZ (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V) :
    MvPolynomial (Fin S.D) (l5a1e_B S V) →+* M :=
  MvPolynomial.eval₂Hom (l5a1e_evalB S V w hx) (fun k : Fin S.D => w (S.iY k))

private lemma l5a1e_evalB_baseMap_X (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V)
    (b : Fin (S.m + (S.h + 1))) :
    l5a1e_evalB S V w hx (l5a1e_baseMap S V (MvPolynomial.X b)) =
      w (Fin.castAdd S.D b) := by
  refine Fin.addCases ?_ ?_ b
  · intro i
    rw [l5a1e_baseMap_X_x]
    simp [l5a1e_evalB, l5a1e_evalA, FrobSystem.ix]
  · intro j
    rw [l5a1e_baseMap_X_tz]
    simp [l5a1e_evalB, FrobSystem.itz]

lemma l5a1e_evalZ_toB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hx : (fun i => w (S.ix i)) ∈ V)
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    l5a1e_evalZ S V w hx (l5a1e_toB S V P) =
      MvPolynomial.aeval (R := 𝔽) w P := by
  have hcomp : (l5a1e_evalZ S V w hx).comp (l5a1e_toB S V).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [l5a1e_toB, l5a1e_evalZ, l5a1e_evalB, l5a1e_evalA_algebraMap]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro b
        change l5a1e_evalZ S V w hx
            (l5a1e_toB S V (MvPolynomial.X (Fin.castAdd S.D b))) =
          MvPolynomial.aeval (R := 𝔽) w (MvPolynomial.X (Fin.castAdd S.D b))
        rw [l5a1e_toB_X_base, MvPolynomial.aeval_X]
        simp [l5a1e_evalZ, l5a1e_evalB_baseMap_X]
      · intro c
        change l5a1e_evalZ S V w hx
            (l5a1e_toB S V (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c))) =
          MvPolynomial.aeval (R := 𝔽) w (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c))
        rw [show (Fin.natAdd (S.m + (S.h + 1)) c : Fin S.NN) = S.iY c from rfl,
          l5a1e_toB_X_Y, MvPolynomial.aeval_X]
        simp [l5a1e_evalZ, FrobSystem.iY]
  exact DFunLike.congr_fun hcomp P

private lemma l5a1e_span_eq (S : FrobSystem 𝔽) (W : Set (Fin S.NN → M)) (H : ℕ) :
    Module.finrank 𝔽 ↥((vanishingIdeal 𝔽 W).restrictScalars 𝔽 ⊓
        restrictTotalDegree (Fin S.NN) 𝔽 H) ≤ (H + S.NN).choose S.NN := by
  classical
  let J : Submodule 𝔽 (MvPolynomial (Fin S.NN) 𝔽) :=
    (vanishingIdeal 𝔽 W).restrictScalars 𝔽 ⊓ restrictTotalDegree (Fin S.NN) 𝔽 H
  have hle : Module.finrank 𝔽 ↥J ≤
      Module.finrank 𝔽 (restrictTotalDegree (Fin S.NN) 𝔽 H) :=
    Submodule.finrank_mono (show J ≤ restrictTotalDegree (Fin S.NN) 𝔽 H from inf_le_right)
  have hdim := Var.finrank_restrictTotalDegree (Ω := 𝔽) S.NN H
  rw [hdim] at hle
  exact hle

lemma l5a1e_equations (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} {dV H : ℕ}
    (hW : Var.IsIrredOver 𝔽 M W) (hdegW : Var.deg W ≤ (H : ℕ∞)) :
    ∃ (r : ℕ) (E : Fin r → MvPolynomial (Fin S.NN) 𝔽),
      r ≤ (H + S.NN).choose S.NN ∧
      (∀ i, E i ∈ vanishingIdeal 𝔽 W) ∧
      (∀ i, (E i).totalDegree ≤ H) ∧
      W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)) := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  have hWclosed : Var.IsClosedOver 𝔽 M W := hW.1
  have hdegWfin : Var.deg W ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top H) hdegW
  have hcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) (m := S.NN) hWclosed hdegWfin
  let J : Submodule 𝔽 (MvPolynomial (Fin S.NN) 𝔽) :=
    (vanishingIdeal 𝔽 W).restrictScalars 𝔽 ⊓ restrictTotalDegree (Fin S.NN) 𝔽 H
  let b : Module.Basis (Fin (Module.finrank 𝔽 J)) 𝔽 J := Module.finBasis 𝔽 J
  let E : Fin (Module.finrank 𝔽 J) → MvPolynomial (Fin S.NN) 𝔽 :=
    fun i => (b i : MvPolynomial (Fin S.NN) 𝔽)
  have hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W := fun i => (b i).2.1
  have hEdeg : ∀ i, (E i).totalDegree ≤ H := fun i =>
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (b i).2.2
  refine ⟨Module.finrank 𝔽 J, E, l5a1e_span_eq S W H, hEvan, hEdeg, ?_⟩
  apply Set.Subset.antisymm
  · intro w hw
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hle : Ideal.span (Set.range E) ≤ vanishingIdeal 𝔽 W := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hEvan i
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hle hf)) w hw
  · intro w hw
    rw [hcut, MvPolynomial.zeroLocus_span]
    rintro f ⟨hfmem, hfdeg⟩
    have hfH : f.totalDegree ≤ H := by
      have hle : (f.totalDegree : ℕ∞) ≤ Var.deg W := hfdeg
      have hleH : (f.totalDegree : ℕ∞) ≤ (H : ℕ∞) := hle.trans hdegW
      exact WithTop.coe_le_coe.mp hleH
    have hfJ : f ∈ J := ⟨hfmem, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hfH⟩
    let fJ : J := ⟨f, hfJ⟩
    have hspanJ : fJ ∈ Submodule.span 𝔽 (Set.range b) := by
      rw [Module.Basis.span_eq]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝔽).mp hspanJ
    have hc' : (fJ : MvPolynomial (Fin S.NN) 𝔽) =
        ∑ i, c i • ((b i : J) : MvPolynomial (Fin S.NN) 𝔽) := by
      have h := congrArg (fun x : J => (x : MvPolynomial (Fin S.NN) 𝔽)) hc.symm
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h
    have hf_eq : f = ∑ i, MvPolynomial.C (c i) * E i := by
      rw [show f = (fJ : MvPolynomial (Fin S.NN) 𝔽) from rfl, hc']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((b i : J) : MvPolynomial (Fin S.NN) 𝔽) = E i from rfl]
      exact MvPolynomial.smul_eq_C_mul (E i) (c i)
    rw [hf_eq]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have h0 : MvPolynomial.aeval (R := 𝔽) w (E i) = 0 := by
      have hmemE : E i ∈ Ideal.span (Set.range E) := Ideal.subset_span ⟨i, rfl⟩
      exact (MvPolynomial.mem_zeroLocus_iff.mp hw) (E i) hmemE
    rw [h0, mul_zero]


private lemma l5a1e_exists_mulVec_of_map
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (A : Matrix Row Col K) (b : Row → K)
    (h : ∃ u : Col → L, Matrix.mulVec (A.map (algebraMap K L)) u = fun i => algebraMap K L (b i)) :
    ∃ u : Col → K, Matrix.mulVec A u = b := by
  classical
  let f : (Col → K) →ₗ[K] (Row → K) := A.mulVecLin
  let W : Submodule K (Row → K) := LinearMap.range f
  by_contra hno
  have hbW : b ∉ W := by
    rintro ⟨u, hu⟩
    exact hno ⟨u, hu⟩
  haveI : Module.Projective K ((Row → K) ⧸ W) := inferInstance
  obtain ⟨lam, hlam_b, hlamW⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (R := K) (M := Row → K) hbW inferInstance
  have hlam_zero : ∀ w ∈ W, lam w = 0 := by
    intro w hw
    have hmem : lam w ∈ W.map lam := ⟨w, hw, rfl⟩
    rw [hlamW, Submodule.mem_bot] at hmem
    exact hmem
  let cvec : Row → K := fun i => lam (Pi.single i (1 : K))
  have hlam_sum : ∀ z : Row → K, lam z = ∑ i, cvec i * z i := by
    intro z
    have hdecomp : z = ∑ i, z i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [cvec, mul_comm]
  let lamL : (Row → L) →ₗ[L] L :=
    ∑ i, algebraMap K L (cvec i) • LinearMap.proj i
  have hlamL_apply : ∀ v : Row → L,
      lamL v = ∑ i, algebraMap K L (cvec i) * v i := by
    intro v
    simp [lamL, Finset.sum_apply, smul_eq_mul, Algebra.smul_def]
  have hlamL_alg : ∀ z : Row → K,
      lamL (fun i => algebraMap K L (z i)) = algebraMap K L (lam z) := by
    intro z
    rw [hlamL_apply, hlam_sum]
    simp only [map_sum, map_mul]
  obtain ⟨u, hu⟩ := h
  have hrow : ∀ i, ∑ j, algebraMap K L (A i j) * u j = algebraMap K L (b i) := by
    intro i
    have hi := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi
  have hcol_zero : ∀ j : Col,
      lamL (fun i => algebraMap K L (A i j)) = 0 := by
    intro j
    rw [hlamL_alg]
    have hmem : (fun i => A i j) ∈ W := by
      refine ⟨Pi.single j (1 : K), ?_⟩
      funext i
      simp [f, Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hlam_zero _ hmem, map_zero]
  have hb'_sum : (fun i => algebraMap K L (b i)) =
      ∑ j, u j • (fun i => algebraMap K L (A i j)) := by
    funext i
    rw [← hrow i]
    simp [Finset.sum_apply, mul_comm]
  have hzero : lamL (fun i => algebraMap K L (b i)) = 0 := by
    rw [hb'_sum]
    simp only [map_sum, map_smul, hcol_zero, smul_zero, Finset.sum_const_zero]
  have hne : lamL (fun i => algebraMap K L (b i)) ≠ 0 := by
    rw [hlamL_alg]
    exact (map_ne_zero (algebraMap K L)).mpr hlam_b
  exact hne hzero

noncomputable def l5a1e_toK (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] :
    MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V)) :=
  MvPolynomial.aeval fun k : Fin S.NN =>
    if h : (k : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
        (l5a1e_baseMap S V (MvPolynomial.X ⟨k, h⟩)))
    else
      (MvPolynomial.X ⟨k - (S.m + (S.h + 1)), by
        have hk : (k : ℕ) < S.m + (S.h + 1) + S.D := k.isLt
        omega⟩ : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V)))

lemma l5a1e_toK_X_base (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (b : Fin (S.m + (S.h + 1))) :
    l5a1e_toK S V (MvPolynomial.X (Fin.castAdd S.D b)) =
      MvPolynomial.C (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
        (l5a1e_baseMap S V (MvPolynomial.X b))) := by
  simp only [l5a1e_toK, MvPolynomial.aeval_X, Fin.val_castAdd]
  rw [dif_pos b.isLt]

lemma l5a1e_toK_X_Y (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (k : Fin S.D) :
    l5a1e_toK S V (MvPolynomial.X (S.iY k)) =
      (MvPolynomial.X k : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))) := by
  simp only [l5a1e_toK, MvPolynomial.aeval_X, FrobSystem.iY]
  have hnot : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp
  rw [dif_neg hnot]
  congr 1
  exact Fin.ext (by simp)


private lemma l5a1e_totalDegree_prod_le {ι τ : Type*} {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial τ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

private lemma l5a1e_toK_monomial_le (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (μ : Fin S.NN →₀ ℕ) (a : 𝔽) :
    (l5a1e_toK S V (MvPolynomial.monomial μ a)).totalDegree ≤
      ∑ k : Fin S.D, μ (S.iY k) := by
  classical
  have hbaseN : S.m + (S.h + 1) + S.D = S.NN := rfl
  have hXdeg : ∀ i : Fin S.NN, (l5a1e_toK S V (MvPolynomial.X i)).totalDegree ≤
      (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1) := by
    intro i
    by_cases hi : (i : ℕ) < S.m + (S.h + 1)
    · rw [if_pos hi]
      have hi' : i = Fin.castAdd S.D ⟨i, hi⟩ := Fin.ext rfl
      rw [hi', l5a1e_toK_X_base, MvPolynomial.totalDegree_C]
    · rw [if_neg hi]
      have hle : S.m + (S.h + 1) ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hlt : (i : ℕ) - (S.m + (S.h + 1)) < S.D := by
        have hNN : (i : ℕ) < S.m + (S.h + 1) + S.D := by
          simpa only [FrobSystem.NN] using i.isLt
        omega
      let k : Fin S.D := ⟨i - (S.m + (S.h + 1)), hlt⟩
      have hi' : i = S.iY k := Fin.ext (by simp [k, FrobSystem.iY]; omega)
      rw [hi', l5a1e_toK_X_Y]
      simp only [MvPolynomial.totalDegree_X]
      norm_num
  have hmap : l5a1e_toK S V (MvPolynomial.monomial μ a) =
      MvPolynomial.C (algebraMap 𝔽 (FractionRing (l5a1e_B S V)) a) *
        ∏ i : Fin S.NN, l5a1e_toK S V (MvPolynomial.X i) ^ μ i := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : l5a1e_toK S V (MvPolynomial.C a) =
        MvPolynomial.C (algebraMap 𝔽 (FractionRing (l5a1e_B S V)) a) := by
      simp [l5a1e_toK]
    have hprod : l5a1e_toK S V
          (Finsupp.prod μ fun n e => (MvPolynomial.X n : MvPolynomial (Fin S.NN) 𝔽) ^ e) =
        ∏ i : Fin S.NN, l5a1e_toK S V (MvPolynomial.X i) ^ μ i := by
      have hs : Finsupp.prod μ (fun n e => (MvPolynomial.X n : MvPolynomial (Fin S.NN) 𝔽) ^ e) =
          ∏ i ∈ μ.support, (MvPolynomial.X i) ^ μ i := by
        simp [Finsupp.prod]
      rw [hs, map_prod]
      simp only [map_pow]
      have hsub : ∏ i ∈ μ.support, (l5a1e_toK S V (MvPolynomial.X i)) ^ μ i =
          ∏ i : Fin S.NN, (l5a1e_toK S V (MvPolynomial.X i)) ^ μ i := by
        refine Finset.prod_subset (Finset.subset_univ _) ?_
        intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi]
        simp
      exact hsub
    rw [hC, hprod]
  rw [hmap]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  rw [zero_add]
  refine (l5a1e_totalDegree_prod_le Finset.univ
    (fun i : Fin S.NN => l5a1e_toK S V (MvPolynomial.X i) ^ μ i)).trans ?_
  have hstep : ∑ i : Fin S.NN, (l5a1e_toK S V (MvPolynomial.X i) ^ μ i).totalDegree ≤
      ∑ i : Fin S.NN, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hXdeg i))
  refine hstep.trans ?_
  have hsum_eq : (∑ i : Fin S.NN, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) =
      ∑ k : Fin S.D, μ (S.iY k) := by
    rw [show (∑ i : Fin S.NN, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin S.NN => ¬ (i : ℕ) < S.m + (S.h + 1)), μ i from by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi <;> simp [hi]]
    symm
    refine Finset.sum_bij (fun k _ => S.iY k) ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [FrobSystem.iY]
    · intro k1 _ k2 _ h
      apply Fin.ext
      have h' := congrArg Fin.val h
      simpa [FrobSystem.iY] using h'
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : (i : ℕ) - (S.m + (S.h + 1)) < S.D := by
        have hNN : (i : ℕ) < S.m + (S.h + 1) + S.D := by
          simpa only [FrobSystem.NN] using i.isLt
        omega
      refine ⟨⟨i - (S.m + (S.h + 1)), hlt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp [FrobSystem.iY]
      omega
    · intro k _
      rfl
  rw [hsum_eq]

lemma l5a1e_map_pow_frobenius {R : Type*} [CommRing R] {ι : Type*}
    (pr k : ℕ) [Fact pr.Prime] [CharP R pr]
    (σ : R →+* R) (hσ : ∀ a : R, (σ a) ^ (pr ^ k) = a)
    (f : MvPolynomial ι R) :
    (MvPolynomial.map σ f) ^ (pr ^ k) =
      MvPolynomial.aeval (R := R)
        (fun i => (MvPolynomial.X i : MvPolynomial ι R) ^ (pr ^ k)) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
      rw [MvPolynomial.map_monomial, MvPolynomial.monomial_pow, hσ]
      rw [MvPolynomial.aeval_monomial]
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
      congr 1
      have hJne : pr ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime pr).ne_zero
      have hsupp : (pr ^ k • u).support = u.support :=
        Finsupp.support_smul_eq (b := pr ^ k) hJne
      simp only [Finsupp.prod]
      rw [hsupp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finsupp.smul_apply]
      simp only [nsmul_eq_mul]
      rw [← pow_mul]
      norm_num
  | add f g hf hg =>
      rw [map_add, add_pow_char_pow, hf, hg, map_add]

lemma l5a1e_toK_totalDegree_le (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (P : MvPolynomial (Fin S.NN) 𝔽) (H : ℕ)
    (hP : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    (l5a1e_toK S V P).totalDegree ≤ H := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro μ hμ
  exact (l5a1e_toK_monomial_le S V μ (P.coeff μ)).trans (hP μ hμ)

lemma l5a1e_toK_vanish_zeroLocus (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽} {H : ℕ}
    {W : Set (Fin S.NN → M)}
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hW : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E)))
    (Q : MvPolynomial (Fin S.NN) 𝔽) (hQ : Q ∈ vanishingIdeal 𝔽 W)
    (x : Fin S.D → AlgebraicClosure (FractionRing (l5a1e_B S V)))
    (hx : ∀ i, MvPolynomial.aeval (R := AlgebraicClosure (FractionRing (l5a1e_B S V))) x
      (MvPolynomial.map (algebraMap (FractionRing (l5a1e_B S V))
        (AlgebraicClosure (FractionRing (l5a1e_B S V))))
        (l5a1e_toK S V (E i))) = 0) :
    MvPolynomial.aeval (R := AlgebraicClosure (FractionRing (l5a1e_B S V))) x
      (MvPolynomial.map (algebraMap (FractionRing (l5a1e_B S V))
        (AlgebraicClosure (FractionRing (l5a1e_B S V))))
        (l5a1e_toK S V Q)) = 0 := by
  classical
  let K0 := FractionRing (l5a1e_B S V)
  let Ω := AlgebraicClosure K0
  have hvan : ∀ y : Fin S.NN → M, (∀ i, MvPolynomial.aeval (R := 𝔽) y (E i) = 0) →
      MvPolynomial.aeval (R := 𝔽) y Q = 0 := by
    intro y hy
    have hyW : y ∈ W := by
      rw [hW, MvPolynomial.zeroLocus_span]
      intro f hf
      obtain ⟨i, rfl⟩ := hf
      exact hy i
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hQ) y hyW
  let D : ℕ := max 1 (max H Q.totalDegree)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨C, hEN⟩ := Var.effective_nullstellensatz S.NN
  have hEdegD : ∀ i, (E i).totalDegree ≤ D := fun i =>
    (hEdeg i).trans (le_trans (le_max_left H Q.totalDegree) (le_max_right 1 _))
  have hQdegD : Q.totalDegree ≤ D := le_trans (le_max_right H Q.totalDegree) (le_max_right 1 _)
  obtain ⟨e, he1, heBound, h, hhdeg, heq⟩ :=
    hEN 𝔽 M r D hD E Q hEdegD hQdegD hvan
  have hK' : (l5a1e_toK S V Q) ^ e =
      ∑ i, l5a1e_toK S V (h i) * l5a1e_toK S V (E i) := by
    have hmap := congrArg (l5a1e_toK S V) heq
    simpa [map_pow, map_sum, map_mul] using hmap
  let mapΩ : MvPolynomial (Fin S.D) K0 →+* MvPolynomial (Fin S.D) Ω :=
    MvPolynomial.map (algebraMap K0 Ω)
  have hΩ : (mapΩ (l5a1e_toK S V Q)) ^ e =
      ∑ i, mapΩ (l5a1e_toK S V (h i)) * mapΩ (l5a1e_toK S V (E i)) := by
    have hmap := congrArg mapΩ hK'
    simpa [map_pow, map_sum, map_mul] using hmap
  have heval := congrArg (fun P => MvPolynomial.aeval (R := Ω) x P) hΩ
  simp only [map_pow, map_sum, map_mul] at heval
  have hsum_zero : (∑ i, MvPolynomial.aeval (R := Ω) x (mapΩ (l5a1e_toK S V (h i))) *
      MvPolynomial.aeval (R := Ω) x (mapΩ (l5a1e_toK S V (E i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hx i, mul_zero]
  rw [hsum_zero] at heval
  exact (pow_eq_zero_iff (Nat.ne_of_gt he1)).mp heval

lemma l5a1e_toK_powY (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (J : ℕ) (Q : MvPolynomial (Fin S.NN) 𝔽) :
    l5a1e_toK S V (S.powY J Q) =
      MvPolynomial.aeval (R := FractionRing (l5a1e_B S V))
        (fun k : Fin S.D =>
          (MvPolynomial.X k : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))) ^ J)
        (l5a1e_toK S V Q) := by
  have hcomp : (l5a1e_toK S V).toRingHom.comp (S.powY J).toRingHom =
      (MvPolynomial.aeval (R := FractionRing (l5a1e_B S V))
        (fun k : Fin S.D =>
          (MvPolynomial.X k : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))) ^ J)).toRingHom.comp
        (l5a1e_toK S V).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [FrobSystem.powY, l5a1e_toK]
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro b
        have hb : (Fin.castAdd S.D b : Fin S.NN) = Fin.castAdd S.D b := rfl
        have hpow : S.powY J (MvPolynomial.X (Fin.castAdd S.D b)) =
            MvPolynomial.X (Fin.castAdd S.D b) := by
          simp only [FrobSystem.powY, MvPolynomial.aeval_X, Fin.val_castAdd]
          rw [if_pos b.isLt]
        change l5a1e_toK S V (S.powY J (MvPolynomial.X (Fin.castAdd S.D b))) =
          MvPolynomial.aeval (R := FractionRing (l5a1e_B S V))
            (fun k : Fin S.D =>
              (MvPolynomial.X k : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))) ^ J)
            (l5a1e_toK S V (MvPolynomial.X (Fin.castAdd S.D b)))
        rw [hpow, l5a1e_toK_X_base]
        simp
      · intro c
        change l5a1e_toK S V (S.powY J (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c))) =
          MvPolynomial.aeval (R := FractionRing (l5a1e_B S V))
            (fun k : Fin S.D =>
              (MvPolynomial.X k : MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))) ^ J)
            (l5a1e_toK S V (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c)))
        rw [show (Fin.natAdd (S.m + (S.h + 1)) c : Fin S.NN) = S.iY c from rfl]
        have hpow : S.powY J (MvPolynomial.X (S.iY c)) =
            (MvPolynomial.X (S.iY c) : MvPolynomial (Fin S.NN) 𝔽) ^ J := by
          simp only [FrobSystem.powY, MvPolynomial.aeval_X, FrobSystem.iY]
          have hnot : ¬ ((Fin.natAdd (S.m + (S.h + 1)) c : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
            simp
          rw [if_neg hnot]
        rw [hpow, map_pow, l5a1e_toK_X_Y, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun hcomp Q

private lemma l5a1e_basis_monomial (K : Type*) [Field K] {D m : ℕ}
    (n : {n : Fin D →₀ ℕ // n.sum (fun _ e => e) ≤ m}) :
    ((MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n :
      MvPolynomial.restrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) :
      MvPolynomial (Fin D) K) = MvPolynomial.monomial n.1 1 := by
  apply MvPolynomial.ext
  intro μ
  rw [MvPolynomial.coeff_monomial]
  by_cases hμ : μ.sum (fun _ e => e) ≤ m
  · let μs : {n : Fin D →₀ ℕ // n.sum (fun _ e => e) ≤ m} := ⟨μ, hμ⟩
    have h := Module.Basis.repr_self
      (MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) n
    have hcoeff : (((MvPolynomial.basisRestrictSupport K
          {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n :
          MvPolynomial.restrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) :
          MvPolynomial (Fin D) K)).coeff μ =
        ((MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}).repr
          (MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n)) μs := rfl
    rw [hcoeff, h]
    simp [Finsupp.single_apply, Subtype.ext_iff, μs]
  · have hne : n.1 ≠ μ := fun h => hμ (h ▸ n.2)
    rw [if_neg hne]
    by_contra hc
    have hmem : μ ∈ ((MvPolynomial.basisRestrictSupport K
      {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n :
      MvPolynomial.restrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) :
      MvPolynomial (Fin D) K).support := MvPolynomial.mem_support_iff.mpr hc
    have hsub := (MvPolynomial.mem_restrictSupport_iff K).mp
      (MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n).2
    exact hμ (hsub hmem)

private lemma l5a1e_map_basis {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D m : ℕ} (n : {n : Fin D →₀ ℕ // n.sum (fun _ e => e) ≤ m}) :
    MvPolynomial.map (algebraMap K L)
        (((MvPolynomial.basisRestrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n :
          MvPolynomial.restrictSupport K {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) :
          MvPolynomial (Fin D) K)) =
      (((MvPolynomial.basisRestrictSupport L {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m} n :
        MvPolynomial.restrictSupport L {n : Fin D →₀ ℕ | n.sum (fun _ e => e) ≤ m}) :
        MvPolynomial (Fin D) L)) := by
  rw [l5a1e_basis_monomial K n, l5a1e_basis_monomial L n,
    MvPolynomial.map_monomial, map_one]

private abbrev l5a1e_monSet (D m : ℕ) : Set (Fin D →₀ ℕ) :=
  {n | n.sum (fun _ e => e) ≤ m}

private lemma l5a1e_finsupp_sum_eq_degree {σ : Type*} (n : σ →₀ ℕ) :
    n.sum (fun _ e => e) = n.degree := by
  rw [Finsupp.degree_apply]
  rfl

private noncomputable def l5a1e_monFintype (D m : ℕ) : Fintype (l5a1e_monSet D m) := by
  classical
  have hset : l5a1e_monSet D m = {n : Fin D →₀ ℕ | n.degree ≤ m} := by
    ext n
    change n.sum (fun _ e => e) ≤ m ↔ n.degree ≤ m
    rw [l5a1e_finsupp_sum_eq_degree]
  haveI : Finite (l5a1e_monSet D m) := by
    rw [hset]
    exact (Finsupp.finite_of_degree_le (σ := Fin D) m).to_subtype
  exact Fintype.ofFinite _

private noncomputable def l5a1e_monBasis (K : Type*) [Field K] (D m : ℕ) :
    Module.Basis (l5a1e_monSet D m) K (MvPolynomial.restrictTotalDegree (Fin D) K m) :=
  MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m)

private lemma l5a1e_monBasis_apply (K : Type*) [Field K] {D m : ℕ}
    (n : l5a1e_monSet D m) :
    ((l5a1e_monBasis K D m n : MvPolynomial.restrictTotalDegree (Fin D) K m) :
      MvPolynomial (Fin D) K) = MvPolynomial.monomial n.1 1 := by
  change ((MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m) n :
    MvPolynomial.restrictSupport K (l5a1e_monSet D m)) :
    MvPolynomial (Fin D) K) = MvPolynomial.monomial n.1 1
  apply MvPolynomial.ext
  intro μ
  rw [MvPolynomial.coeff_monomial]
  by_cases hμ : μ.sum (fun _ e => e) ≤ m
  · let μs : l5a1e_monSet D m := ⟨μ, hμ⟩
    have h := Module.Basis.repr_self
      (MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m)) n
    have hcoeff : (((MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m) n :
          MvPolynomial.restrictSupport K (l5a1e_monSet D m)) :
          MvPolynomial (Fin D) K)).coeff μ =
        ((MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m)).repr
          (MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m) n)) μs := rfl
    rw [hcoeff, h]
    simp [Finsupp.single_apply, Subtype.ext_iff, μs]
  · have hne : n.1 ≠ μ := fun h => hμ (h ▸ n.2)
    rw [if_neg hne]
    by_contra hc
    have hmem : μ ∈ ((MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m) n :
      MvPolynomial.restrictSupport K (l5a1e_monSet D m)) : MvPolynomial (Fin D) K).support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hsub := (MvPolynomial.mem_restrictSupport_iff K).mp
      (MvPolynomial.basisRestrictSupport K (l5a1e_monSet D m) n).2
    exact hμ (hsub hmem)

private lemma l5a1e_map_mem_restrictTotalDegree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D m : ℕ} (P : MvPolynomial.restrictTotalDegree (Fin D) K m) :
    MvPolynomial.map (algebraMap K L) P.1 ∈
      MvPolynomial.restrictTotalDegree (Fin D) L m := by
  change MvPolynomial.map (algebraMap K L) P.1 ∈
    MvPolynomial.restrictSupport L (l5a1e_monSet D m)
  refine (MvPolynomial.mem_restrictSupport_iff (R := L)
    (s := l5a1e_monSet D m)).mpr ?_
  have hP : P.1 ∈ MvPolynomial.restrictSupport K (l5a1e_monSet D m) := P.2
  have hPset : (P.1.support : Set (Fin D →₀ ℕ)) ⊆ l5a1e_monSet D m :=
    (MvPolynomial.mem_restrictSupport_iff (R := K)
      (s := l5a1e_monSet D m)).mp hP
  intro x hx
  exact hPset (MvPolynomial.support_map_subset (algebraMap K L) P.1 hx)

private lemma l5a1e_monBasis_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D m : ℕ} (n : l5a1e_monSet D m) :
    MvPolynomial.map (algebraMap K L)
        ((l5a1e_monBasis K D m n : MvPolynomial.restrictTotalDegree (Fin D) K m) :
          MvPolynomial (Fin D) K) =
      ((l5a1e_monBasis L D m n : MvPolynomial.restrictTotalDegree (Fin D) L m) :
        MvPolynomial (Fin D) L) := by
  rw [l5a1e_monBasis_apply K n, l5a1e_monBasis_apply L n,
    MvPolynomial.map_monomial, map_one]

private lemma l5a1e_monBasis_map_coord {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D m : ℕ} (P : MvPolynomial.restrictTotalDegree (Fin D) K m)
    (a : l5a1e_monSet D m) :
    letI := l5a1e_monFintype D m
    let Pm : MvPolynomial.restrictTotalDegree (Fin D) L m :=
      ⟨MvPolynomial.map (algebraMap K L) P.1, l5a1e_map_mem_restrictTotalDegree P⟩
    (l5a1e_monBasis L D m |>.repr Pm) a =
      algebraMap K L ((l5a1e_monBasis K D m |>.repr P) a) := by
  classical
  letI := l5a1e_monFintype D m
  let Pm : MvPolynomial.restrictTotalDegree (Fin D) L m :=
    ⟨MvPolynomial.map (algebraMap K L) P.1, l5a1e_map_mem_restrictTotalDegree P⟩
  have hPm : (l5a1e_monBasis L D m |>.repr Pm) a = Pm.1.coeff a.1 := rfl
  have hPK : (l5a1e_monBasis K D m |>.repr P) a = P.1.coeff a.1 := rfl
  change (l5a1e_monBasis L D m |>.repr Pm) a =
    algebraMap K L ((l5a1e_monBasis K D m |>.repr P) a)
  rw [hPm, hPK]
  change (MvPolynomial.map (algebraMap K L) P.1).coeff a.1 =
    algebraMap K L (P.1.coeff a.1)
  exact MvPolynomial.coeff_map _ _ _

lemma l5a1e_poly_descent {K L : Type*} [Field K] [Field L] [Algebra K L]
    {D r : ℕ} (Fi : Fin r → MvPolynomial (Fin D) K)
    {Hf Bd Mdeg : ℕ} (hFi : ∀ i, (Fi i).totalDegree ≤ Hf)
    (hM : Bd + Hf ≤ Mdeg)
    (T : MvPolynomial (Fin D) K) (hT : T.totalDegree ≤ Mdeg)
    (hsol : ∃ G : Fin r → MvPolynomial (Fin D) L,
      (∀ i, (G i).totalDegree ≤ Bd) ∧
      ∑ i, MvPolynomial.map (algebraMap K L) (Fi i) * G i =
        MvPolynomial.map (algebraMap K L) T) :
    ∃ G0 : Fin r → MvPolynomial (Fin D) K,
      (∀ i, (G0 i).totalDegree ≤ Bd) ∧
      ∑ i, Fi i * G0 i = T := by
  classical
  letI : Fintype (l5a1e_monSet D Mdeg) := l5a1e_monFintype D Mdeg
  letI : Fintype (l5a1e_monSet D Bd) := l5a1e_monFintype D Bd
  let bM := l5a1e_monBasis K D Mdeg
  let bB := l5a1e_monBasis K D Bd
  let bBL := l5a1e_monBasis L D Bd
  have hprodMem : ∀ (j : Fin r) (k : l5a1e_monSet D Bd),
      Fi j * ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
        MvPolynomial (Fin D) K) ∈ MvPolynomial.restrictTotalDegree (Fin D) K Mdeg := by
    intro j k
    refine (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hb : ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
        MvPolynomial (Fin D) K).totalDegree ≤ Bd :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
        (show ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
          MvPolynomial (Fin D) K) ∈ MvPolynomial.restrictTotalDegree (Fin D) K Bd from
          (bB k).2)
    have hsum : Hf + Bd ≤ Mdeg := by omega
    exact (add_le_add (hFi j) hb).trans hsum
  let A : Matrix (l5a1e_monSet D Mdeg) (Fin r × l5a1e_monSet D Bd) K :=
    fun a jk => (bM.repr ⟨Fi jk.1 * ((bB jk.2 : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
      MvPolynomial (Fin D) K), hprodMem jk.1 jk.2⟩) a
  let tM : MvPolynomial.restrictTotalDegree (Fin D) K Mdeg :=
    ⟨T, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hT⟩
  let bvec : l5a1e_monSet D Mdeg → K := fun a => (bM.repr tM) a
  obtain ⟨G, hGdeg, hGeq⟩ := hsol
  let Gsub : Fin r → MvPolynomial.restrictTotalDegree (Fin D) L Bd :=
    fun i => ⟨G i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hGdeg i)⟩
  let uΩ : Fin r × l5a1e_monSet D Bd → L := fun jk => (bBL.repr (Gsub jk.1)) jk.2
  have hGexpand : ∀ i : Fin r,
      G i = ∑ k : l5a1e_monSet D Bd, uΩ (i, k) • ((bBL k :
        MvPolynomial.restrictTotalDegree (Fin D) L Bd) : MvPolynomial (Fin D) L) := by
    intro i
    have h := Module.Basis.sum_repr bBL (Gsub i)
    calc G i = (Gsub i : MvPolynomial (Fin D) L) := rfl
      _ = ((∑ k, (bBL.repr (Gsub i)) k • bBL k :
            MvPolynomial.restrictTotalDegree (Fin D) L Bd) : MvPolynomial (Fin D) L) := by
            exact congrArg (fun x : MvPolynomial.restrictTotalDegree (Fin D) L Bd =>
              (x : MvPolynomial (Fin D) L)) h.symm
      _ = ∑ k : l5a1e_monSet D Bd, uΩ (i, k) • ((bBL k :
            MvPolynomial.restrictTotalDegree (Fin D) L Bd) : MvPolynomial (Fin D) L) := by
            simp only [Submodule.coe_sum, Submodule.coe_smul]
            rfl
  have hcoeff : ∀ (a : l5a1e_monSet D Mdeg),
      Matrix.mulVec (A.map (algebraMap K L)) uΩ a = algebraMap K L (bvec a) := by
    intro a
    have hL : (∑ i : Fin r, (MvPolynomial.map (algebraMap K L) (Fi i) * G i).coeff a.1) =
        ∑ jk : Fin r × l5a1e_monSet D Bd,
          algebraMap K L (A a jk) * uΩ jk := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hGexpand i, Finset.mul_sum]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      have hcomm : MvPolynomial.map (algebraMap K L) (Fi i) *
          (MvPolynomial.C (uΩ (i, k)) * ((bBL k :
            MvPolynomial.restrictTotalDegree (Fin D) L Bd) : MvPolynomial (Fin D) L)) =
          MvPolynomial.C (uΩ (i, k)) *
            (MvPolynomial.map (algebraMap K L) (Fi i) *
              ((bBL k : MvPolynomial.restrictTotalDegree (Fin D) L Bd) :
                MvPolynomial (Fin D) L)) := by ring
      rw [hcomm, MvPolynomial.coeff_C_mul]
      have hprod : MvPolynomial.map (algebraMap K L) (Fi i) *
            ((bBL k : MvPolynomial.restrictTotalDegree (Fin D) L Bd) :
              MvPolynomial (Fin D) L) =
          MvPolynomial.map (algebraMap K L)
            (Fi i * ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
              MvPolynomial (Fin D) K)) := by
        rw [map_mul]
        congr 1
        exact (l5a1e_monBasis_map (K := K) (L := L) (D := D) (m := Bd) k).symm
      rw [hprod, MvPolynomial.coeff_map]
      have hA : A a (i, k) =
          (Fi i * ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
            MvPolynomial (Fin D) K)).coeff a.1 := rfl
      rw [hA, mul_comm]
    have hcoef := congrArg (fun P : MvPolynomial (Fin D) L => P.coeff a.1) hGeq
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_map] at hcoef
    have hR : algebraMap K L (T.coeff a.1) = algebraMap K L (bvec a) := rfl
    rw [hL] at hcoef
    rw [hR] at hcoef
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hcoef
  have hmat : ∃ u : Fin r × l5a1e_monSet D Bd → L,
      Matrix.mulVec (A.map (algebraMap K L)) u = fun a => algebraMap K L (bvec a) :=
    ⟨uΩ, funext hcoeff⟩
  obtain ⟨u0, hu0⟩ := l5a1e_exists_mulVec_of_map A bvec hmat
  let G0 : Fin r → MvPolynomial (Fin D) K := fun i =>
    ∑ k : l5a1e_monSet D Bd, u0 (i, k) • ((bB k :
      MvPolynomial.restrictTotalDegree (Fin D) K Bd) : MvPolynomial (Fin D) K)
  have hG0deg : ∀ i, (G0 i).totalDegree ≤ Bd := by
    intro i
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro k _
    rw [MvPolynomial.smul_eq_C_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    rw [zero_add]
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (show ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
        MvPolynomial (Fin D) K) ∈ MvPolynomial.restrictTotalDegree (Fin D) K Bd from
        (bB k).2)
  refine ⟨G0, hG0deg, ?_⟩
  have hsum_mem : (∑ i : Fin r, Fi i * G0 i) ∈
      MvPolynomial.restrictTotalDegree (Fin D) K Mdeg := by
    refine (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hGle : (G0 i).totalDegree ≤ Bd := hG0deg i
    have hsum : Hf + Bd ≤ Mdeg := by omega
    exact (add_le_add (hFi i) hGle).trans hsum
  let Lsub : MvPolynomial.restrictTotalDegree (Fin D) K Mdeg :=
    ⟨∑ i : Fin r, Fi i * G0 i, hsum_mem⟩
  have hsub_eq : Lsub = tM := by
    apply bM.repr.injective
    ext a
    change (∑ i : Fin r, Fi i * G0 i).coeff a.1 = T.coeff a.1
    have hL : (∑ i : Fin r, Fi i * G0 i).coeff a.1 =
        ∑ jk : Fin r × l5a1e_monSet D Bd, A a jk * u0 jk := by
      rw [MvPolynomial.coeff_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G0, Finset.mul_sum]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      have hcomm : Fi i * (MvPolynomial.C (u0 (i, k)) * ((bB k :
            MvPolynomial.restrictTotalDegree (Fin D) K Bd) : MvPolynomial (Fin D) K)) =
          MvPolynomial.C (u0 (i, k)) * (Fi i * ((bB k :
            MvPolynomial.restrictTotalDegree (Fin D) K Bd) : MvPolynomial (Fin D) K)) := by ring
      rw [hcomm, MvPolynomial.coeff_C_mul]
      have hA : A a (i, k) =
          (Fi i * ((bB k : MvPolynomial.restrictTotalDegree (Fin D) K Bd) :
            MvPolynomial (Fin D) K)).coeff a.1 := rfl
      rw [hA, mul_comm]
    have hrow0 := congrFun hu0 a
    have hrow0' : ∑ jk : Fin r × l5a1e_monSet D Bd, A a jk * u0 jk = bvec a := by
      simpa [Matrix.mulVec, dotProduct] using hrow0
    rw [hL, hrow0']
    change (bM.repr tM) a = T.coeff a.1
    rfl
  exact congrArg Subtype.val hsub_eq

private lemma l5a1e_mem_ideal_span_of_mem_submodule_span {R : Type*} [CommRing R]
    {s : Set R} {x : R} (h : x ∈ Submodule.span R s) : x ∈ Ideal.span s := by
  rw [Ideal.mem_span]
  intro p hp
  refine Submodule.span_induction (p := fun y _ => y ∈ p) ?_ ?_ ?_ ?_ h
  · intro y hy
    exact hp hy
  · exact p.zero_mem
  · intro y z _ _ hy hz
    exact p.add_mem hy hz
  · intro a y _ hy
    rw [smul_eq_mul]
    exact p.mul_mem_left a hy

lemma l5a1e_exists_point_of_baseMap_ne_zero (S : FrobSystem 𝔽)
    {V : Set (Fin S.m → M)} (hV : Var.IsIrredOver 𝔽 M V)
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (hp : l5a1e_baseMap S V p ≠ 0) :
    ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧
      MvPolynomial.aeval (R := 𝔽) w
        (MvPolynomial.rename (Fin.castAdd S.D) p) ≠ 0 := by
  classical
  haveI hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  haveI hAdom : IsDomain (l5a1e_A S V) := Ideal.Quotient.isDomain (vanishingIdeal 𝔽 V)
  haveI hBdom : IsDomain (l5a1e_B S V) := inferInstance
  by_contra hcon
  push Not at hcon
  have hzeroV : MvPolynomial.zeroLocus M (vanishingIdeal 𝔽 V) = V := by
    apply Set.Subset.antisymm
    · obtain ⟨J, hJV⟩ := hV.1
      have hJle : MvPolynomial.zeroLocus M (vanishingIdeal 𝔽 V) ⊆
          MvPolynomial.zeroLocus M J :=
        MvPolynomial.zeroLocus_anti_mono
          (by
            rw [hJV]
            exact MvPolynomial.le_vanishingIdeal_zeroLocus J)
      simpa [hJV] using hJle
    · intro x hx
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro q hq
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hq) x hx
  haveI : IsNoetherianRing (MvPolynomial (Fin S.m) 𝔽) := MvPolynomial.isNoetherianRing
  obtain ⟨T, hTS, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset
      (R := MvPolynomial (Fin S.m) 𝔽) (M := MvPolynomial (Fin S.m) 𝔽)
      (s := (vanishingIdeal 𝔽 V : Set (MvPolynomial (Fin S.m) 𝔽)))).mp
      (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin S.m) 𝔽)
        ((vanishingIdeal 𝔽 V : Ideal (MvPolynomial (Fin S.m) 𝔽)) :
          Set (MvPolynomial (Fin S.m) 𝔽))))
  let fsmall : Fin T.card → MvPolynomial (Fin S.m) 𝔽 :=
    fun i => ((T.equivFin.symm i : T) : MvPolynomial (Fin S.m) 𝔽)
  have hfsmall_mem : ∀ i, fsmall i ∈ vanishingIdeal 𝔽 V := by
    intro i
    exact hTS (show fsmall i ∈ T from (T.equivFin.symm i).2)
  have hfsmall_range : Set.range fsmall = (T : Set (MvPolynomial (Fin S.m) 𝔽)) := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hf
      refine ⟨T.equivFin ⟨f, hf⟩, ?_⟩
      simp [fsmall]
  have hfsmall_span : Ideal.span (Set.range fsmall) = vanishingIdeal 𝔽 V := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro q ⟨i, rfl⟩
      exact hfsmall_mem i
    · intro q hq
      have h1 : q ∈ Submodule.span (MvPolynomial (Fin S.m) 𝔽) (vanishingIdeal 𝔽 V : Set _) :=
        Submodule.subset_span hq
      rw [hspan] at h1
      rw [← hfsmall_range] at h1
      exact l5a1e_mem_ideal_span_of_mem_submodule_span h1
  let gen : Fin T.card → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 :=
    fun i => MvPolynomial.rename (Fin.castAdd (S.h + 1)) (fsmall i)
  have hgen_baseMap : ∀ i, l5a1e_baseMap S V (gen i) = 0 := by
    intro i
    rw [show gen i = MvPolynomial.rename (Fin.castAdd (S.h + 1)) (fsmall i) from rfl]
    rw [l5a1e_baseMap_rename_x]
    have hmk : Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (fsmall i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hfsmall_mem i)
    rw [hmk, map_zero]
  have hvan : ∀ y : Fin (S.m + (S.h + 1)) → M,
      (∀ i, MvPolynomial.aeval (R := 𝔽) y (gen i) = 0) →
        MvPolynomial.aeval (R := 𝔽) y p = 0 := by
    intro y hy
    let x : Fin S.m → M := fun i => y (Fin.castAdd (S.h + 1) i)
    have hxfsmall : ∀ i, MvPolynomial.aeval (R := 𝔽) x (fsmall i) = 0 := by
      intro i
      have h := hy i
      rw [MvPolynomial.aeval_rename] at h
      simpa [x, Function.comp_def] using h
    have hxV : x ∈ V := by
      rw [← hzeroV, MvPolynomial.mem_zeroLocus_iff]
      intro q hq
      have hq' : q ∈ Ideal.span (Set.range fsmall) := by
        rw [hfsmall_span]
        exact hq
      have hker : Ideal.span (Set.range fsmall) ≤
          RingHom.ker (MvPolynomial.aeval (R := 𝔽) x).toRingHom := by
        rw [Ideal.span_le]
        rintro q ⟨i, rfl⟩
        exact hxfsmall i
      exact hker hq'
    let w : Fin S.NN → M := fun k =>
      if h : (k : ℕ) < S.m + (S.h + 1) then y ⟨k, h⟩ else 0
    have hwproj : (fun i => w (S.ix i)) ∈ V := by
      have hfun : (fun i : Fin S.m => w (S.ix i)) = x := by
        funext i
        have hlt : ((S.ix i : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
          simp only [FrobSystem.ix, Fin.val_castAdd]
          omega
        rw [show w (S.ix i) = y ⟨((S.ix i : Fin S.NN) : ℕ), hlt⟩ from by
          simp only [w]
          exact dif_pos hlt]
        congr 1
      rwa [hfun]
    have hwzero := hcon w hwproj
    rw [MvPolynomial.aeval_rename] at hwzero
    have hcomp : w ∘ (Fin.castAdd S.D) = y := by
      funext b
      change w (Fin.castAdd S.D b) = y b
      have hlt : ((Fin.castAdd S.D b : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
        simp
      rw [show w (Fin.castAdd S.D b) = y ⟨((Fin.castAdd S.D b : Fin S.NN) : ℕ), hlt⟩ from by
        simp only [w]
        exact dif_pos hlt]
      congr 1
    rw [hcomp] at hwzero
    exact hwzero
  let D : ℕ := max 1 (max p.totalDegree (Finset.univ.sup fun i => (gen i).totalDegree))
  have hD : 1 ≤ D := le_max_left _ _
  have hgenDeg : ∀ i, (gen i).totalDegree ≤ D := by
    intro i
    have h1 : (gen i).totalDegree ≤
        max p.totalDegree (Finset.univ.sup fun i => (gen i).totalDegree) :=
      (Finset.le_sup (f := fun i => (gen i).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
    exact h1.trans (le_max_right _ _)
  have hpDeg : p.totalDegree ≤ D := by
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨C, hEN⟩ := Var.effective_nullstellensatz (S.m + (S.h + 1))
  obtain ⟨e, he1, heBound, h, hhdeg, heq⟩ :=
    hEN 𝔽 M T.card D hD gen p hgenDeg hpDeg hvan
  have hmap := congrArg (l5a1e_baseMap S V) heq
  have hzero : (l5a1e_baseMap S V p) ^ e = 0 := by
    have hR : l5a1e_baseMap S V (∑ i, h i * gen i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_mul, hgen_baseMap i, mul_zero]
    have had := hmap
    -- hmap : baseMap (p^e) = baseMap (sum...)
    rw [map_pow] at had
    rw [hR] at had
    exact had
  exact hp ((pow_eq_zero_iff (Nat.ne_of_gt he1)).mp hzero)

lemma l5a1e_totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {σ : Type*} (p : MvPolynomial σ R) :
    ((MvPolynomial.map f p).totalDegree) ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro μ hμ
  have hμ' : μ ∈ p.support := MvPolynomial.support_map_subset f p hμ
  exact Finset.le_sup (f := fun ν : σ →₀ ℕ => ν.sum fun _ e => e) hμ'

lemma l5a1e_toK_eq_map_toB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (P : MvPolynomial (Fin S.NN) 𝔽) :
    l5a1e_toK S V P =
      MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
        (l5a1e_toB S V P) := by
  have hcomp : (l5a1e_toK S V).toRingHom =
      (MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))).comp
        (l5a1e_toB S V).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change l5a1e_toK S V (MvPolynomial.C a) =
        MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
          (l5a1e_toB S V (MvPolynomial.C a))
      simp only [l5a1e_toK, l5a1e_toB, MvPolynomial.aeval_C, MvPolynomial.map_C]
      have hL : (algebraMap 𝔽 (MvPolynomial (Fin S.D)
          (FractionRing (l5a1e_B S V)))) a =
          MvPolynomial.C (algebraMap 𝔽 (FractionRing (l5a1e_B S V)) a) := by
        rw [IsScalarTower.algebraMap_apply 𝔽 (FractionRing (l5a1e_B S V))
              (MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V))),
          MvPolynomial.algebraMap_eq]
      have hR : (algebraMap 𝔽 (MvPolynomial (Fin S.D) (l5a1e_B S V))) a =
          MvPolynomial.C (algebraMap 𝔽 (l5a1e_B S V) a) := by
        rw [IsScalarTower.algebraMap_apply 𝔽 (l5a1e_B S V)
              (MvPolynomial (Fin S.D) (l5a1e_B S V)),
          MvPolynomial.algebraMap_eq]
      rw [hL, hR, MvPolynomial.map_C]
      congr 1
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro b
        change l5a1e_toK S V (MvPolynomial.X (Fin.castAdd S.D b)) =
          MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
            (l5a1e_toB S V (MvPolynomial.X (Fin.castAdd S.D b)))
        rw [l5a1e_toK_X_base, l5a1e_toB_X_base, MvPolynomial.map_C]
      · intro c
        change l5a1e_toK S V (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c)) =
          MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
            (l5a1e_toB S V (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) c)))
        rw [show Fin.natAdd (S.m + (S.h + 1)) c = S.iY c from rfl,
          l5a1e_toK_X_Y, l5a1e_toB_X_Y, MvPolynomial.map_X]
  exact DFunLike.congr_fun hcomp P

lemma l5a1e_totalDegree_aeval_le_of_vars {R : Type*} [CommSemiring R]
    {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ R) (B : ℕ)
    (P : MvPolynomial σ R) (hg : ∀ i ∈ P.vars, (g i).totalDegree ≤ B) :
    (MvPolynomial.aeval g P).totalDegree ≤ B * P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum_le ?_)
  intro d hd
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc0 : (algebraMap R (MvPolynomial τ R) (P.coeff d)).totalDegree = 0 := by
    change (MvPolynomial.C (P.coeff d)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hc0, zero_add]
  have hprod_eq : (∏ i : σ, g i ^ d i) = ∏ i ∈ d.support, g i ^ d i :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  rw [hprod_eq]
  have hprod : (∏ i ∈ d.support, g i ^ d i).totalDegree ≤ B * ∑ i ∈ d.support, d i := by
    refine (l5a1e_totalDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ d.support, d i * B := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hg i ?_)
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨d, MvPolynomial.mem_support_iff.mp hd, hi⟩
      _ = B * ∑ i ∈ d.support, d i := by rw [← Finset.sum_mul, mul_comm]
  exact hprod.trans (Nat.mul_le_mul_left B
    (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hd))

private lemma l5a1e_toK_powY_degree_le (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5a1e_B S V)] (J H : ℕ) (Q : MvPolynomial (Fin S.NN) 𝔽)
    (hZ : ∀ μ ∈ Q.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    (l5a1e_toK S V (S.powY J Q)).totalDegree ≤ J * H := by
  rw [l5a1e_toK_powY]
  have hPdeg : (l5a1e_toK S V Q).totalDegree ≤ H :=
    l5a1e_toK_totalDegree_le S V Q H hZ
  refine (l5a1e_totalDegree_aeval_le_of_vars
    (g := fun k : Fin S.D => (MvPolynomial.X k : MvPolynomial (Fin S.D)
      (FractionRing (l5a1e_B S V))) ^ J) J (l5a1e_toK S V Q) ?_).trans ?_
  · intro i _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hX : (MvPolynomial.X i : MvPolynomial (Fin S.D)
        (FractionRing (l5a1e_B S V))).totalDegree = 1 := by
      simp
    rw [hX, mul_one]
  · exact Nat.mul_le_mul_left J hPdeg

noncomputable def l5a1e_baseLift (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (a : l5a1e_B S V) : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 :=
  Classical.choose (l5a1e_baseMap_surjective S V a)

lemma l5a1e_baseMap_baseLift (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (a : l5a1e_B S V) :
    l5a1e_baseMap S V (l5a1e_baseLift S V a) = a :=
  Classical.choose_spec (l5a1e_baseMap_surjective S V a)

noncomputable def l5a1e_liftNN (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (a : l5a1e_B S V) : MvPolynomial (Fin S.NN) 𝔽 :=
  MvPolynomial.rename (Fin.castAdd S.D) (l5a1e_baseLift S V a)

lemma l5a1e_toB_liftNN (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (a : l5a1e_B S V) :
    l5a1e_toB S V (l5a1e_liftNN S V a) =
      MvPolynomial.C a := by
  rw [l5a1e_liftNN, l5a1e_toB_rename_base, l5a1e_baseMap_baseLift]

/-- `l5a1e_toB` is surjective onto `B[Y] = (𝔽[x]/I(V))[t][Y]`: the base coefficients are hit by
`l5a1e_liftNN` (surjectivity of `l5a1e_baseMap`), and each `Y`-variable is hit by `X (S.iY k)`
(`l5a1e_toB_X_Y`). Used in the `l5b1` generic-fibre argument (`hP0`). -/
private lemma l5a1e_toB_surjective (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Function.Surjective (l5a1e_toB S V) := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨l5a1e_liftNN S V a, l5a1e_toB_liftNN S V a⟩
  | add p r hp hr =>
      obtain ⟨P, hP⟩ := hp
      obtain ⟨R, hR⟩ := hr
      exact ⟨P + R, by rw [map_add, hP, hR]⟩
  | mul_X p k hp =>
      obtain ⟨P, hP⟩ := hp
      exact ⟨P * MvPolynomial.X (S.iY k), by rw [map_mul, hP, l5a1e_toB_X_Y]⟩

noncomputable def l5a1e_monomialY (S : FrobSystem 𝔽)
    (μ : Fin S.D →₀ ℕ) : MvPolynomial (Fin S.NN) 𝔽 :=
  ∏ k : Fin S.D, (MvPolynomial.X (S.iY k) : MvPolynomial (Fin S.NN) 𝔽) ^ μ k

lemma l5a1e_toB_monomialY (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (μ : Fin S.D →₀ ℕ) :
    l5a1e_toB S V (l5a1e_monomialY S μ) = MvPolynomial.monomial μ 1 := by
  classical
  rw [l5a1e_monomialY, map_prod, MvPolynomial.monomial_eq, map_one]
  have hterm : ∀ k : Fin S.D,
      l5a1e_toB S V ((MvPolynomial.X (S.iY k) : MvPolynomial (Fin S.NN) 𝔽) ^ μ k) =
        (MvPolynomial.X k : MvPolynomial (Fin S.D) (l5a1e_B S V)) ^ μ k := by
    intro k
    rw [map_pow, l5a1e_toB_X_Y]
  simp only [hterm]
  rw [one_mul, Finsupp.prod_fintype μ
    (fun n e => (MvPolynomial.X n : MvPolynomial (Fin S.D) (l5a1e_B S V)) ^ e)
    (by intro i; simp)]

lemma l5a1e_isBase_rename_base (S : FrobSystem 𝔽)
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    S.IsBase (MvPolynomial.rename (Fin.castAdd S.D) p) := by
  classical
  intro μ hμ k
  have hinj : Function.Injective (Fin.castAdd S.D : Fin (S.m + (S.h + 1)) → Fin S.NN) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  rw [MvPolynomial.support_rename_of_injective hinj] at hμ
  obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hμ
  rw [Finsupp.mapDomain_notin_range]
  rintro ⟨b, hb⟩
  have h1 : ((S.iY k : Fin S.NN) : ℕ) = S.m + (S.h + 1) + k.1 := rfl
  have h2 : ((Fin.castAdd S.D b : Fin S.NN) : ℕ) = b.1 := rfl
  have hb2 := b.isLt
  omega

lemma l5a1e_monomialY_eq (S : FrobSystem 𝔽) (μ : Fin S.D →₀ ℕ) :
    l5a1e_monomialY S μ =
      MvPolynomial.monomial (Finsupp.mapDomain S.iY μ) (1 : 𝔽) := by
  classical
  rw [← MvPolynomial.rename_monomial S.iY μ 1]
  rw [MvPolynomial.monomial_eq]
  have hμprod : μ.prod (fun n e => (MvPolynomial.X n : MvPolynomial (Fin S.D) 𝔽) ^ e) =
      ∏ k : Fin S.D, (MvPolynomial.X k : MvPolynomial (Fin S.D) 𝔽) ^ μ k := by
    rw [Finsupp.prod_fintype μ
      (fun n e => (MvPolynomial.X n : MvPolynomial (Fin S.D) 𝔽) ^ e)
      (by intro n; simp)]
  rw [hμprod]
  simp only [map_mul, map_one, one_mul, map_prod, map_pow, MvPolynomial.rename_C,
    MvPolynomial.rename_X]
  rfl

lemma l5a1e_clear_denominators (S : FrobSystem 𝔽)
    {V : Set (Fin S.m → M)} (hV : Var.IsIrredOver 𝔽 M V)
    [IsDomain (l5a1e_B S V)]
    {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (Q : MvPolynomial (Fin S.NN) 𝔽) (J Bd : ℕ)
    (G0 : Fin r → MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V)))
    (hG0deg : ∀ i, (G0 i).totalDegree ≤ Bd)
    (hEqK : ∑ i, l5a1e_toK S V (E i) * G0 i =
      l5a1e_toK S V (S.powY J Q)) :
    ∃ (φ : MvPolynomial (Fin S.NN) 𝔽) (g : Fin r → MvPolynomial (Fin S.NN) 𝔽),
      S.IsBase φ ∧
      (∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧
        MvPolynomial.aeval (R := 𝔽) w φ ≠ 0) ∧
      (∀ i, ∀ μ ∈ (g i).support, ∑ k : Fin S.D, μ (S.iY k) ≤ Bd) ∧
      (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
        MvPolynomial.aeval (R := 𝔽) w (φ * S.powY J Q) =
          ∑ i, MvPolynomial.aeval (R := 𝔽) w (g i) *
            MvPolynomial.aeval (R := 𝔽) w (E i)) := by
  classical
  let B := l5a1e_B S V
  let K0 := FractionRing (l5a1e_B S V)
  let Ssupp : Finset (Fin r × (Fin S.D →₀ ℕ)) :=
    Finset.univ.biUnion fun i => (G0 i).support.image fun μ => (i, μ)
  let fcoeff : Fin r × (Fin S.D →₀ ℕ) → K0 := fun p => (G0 p.1).coeff p.2
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) Ssupp fcoeff
  have hbE : ∀ p ∈ Ssupp, ∃ a : B, algebraMap B K0 a = (b : B) • fcoeff p := by
    intro p hp
    rcases hb p hp with ⟨a, ha⟩
    exact ⟨a, ha⟩
  let num : Fin r × (Fin S.D →₀ ℕ) → B := fun p =>
    if hp : p ∈ Ssupp then Classical.choose (hbE p hp) else 0
  have hnum_spec : ∀ p ∈ Ssupp, algebraMap B K0 (num p) = (b : B) • fcoeff p := by
    intro p hp
    simp only [num, dif_pos hp]
    exact Classical.choose_spec (hbE p hp)
  let φ : MvPolynomial (Fin S.NN) 𝔽 := l5a1e_liftNN S V (b : B)
  let g : Fin r → MvPolynomial (Fin S.NN) 𝔽 := fun i =>
    ∑ μ ∈ (G0 i).support,
      l5a1e_liftNN S V (num (i, μ)) * l5a1e_monomialY S μ
  have hφbase : S.IsBase φ := by
    dsimp [φ, l5a1e_liftNN]
    exact l5a1e_isBase_rename_base S _
  have hφwitness : ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧
      MvPolynomial.aeval (R := 𝔽) w φ ≠ 0 := by
    have hb_ne : (b : B) ≠ 0 := by
      have hmem : (b : B) ∈ nonZeroDivisors B := b.2
      exact (mem_nonZeroDivisors_iff_ne_zero).mp hmem
    have hpne : l5a1e_baseMap S V (l5a1e_baseLift S V (b : B)) ≠ 0 := by
      rw [l5a1e_baseMap_baseLift]
      exact hb_ne
    obtain ⟨w, hw, hne⟩ :=
      l5a1e_exists_point_of_baseMap_ne_zero S hV (l5a1e_baseLift S V (b : B)) hpne
    refine ⟨w, hw, ?_⟩
    simpa [φ, l5a1e_liftNN] using hne
  have hgZ : ∀ i, ∀ μ ∈ (g i).support, ∑ k : Fin S.D, μ (S.iY k) ≤ Bd := by
    intro i μ hμ
    have hμ' : μ ∈ (∑ ν ∈ (G0 i).support,
        l5a1e_liftNN S V (num (i, ν)) * l5a1e_monomialY S ν).support := by
      simpa [g] using hμ
    have hsub := MvPolynomial.support_sum (s := (G0 i).support)
      (f := fun ν => l5a1e_liftNN S V (num (i, ν)) * l5a1e_monomialY S ν) hμ'
    rw [Finset.mem_biUnion] at hsub
    obtain ⟨ν, hν, hμν⟩ := hsub
    have hμν' := MvPolynomial.support_mul
      (l5a1e_liftNN S V (num (i, ν))) (l5a1e_monomialY S ν) hμν
    rw [Finset.mem_add] at hμν'
    obtain ⟨a, ha, c, hc, rfl⟩ := hμν'
    have haY : ∀ k : Fin S.D, a (S.iY k) = 0 := by
      have hbase := l5a1e_isBase_rename_base S (l5a1e_baseLift S V (num (i, ν)))
      exact hbase a ha
    have hc_eq : c = Finsupp.mapDomain S.iY ν := by
      have hmono : l5a1e_monomialY S ν =
          MvPolynomial.monomial (Finsupp.mapDomain S.iY ν) (1 : 𝔽) :=
        l5a1e_monomialY_eq S ν
      rw [hmono] at hc
      rw [MvPolynomial.support_monomial] at hc
      simpa using hc
    have hcy : ∑ k : Fin S.D, c (S.iY k) = ∑ k : Fin S.D, ν k := by
      subst hc_eq
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinj : Function.Injective S.iY := by
        intro x y hxy
        apply Fin.ext
        have h' := congrArg Fin.val hxy
        simp [FrobSystem.iY] at h'
        omega
      exact Finsupp.mapDomain_apply_of_injective hinj ν k
    have hνdeg : ∑ k : Fin S.D, ν k ≤ Bd := by
      have hsumν : ν.sum (fun _ e => e) = ∑ k : Fin S.D, ν k := by
        rw [Finsupp.sum_fintype]
        intro; rfl
      rw [← hsumν]
      exact (MvPolynomial.le_totalDegree hν).trans (hG0deg i)
    calc ∑ k : Fin S.D, (a + c) (S.iY k)
        = ∑ k : Fin S.D, (a (S.iY k) + c (S.iY k)) := rfl
      _ = ∑ k : Fin S.D, c (S.iY k) := by
          refine Finset.sum_congr rfl fun k _ => by rw [haY k, zero_add]
      _ = ∑ k : Fin S.D, ν k := hcy
      _ ≤ Bd := hνdeg
  have htoB_coeff : ∀ (i : Fin r) (μ : Fin S.D →₀ ℕ),
      (l5a1e_toB S V (g i)).coeff μ =
        if hμ : μ ∈ (G0 i).support then num (i, μ) else 0 := by
    intro i μ
    have hg_toB : l5a1e_toB S V (g i) =
        ∑ ν ∈ (G0 i).support,
          MvPolynomial.C (num (i, ν)) * MvPolynomial.monomial ν (1 : B) := by
      dsimp [g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul, l5a1e_toB_liftNN, l5a1e_toB_monomialY, MvPolynomial.C_eq_algebraMap]
    rw [hg_toB, MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ (G0 i).support
    · rw [dif_pos hμ, Finset.sum_eq_single μ]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro ν hν hνne
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg]
        · simp
        · rintro rfl
          exact hνne rfl
      · intro h; exact absurd hμ h
    · rw [dif_neg hμ]
      refine Finset.sum_eq_zero fun ν hν => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg]
      · simp
      · intro hνμ
        subst hνμ
        exact hμ hν
  have hg_toK : ∀ i, l5a1e_toK S V (g i) =
      algebraMap B K0 (b : B) • G0 i := by
    intro i
    rw [l5a1e_toK_eq_map_toB]
    ext μ
    rw [MvPolynomial.coeff_map, htoB_coeff]
    rw [MvPolynomial.coeff_smul]
    by_cases hμ : μ ∈ (G0 i).support
    · rw [dif_pos hμ]
      have hnum := hnum_spec (i, μ) (by
        dsimp [Ssupp]
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨μ, hμ, rfl⟩⟩)
      simp only [fcoeff] at hnum
      rw [hnum, Algebra.smul_def, smul_eq_mul]
    · rw [dif_neg hμ, map_zero]
      have hcoeff0 : (G0 i).coeff μ = 0 := Finsupp.notMem_support_iff.mp hμ
      rw [hcoeff0, smul_zero]
  have hφK : l5a1e_toK S V φ =
      MvPolynomial.C (algebraMap B K0 (b : B)) := by
    rw [l5a1e_toK_eq_map_toB, show l5a1e_toB S V φ = MvPolynomial.C (b : B) from
      l5a1e_toB_liftNN S V (b : B), MvPolynomial.map_C]
  have hPzero : l5a1e_toK S V (φ * S.powY J Q - ∑ i, E i * g i) = 0 := by
    rw [map_sub, map_mul, map_sum, hφK]
    simp_rw [map_mul, hg_toK]
    have hα : algebraMap B K0 (b : B) •
        l5a1e_toK S V (S.powY J Q) =
        MvPolynomial.C (algebraMap B K0 (b : B)) *
          l5a1e_toK S V (S.powY J Q) := by
      rw [MvPolynomial.smul_eq_C_mul]
    have hsum : ∑ i : Fin r, l5a1e_toK S V (E i) *
        (algebraMap B K0 (b : B) • G0 i) =
        algebraMap B K0 (b : B) •
          ∑ i : Fin r, l5a1e_toK S V (E i) * G0 i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
    rw [← hα, hsum, hEqK, sub_self]
  have hPtoB : l5a1e_toB S V (φ * S.powY J Q - ∑ i, E i * g i) = 0 := by
    have hmap0 : MvPolynomial.map (algebraMap B K0)
        (l5a1e_toB S V (φ * S.powY J Q - ∑ i, E i * g i)) = 0 := by
      rw [← l5a1e_toK_eq_map_toB]
      exact hPzero
    exact (MvPolynomial.map_injective (algebraMap B K0)
      (IsFractionRing.injective B K0)) (by rw [map_zero]; exact hmap0)
  refine ⟨φ, g, hφbase, hφwitness, hgZ, ?_⟩
  intro w hw
  let P : MvPolynomial (Fin S.NN) 𝔽 := φ * S.powY J Q - ∑ i, E i * g i
  have hPzeroW : MvPolynomial.aeval (R := 𝔽) w P = 0 := by
    have h0 : l5a1e_evalZ S V w hw (l5a1e_toB S V P) = 0 := by
      rw [show l5a1e_toB S V P = 0 from hPtoB, map_zero]
    rw [l5a1e_evalZ_toB S V w hw P] at h0
    exact h0
  change MvPolynomial.aeval (R := 𝔽) w (φ * S.powY J Q - ∑ i, E i * g i) = 0 at hPzeroW
  rw [map_sub, map_sum] at hPzeroW
  have hsum_mul : ∑ i : Fin r, MvPolynomial.aeval (R := 𝔽) w (E i * g i) =
      ∑ i : Fin r, MvPolynomial.aeval (R := 𝔽) w (E i) *
        MvPolynomial.aeval (R := 𝔽) w (g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
  rw [hsum_mul] at hPzeroW
  have heq := sub_eq_zero.mp hPzeroW
  rw [heq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

private lemma l5a1e_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := l5a1e_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      calc n + 1 ≤ 2 ^ n + 1 := Nat.succ_le_succ ih
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left hpos _
        _ = 2 ^ (n + 1) := by ring

private lemma l5a1e_exists_pow_ge {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∃ k : ℕ, M ≤ p ^ k := by
  refine ⟨M, ?_⟩
  exact (l5a1e_le_two_pow M).trans (pow_le_pow_left₀ (by norm_num) hp M)

private lemma l5a1e_choose_bound {NN H dV : ℕ} (hNN : 1 ≤ NN) :
    (H + NN).choose NN ≤ (dV + H + 2) ^ (NN * NN + NN) := by
  let base := dV + H + 2
  have hbase2 : 2 ≤ base := by dsimp [base]; omega
  have hHN : H + NN ≤ NN * base := by
    have hb : H + 2 ≤ base := by dsimp [base]; omega
    have h1 : H + NN ≤ NN * (H + 2) := by
      have : (NN - 1) * H + NN ≥ 0 := by positivity
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left NN hb)
  calc (H + NN).choose NN ≤ (H + NN) ^ NN := Nat.choose_le_pow (H + NN) NN
    _ ≤ (NN * base) ^ NN := pow_le_pow_left₀ (Nat.zero_le _) hHN NN
    _ = NN ^ NN * base ^ NN := by rw [Nat.mul_pow]
    _ ≤ (base ^ NN) ^ NN * base ^ NN := by
        refine Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) ?_ NN)
        exact (l5a1e_le_two_pow NN).trans (pow_le_pow_left₀ (by norm_num) hbase2 NN)
    _ = base ^ (NN * NN + NN) := by
        rw [← pow_mul, ← pow_add, add_comm]

lemma l5a1e_degZ_le_totalDegree (S : FrobSystem 𝔽) {P : MvPolynomial (Fin S.NN) 𝔽}
    {μ : Fin S.NN →₀ ℕ} (hμ : μ ∈ P.support) :
    (∑ k : Fin S.D, μ (S.iY k)) ≤ P.totalDegree := by
  classical
  have hinj : Function.Injective S.iY := by
    intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    simpa [FrobSystem.iY] using h'
  have himg : (∑ j ∈ Finset.univ.image S.iY, μ j) = ∑ k : Fin S.D, μ (S.iY k) := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact hinj h
  have h1 : (∑ k : Fin S.D, μ (S.iY k)) ≤ ∑ j : Fin S.NN, μ j := by
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro j _; exact Finset.mem_univ j)
      (by intro j _ _; exact Nat.zero_le _)
  have h2 : (∑ j : Fin S.NN, μ j) = μ.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype]
    intro i
    rfl
  exact h1.trans (h2.trans_le (MvPolynomial.le_totalDegree hμ))

/-- L5-a1 helper 1 (paper `lem:vertical`, paragraph 3, (EN)). Effective Nullstellensatz for the
fixed equations of `W` (`Var.effective_nullstellensatz`) and a power `J` of `p` above its exponent,
with the `J`-th root trick over the perfect closure of `𝖥`. Output: `J`, the equations `F` and the
multiplier bound `Bd`, all polynomially bounded, such that every `Q` of `Z`-degree `≤ H` with
`Q(Y^{[J]}) ∈ I(W)` satisfies `Rel`. SORRIED (statement only). -/
theorem l5a1_EN_relation (S : FrobSystem 𝔽) : ∃ K₁ : ℕ, ∀ (V : Set (Fin S.m → M))
    (W : Set (Fin S.NN → M)) (dV H J₀ : ℕ),
    Var.IsIrredOver 𝔽 M V → Var.IsIrredOver 𝔽 M W →
    (∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) →
    Var.deg V ≤ (dV : ℕ∞) → Var.deg W ≤ (H : ℕ∞) →
    J₀ ≤ dV + H + 2 →
    ∃ (J r Bd : ℕ) (F : Fin r → MvPolynomial (Fin S.NN) 𝔽),
      (∃ k : ℕ, J = ringChar 𝔽 ^ k) ∧ J₀ ≤ J ∧ J ≤ (dV + H + 2) ^ K₁ ∧
      r ≤ (dV + H + 2) ^ K₁ ∧ Bd ≤ (dV + H + 2) ^ K₁ ∧
      (∀ i, (F i).totalDegree ≤ (dV + H + 2) ^ K₁) ∧ (∀ i, ∀ w ∈ W, aeval w (F i) = 0) ∧
      ∀ Q : MvPolynomial (Fin S.NN) 𝔽, (∀ μ ∈ Q.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) →
        S.powY J Q ∈ vanishingIdeal 𝔽 W → l5a1_Rel S V F J Bd Q := by
  classical
  let p := ringChar 𝔽
  obtain ⟨Ce, hEN⟩ := Var.effective_nullstellensatz S.D
  let K₁ := S.NN * S.NN + S.NN + p + Ce + 3
  refine ⟨K₁, ?_⟩
  intro V W dV H J₀ hV hW hproj hdegV hdegW hJ₀
  let base := dV + H + 2
  have hbase2 : 2 ≤ base := by dsimp [base]; omega
  have hbase1 : 1 ≤ base := by omega
  have hNN : 1 ≤ S.NN := by
    have := S.hm
    simp only [FrobSystem.NN]
    omega
  obtain ⟨r, E, hrle, hEvan, hEdeg, hWzero⟩ :=
    l5a1e_equations (V := V) (dV := dV) (H := H) S hW hdegW
  have hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  haveI hAdom : IsDomain (l5a1e_A S V) := Ideal.Quotient.isDomain _
  haveI hBdom : IsDomain (l5a1e_B S V) := inferInstance
  haveI hFactp : Fact p.Prime := ⟨CharP.char_is_prime 𝔽 p⟩
  have hp2 : 2 ≤ p := hFactp.out.two_le
  letI hCharF : CharP 𝔽 p := inferInstance
  let K0 := FractionRing (l5a1e_B S V)
  let Ω := AlgebraicClosure K0
  haveI hCharK0 : CharP K0 p :=
    (RingHom.charP_iff_charP (algebraMap 𝔽 K0) p).mp inferInstance
  haveI hAlgClosedΩ : IsAlgClosed Ω := inferInstance
  haveI hCharΩ : CharP Ω p :=
    (RingHom.charP_iff_charP (algebraMap K0 Ω) p).mp hCharK0
  haveI hPerfΩ : PerfectRing Ω p := inferInstance
  let D0 := max 1 H
  have hD0pos : 1 ≤ D0 := le_max_left _ _
  have hD0le : D0 ≤ base := max_le (by omega) (by omega)
  let Sbd := max (D0 ^ Ce) J₀
  have hSbdpos : 1 ≤ Sbd :=
    le_trans (Nat.one_le_pow Ce D0 hD0pos) (le_max_left _ _)
  have hex : ∃ k : ℕ, Sbd ≤ p ^ k := l5a1e_exists_pow_ge hp2 Sbd
  let k := Nat.find hex
  have hJge : Sbd ≤ p ^ k := Nat.find_spec hex
  let J := p ^ k
  have hJpos : 0 < J := pow_pos (by omega) k
  have hJle : J ≤ p * Sbd := by
    by_cases hk0 : k = 0
    · have hk1 : J = 1 := by dsimp [J]; rw [hk0]; simp
      rw [hk1]
      exact Nat.mul_pos (by omega) hSbdpos
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hmin : ¬ Sbd ≤ p ^ (k - 1) := Nat.find_min hex (by omega)
      have hlt : p ^ (k - 1) < Sbd := Nat.lt_of_not_ge hmin
      have hk : k = (k - 1) + 1 := by omega
      calc J = p ^ k := rfl
        _ = p ^ ((k - 1) + 1) := congrArg (fun n : ℕ => p ^ n) hk
        _ = p * p ^ (k - 1) := by rw [pow_succ, mul_comm]
        _ ≤ p * Sbd := Nat.mul_le_mul_left p (le_of_lt hlt)
  let Bd := Sbd + J * H
  let Mdeg := Bd + H
  let σ : Ω →+* Ω := (iterateFrobeniusEquiv Ω p k).symm.toRingHom
  have hσ : ∀ a : Ω, (σ a) ^ (p ^ k) = a := by
    intro a
    have hh := (iterateFrobeniusEquiv Ω p k).apply_symm_apply a
    have hh' : (iterateFrobeniusEquiv Ω p k) (σ a) = a := hh
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hh'
    exact hh'
  let mapΩ : MvPolynomial (Fin S.D) K0 →+* MvPolynomial (Fin S.D) Ω :=
    MvPolynomial.map (algebraMap K0 Ω)
  let Fi : Fin r → MvPolynomial (Fin S.D) K0 := fun i => l5a1e_toK S V (E i)
  have hEzd : ∀ i, ∀ μ ∈ (E i).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H := by
    intro i μ hμ
    exact (l5a1e_degZ_le_totalDegree S hμ).trans (hEdeg i)
  have hFideg : ∀ i, (Fi i).totalDegree ≤ H := fun i =>
    l5a1e_toK_totalDegree_le S V (E i) H (hEzd i)
  have hFmdeg : ∀ i, (mapΩ (Fi i)).totalDegree ≤ H := fun i =>
    (l5a1e_totalDegree_map_le (algebraMap K0 Ω) (Fi i)).trans (hFideg i)
  have hFidegD0 : ∀ i, (mapΩ (Fi i)).totalDegree ≤ D0 := fun i =>
    (hFmdeg i).trans (le_max_right 1 H)
  have hD0C_le : D0 ^ Ce ≤ base ^ (Ce + 1) :=
    (pow_le_pow_left₀ (Nat.zero_le _) hD0le Ce).trans
      (Nat.pow_le_pow_right hbase1 (by omega))
  have hJ₀_le : J₀ ≤ base ^ (Ce + 1) := by
    have hJ0base : J₀ ≤ base := by simpa [base] using hJ₀
    calc J₀ ≤ base := hJ0base
      _ = base ^ 1 := (pow_one base).symm
      _ ≤ base ^ (Ce + 1) := Nat.pow_le_pow_right hbase1 (by omega)
  have hSbdle : Sbd ≤ base ^ (Ce + 1) := max_le hD0C_le hJ₀_le
  have hp_le : p ≤ base ^ p :=
    (l5a1e_le_two_pow p).trans (pow_le_pow_left₀ (by norm_num) hbase2 p)
  have hHle : H ≤ base ^ K₁ := by
    calc H ≤ base := by dsimp [base]; omega
      _ = base ^ 1 := (pow_one base).symm
      _ ≤ base ^ K₁ := Nat.pow_le_pow_right hbase1 (by dsimp [K₁]; omega)
  refine ⟨J, r, Bd, E, ⟨k, rfl⟩, le_trans (le_max_right _ _) hJge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- J bound
    calc J ≤ p * Sbd := hJle
      _ ≤ base ^ p * base ^ (Ce + 1) := Nat.mul_le_mul hp_le hSbdle
      _ = base ^ (p + (Ce + 1)) := (pow_add base p (Ce + 1)).symm
      _ = base ^ (p + Ce + 1) := by rw [Nat.add_assoc]
      _ ≤ base ^ K₁ := Nat.pow_le_pow_right hbase1 (by dsimp [K₁]; omega)
  · -- r bound
    calc r ≤ (H + S.NN).choose S.NN := hrle
      _ ≤ base ^ (S.NN * S.NN + S.NN) := by
        simpa [base] using l5a1e_choose_bound (NN := S.NN) (H := H) (dV := dV) hNN
      _ ≤ base ^ K₁ := Nat.pow_le_pow_right hbase1 (by dsimp [K₁]; omega)
  · -- Bd bound
    have hSbd_le_pow : Sbd ≤ base ^ (p + Ce + 2) :=
      hSbdle.trans (Nat.pow_le_pow_right hbase1 (by omega))
    have hJH_le : J * H ≤ base ^ (p + Ce + 2) := by
      calc J * H ≤ (p * Sbd) * base := Nat.mul_le_mul hJle (by dsimp [base]; omega)
        _ = p * (Sbd * base) := by ring
        _ ≤ base ^ p * (base ^ (Ce + 1) * base) :=
          Nat.mul_le_mul hp_le (Nat.mul_le_mul hSbdle le_rfl)
        _ = base ^ (p + Ce + 2) := by
          rw [show p + Ce + 2 = p + (Ce + 1) + 1 by omega, pow_add, pow_add, pow_one]
          ring
    have hsum_le : Bd ≤ 2 * base ^ (p + Ce + 2) := by
      dsimp [Bd]
      calc Sbd + J * H ≤ base ^ (p + Ce + 2) + base ^ (p + Ce + 2) :=
            Nat.add_le_add hSbd_le_pow hJH_le
        _ = 2 * base ^ (p + Ce + 2) := by ring
    have hdouble : 2 * base ^ (p + Ce + 2) ≤ base ^ (p + Ce + 3) := by
      calc 2 * base ^ (p + Ce + 2) ≤ base * base ^ (p + Ce + 2) :=
            Nat.mul_le_mul_right _ hbase2
        _ = base ^ (p + Ce + 3) := by
            rw [show p + Ce + 3 = (p + Ce + 2) + 1 by omega, pow_succ]
            ring
    calc Bd ≤ 2 * base ^ (p + Ce + 2) := hsum_le
      _ ≤ base ^ (p + Ce + 3) := hdouble
      _ ≤ base ^ K₁ := Nat.pow_le_pow_right hbase1 (by dsimp [K₁]; omega)
  · -- E degree bound
    intro i
    exact (hEdeg i).trans hHle
  · intro i w hw
    exact MvPolynomial.mem_vanishingIdeal_iff.mp (hEvan i) w hw
  · -- Rel for Q
    intro Q hQz hQmem
    let T : MvPolynomial (Fin S.D) K0 := l5a1e_toK S V (S.powY J Q)
    have hTdeg : T.totalDegree ≤ J * H :=
      l5a1e_toK_powY_degree_le S V J H Q hQz
    let P : MvPolynomial (Fin S.D) Ω :=
      MvPolynomial.map σ (mapΩ (l5a1e_toK S V Q))
    have hQdeg : (l5a1e_toK S V Q).totalDegree ≤ H :=
      l5a1e_toK_totalDegree_le S V Q H hQz
    have hmapQdeg : (mapΩ (l5a1e_toK S V Q)).totalDegree ≤ H :=
      (l5a1e_totalDegree_map_le (algebraMap K0 Ω) (l5a1e_toK S V Q)).trans hQdeg
    have hPdeg : P.totalDegree ≤ H :=
      (l5a1e_totalDegree_map_le σ (mapΩ (l5a1e_toK S V Q))).trans hmapQdeg
    have hPdegD0 : P.totalDegree ≤ D0 := hPdeg.trans (le_max_right 1 H)
    have hnat : ∀ q : MvPolynomial (Fin S.D) K0,
        MvPolynomial.aeval (R := Ω)
          (fun i : Fin S.D => (MvPolynomial.X i : MvPolynomial (Fin S.D) Ω) ^ J)
          (mapΩ q) =
        mapΩ (MvPolynomial.aeval (R := K0)
          (fun i : Fin S.D => (MvPolynomial.X i : MvPolynomial (Fin S.D) K0) ^ J) q) := by
      intro q
      let gK : Fin S.D → MvPolynomial (Fin S.D) K0 := fun i => MvPolynomial.X i ^ J
      let gΩ : Fin S.D → MvPolynomial (Fin S.D) Ω := fun i => MvPolynomial.X i ^ J
      have hcomp : (MvPolynomial.aeval (R := Ω) gΩ).toRingHom.comp mapΩ =
          mapΩ.comp (MvPolynomial.aeval (R := K0) gK).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [mapΩ, gK, gΩ]
        · intro i
          simp [mapΩ, gK, gΩ]
      exact DFunLike.congr_fun hcomp q
    have hPpow : P ^ J = mapΩ T := by
      have hm := l5a1e_map_pow_frobenius p k σ hσ
        (mapΩ (l5a1e_toK S V Q))
      dsimp [P, J]
      rw [hm]
      have hn := hnat (l5a1e_toK S V Q)
      rw [hn]
      apply congrArg mapΩ
      dsimp [T]
      exact (l5a1e_toK_powY S V J Q).symm
    have hvan : ∀ x : Fin S.D → Ω,
        (∀ i, MvPolynomial.aeval (R := Ω) x (mapΩ (Fi i)) = 0) →
          MvPolynomial.aeval (R := Ω) x P = 0 := by
      intro x hx
      have hx' : ∀ i, MvPolynomial.aeval (R := Ω) x (mapΩ (Fi i)) = 0 := hx
      have hv := l5a1e_toK_vanish_zeroLocus S V hEdeg hWzero
        (S.powY J Q) hQmem x hx'
      have hpow : (MvPolynomial.aeval (R := Ω) x P) ^ J = 0 := by
        rw [← map_pow, hPpow]
        exact hv
      exact (pow_eq_zero_iff (Nat.ne_of_gt hJpos)).mp hpow
    obtain ⟨e, he1, hele, G, hGdeg, hENeq⟩ :=
      hEN Ω Ω r D0 hD0pos (fun i => mapΩ (Fi i)) P hFidegD0 hPdegD0 hvan
    have heJ : e ≤ J := (hele.trans (le_max_left _ _)).trans hJge
    let Gt : Fin r → MvPolynomial (Fin S.D) Ω := fun i => G i * P ^ (J - e)
    have hGtdeg : ∀ i, (Gt i).totalDegree ≤ Bd := by
      intro i
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hpowdeg : (P ^ (J - e)).totalDegree ≤ (J - e) * H :=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hPdeg)
      have hG : (G i).totalDegree ≤ Sbd := (hGdeg i).trans (le_max_left _ _)
      have hsum : (G i).totalDegree + (P ^ (J - e)).totalDegree ≤ Sbd + J * H := by
        have h1 : (J - e) * H ≤ J * H := Nat.mul_le_mul_right H (Nat.sub_le J e)
        omega
      exact hsum
    have hEqT : ∑ i, mapΩ (Fi i) * Gt i = mapΩ T := by
      have h1 : P ^ J = P ^ e * P ^ (J - e) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : P ^ e * P ^ (J - e) =
          (∑ i, G i * mapΩ (Fi i)) * P ^ (J - e) := by rw [hENeq]
      have h3 : (∑ i, G i * mapΩ (Fi i)) * P ^ (J - e) =
          ∑ i, mapΩ (Fi i) * (G i * P ^ (J - e)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      calc ∑ i, mapΩ (Fi i) * Gt i
          = (∑ i, G i * mapΩ (Fi i)) * P ^ (J - e) := h3.symm
        _ = P ^ e * P ^ (J - e) := by rw [← hENeq]
        _ = P ^ J := h1.symm
        _ = mapΩ T := hPpow
    have hsol : ∃ G' : Fin r → MvPolynomial (Fin S.D) Ω,
        (∀ i, (G' i).totalDegree ≤ Bd) ∧
        ∑ i, MvPolynomial.map (algebraMap K0 Ω) (Fi i) * G' i =
          MvPolynomial.map (algebraMap K0 Ω) T :=
      ⟨Gt, hGtdeg, hEqT⟩
    obtain ⟨G0, hG0deg, hEqK⟩ := l5a1e_poly_descent (K := K0) (L := Ω)
      (D := S.D) (r := r) (Hf := H) (Bd := Bd) (Mdeg := Mdeg) Fi hFideg
      (by dsimp [Mdeg, Bd]; omega) T (by dsimp [Mdeg, Bd]; omega) hsol
    obtain ⟨φ, g, hφbase, hφw, hgdeg, hgeval⟩ := l5a1e_clear_denominators S hV
      E Q J Bd G0 hG0deg (by simpa [T] using hEqK)
    exact ⟨φ, hφbase, hφw, g, hgdeg, hgeval⟩


private lemma totalDegree_sum_le_of_forall_le_vert {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) {M : ℕ}
    (hM : ∀ i ∈ s, (f i).totalDegree ≤ M) :
    (∑ i ∈ s, f i).totalDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      exact max_le (hM a (Finset.mem_insert_self a s))
        (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_prod_le_vert {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

lemma totalDegree_det_le_vert {n k d : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F))
    (hd : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ k * d := by
  classical
  rw [Matrix.det_apply']
  refine totalDegree_sum_le_of_forall_le_vert Finset.univ _ ?_
  intro σ _
  have hterm : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F) =
      MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : F) := by simp
  rw [hterm]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc : (MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : F)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hc, zero_add]
  refine (totalDegree_prod_le_vert Finset.univ (fun i => M (σ i) i)).trans ?_
  calc (∑ i : Fin k, (M (σ i) i).totalDegree)
      ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hd (σ i) i
    _ = k * d := by simp

set_option maxHeartbeats 4000000 in
theorem l5a1b_cramer_mod_gen {n : ℕ} {r s d : ℕ}
    (A : Matrix (Fin r) (Fin s) (MvPolynomial (Fin n) 𝔽))
    (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (𝔭 : Ideal (MvPolynomial (Fin n) 𝔽)) [𝔭.IsPrime] :
    let R := MvPolynomial (Fin n) 𝔽
    let K := FractionRing (R ⧸ 𝔭)
    let Abar : Matrix (Fin r) (Fin s) K :=
      A.map (fun x => algebraMap (R ⧸ 𝔭) K (Ideal.Quotient.mk 𝔭 x))
    let ρ := Abar.rank
    ∃ (φ : R) (v : Fin (s - ρ) → Fin s → R),
      φ ∉ 𝔭 ∧ φ.totalDegree ≤ ρ * d ∧
      (∀ k i, (v k i).totalDegree ≤ (ρ + 1) * d) ∧
      (∀ k i, A.mulVec (v k) i ∈ 𝔭) ∧
      (∀ c : Fin s → R, (∀ i, A.mulVec c i ∈ 𝔭) →
        ∃ lam : Fin (s - ρ) → R, ∀ i, φ * c i - ∑ k, lam k * v k i ∈ 𝔭) := by
  classical
  let R := MvPolynomial (Fin n) 𝔽
  let Rbar := R ⧸ 𝔭
  let K := FractionRing Rbar
  let q : R →+* K := (algebraMap Rbar K).comp (Ideal.Quotient.mk 𝔭)
  let Abar : Matrix (Fin r) (Fin s) K := A.map q
  let ρ := Abar.rank
  obtain ⟨R0, C0, hΔ, hspan⟩ := Var.exists_nonzero_maximal_minor Abar
  let B : Matrix (Fin ρ) (Fin ρ) R := A.submatrix R0 C0
  let φ : R := B.det
  have hqker : ∀ x : R, q x = 0 ↔ x ∈ 𝔭 := by
    intro x
    constructor
    · intro hx
      have h1 : algebraMap Rbar K (Ideal.Quotient.mk 𝔭 x) = 0 := hx
      have h2 : Ideal.Quotient.mk 𝔭 x = 0 :=
        (IsFractionRing.injective Rbar K) (by simpa using h1)
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
    · intro hx
      have h2 : Ideal.Quotient.mk 𝔭 x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      change (algebraMap Rbar K) (Ideal.Quotient.mk 𝔭 x) = 0
      rw [h2, map_zero]
  have hqφ : q φ = (Abar.submatrix R0 C0).det := by
    dsimp [φ, B]
    rw [RingHom.map_det]
    congr 1
  have hφ_notMem : φ ∉ 𝔭 := by
    intro hmem
    have hqzero : q φ = 0 := (hqker φ).mpr hmem
    rw [hqφ] at hqzero
    exact hΔ hqzero
  have hφbar_ne : q φ ≠ 0 := fun h0 => hφ_notMem ((hqker φ).mp h0)
  have hφ_deg : φ.totalDegree ≤ ρ * d := by
    dsimp [φ]
    exact totalDegree_det_le_vert B (fun i j => hA (R0 i) (C0 j))
  let comp := {j : Fin s // j ∉ Set.range C0}
  let eRange : {j : Fin s // j ∈ Set.range C0} ≃ Fin ρ :=
  { toFun := fun j => Classical.choose j.2
    invFun := fun q => ⟨C0 q, ⟨q, rfl⟩⟩
    left_inv := fun j => Subtype.ext (Classical.choose_spec j.2)
    right_inv := fun q => by
      apply C0.injective
      exact Classical.choose_spec (show C0 q ∈ Set.range C0 from ⟨q, rfl⟩) }
  have hcardRange : Fintype.card {j : Fin s // j ∈ Set.range C0} = ρ := by
    rw [Fintype.card_congr eRange, Fintype.card_fin]
  have hcardComp : Fintype.card comp = s - ρ := by
    have h := Fintype.card_subtype_compl (p := fun j : Fin s => j ∈ Set.range C0)
    rw [h, hcardRange, Fintype.card_fin]
  let eComp : Fin (s - ρ) ≃ comp := (Fintype.equivFinOfCardEq hcardComp).symm
  let col : Fin (s - ρ) → Fin s := fun k => (eComp k).1
  have hcol_not : ∀ k, col k ∉ Set.range C0 := fun k => (eComp k).2
  have hcol_surj : ∀ i (hi : i ∉ Set.range C0), ∃ k, col k = i := by
    intro i hi
    obtain ⟨k, hk⟩ := eComp.surjective ⟨i, hi⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hcol_inj : Function.Injective col := by
    intro x y hxy
    apply eComp.injective
    exact Subtype.ext hxy
  let colVec : Fin (s - ρ) → Fin ρ → R := fun k p => A (R0 p) (col k)
  let w : Fin (s - ρ) → Fin ρ → R := fun k q' =>
    -(B.adjugate.mulVec (colVec k) q')
  let v : Fin (s - ρ) → Fin s → R := fun k i =>
    if h : ∃ q', C0 q' = i then w k (Classical.choose h)
    else if i = col k then φ else 0
  have hv_piv : ∀ k q', v k (C0 q') = w k q' := by
    intro k q'
    have h : ∃ q'', C0 q'' = C0 q' := ⟨q', rfl⟩
    dsimp [v]
    rw [dif_pos h]
    have hch : Classical.choose h = q' := C0.injective (Classical.choose_spec h)
    rw [hch]
  have hv_diag : ∀ k, v k (col k) = φ := by
    intro k
    have hnot : ¬ ∃ q', C0 q' = col k := by
      rintro ⟨q', hq'⟩
      exact hcol_not k ⟨q', hq'⟩
    dsimp [v]
    rw [dif_neg hnot]
    simp
  have hv_other : ∀ k i, i ∉ Set.range C0 → i ≠ col k → v k i = 0 := by
    intro k i hi hne
    have hnot : ¬ ∃ q', C0 q' = i := by
      rintro ⟨q', hq'⟩
      exact hi ⟨q', hq'⟩
    dsimp [v]
    rw [dif_neg hnot]
    simp [hne]
  have hw_deg : ∀ k q', (w k q').totalDegree ≤ ρ * d := by
    intro k q'
    have hwq : w k q' = -(B.updateCol q' (colVec k)).det := by
      dsimp [w]
      congr 1
      rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    rw [hwq, MvPolynomial.totalDegree_neg]
    refine totalDegree_det_le_vert (B.updateCol q' (colVec k)) ?_
    intro i l
    by_cases hl : l = q'
    · subst hl
      rw [Matrix.updateCol_self]
      exact hA (R0 i) (col k)
    · rw [Matrix.updateCol_ne hl]
      exact hA (R0 i) (C0 l)
  have hv_deg : ∀ k i, (v k i).totalDegree ≤ (ρ + 1) * d := by
    intro k i
    have hle : ρ * d ≤ (ρ + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ ρ)
    by_cases hi : ∃ q', C0 q' = i
    · dsimp [v]
      rw [dif_pos hi]
      exact (hw_deg k _).trans hle
    · dsimp [v]
      rw [dif_neg hi]
      by_cases hci : i = col k
      · rw [if_pos hci]
        exact hφ_deg.trans hle
      · rw [if_neg hci]
        exact Nat.zero_le _
  have hBw : ∀ k, B.mulVec (w k) = - (φ • colVec k) := by
    intro k
    dsimp [w]
    change B.mulVec (-(B.adjugate.mulVec (colVec k))) = -(φ • colVec k)
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsum_v : ∀ (row : Fin s → R) (k : Fin (s - ρ)),
      (∑ i : Fin s, row i * v k i) =
        (∑ q' : Fin ρ, row (C0 q') * w k q') + row (col k) * φ := by
    intro row k
    let S : Finset (Fin s) := Finset.univ.image C0 ∪ {col k}
    have hzero : ∀ i, i ∈ Finset.univ → i ∉ S → row i * v k i = 0 := by
      intro i _ hi
      have hi1 : i ∉ Set.range C0 := by
        intro hrange
        obtain ⟨q', hq'⟩ := hrange
        have hmem : i ∈ Finset.univ.image C0 := by
          rw [Finset.mem_image]
          exact ⟨q', Finset.mem_univ _, hq'⟩
        exact hi (Finset.mem_union_left _ hmem)
      have hi2 : i ≠ col k := by
        intro h
        exact hi (Finset.mem_union_right _ (by simp [h]))
      rw [hv_other k i hi1 hi2, mul_zero]
    have hSsub : S ⊆ Finset.univ := Finset.subset_univ _
    have hsumS : (∑ i : Fin s, row i * v k i) = ∑ i ∈ S, row i * v k i :=
      (Finset.sum_subset hSsub hzero).symm
    have hdisj : Disjoint ((Finset.univ : Finset (Fin ρ)).image C0) {col k} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨q', _, hq'⟩ := hmem
      exact hcol_not k ⟨q', hq'⟩
    have hsum_img :
        (∑ i ∈ Finset.univ.image C0, row i * v k i) =
          ∑ q' : Fin ρ, row (C0 q') * w k q' := by
      rw [Finset.sum_image (fun x _ y _ hxy => C0.injective hxy)]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hv_piv k q']
    calc
      (∑ i : Fin s, row i * v k i) = ∑ i ∈ S, row i * v k i := hsumS
      _ = (∑ i ∈ Finset.univ.image C0, row i * v k i) + row (col k) * v k (col k) := by
            dsimp [S]
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ = (∑ q' : Fin ρ, row (C0 q') * w k q') + row (col k) * φ := by
            rw [hsum_img, hv_diag k]
  have hrowp : ∀ k (p : Fin ρ), (A.mulVec (v k)) (R0 p) = 0 := by
    intro k p
    change (∑ i : Fin s, A (R0 p) i * v k i) = 0
    rw [hsum_v (fun i => A (R0 p) i) k]
    have hbwp := congrFun (hBw k) p
    have hbwp' : (∑ q' : Fin ρ, A (R0 p) (C0 q') * w k q') =
        -(φ * colVec k p) := by
      have h1 : (B.mulVec (w k)) p = ∑ q' : Fin ρ, B p q' * w k q' := rfl
      rw [h1] at hbwp
      simpa [Pi.smul_apply, smul_eq_mul, B, colVec] using hbwp
    rw [hbwp']
    change -(φ * colVec k p) + colVec k p * φ = 0
    rw [mul_comm (colVec k p) φ]
    ring
  have hrow_other : ∀ k (i : Fin r), i ∉ Set.range R0 → (A.mulVec (v k)) i ∈ 𝔭 := by
    intro k i hi
    apply (hqker _).mp
    have hqval : q ((A.mulVec (v k)) i) =
        (Abar.mulVec (fun j => q (v k j))) i := by
      have h := RingHom.map_mulVec q A (v k) i
      simpa [Abar, Function.comp_def] using h
    rw [hqval]
    have hpiv : ∀ p : Fin ρ, (Abar.mulVec (fun j => q (v k j))) (R0 p) = 0 := by
      intro p
      have h := RingHom.map_mulVec q A (v k) (R0 p)
      have hq0 : q ((A.mulVec (v k)) (R0 p)) = 0 := by rw [hrowp k p, map_zero]
      rw [hq0] at h
      simpa [Abar, Function.comp_def] using h.symm
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan i)
    have hdot : (Abar.mulVec (fun j => q (v k j))) i = 0 := by
      change (∑ x, Abar i x * q (v k x)) = 0
      have hrowx : ∀ x, Abar i x = ∑ i_1, α i_1 * Abar (R0 i_1) x := by
        intro x
        have h := congrFun hα x
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
      have hzero : ∀ i_1, (∑ x, Abar (R0 i_1) x * q (v k x)) = 0 := by
        intro i_1
        have h := hpiv i_1
        simpa [Matrix.mulVec, dotProduct] using h
      calc
        (∑ x, Abar i x * q (v k x))
            = ∑ x, ∑ i_1, α i_1 * Abar (R0 i_1) x * q (v k x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hrowx x, Finset.sum_mul]
        _ = ∑ i_1, α i_1 * (∑ x, Abar (R0 i_1) x * q (v k x)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i_1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
        _ = 0 := by
              apply Finset.sum_eq_zero
              intro i_1 _
              rw [hzero i_1, mul_zero]
    exact hdot
  have hAv_mem : ∀ k i, (A.mulVec (v k)) i ∈ 𝔭 := by
    intro k i
    by_cases hi : i ∈ Set.range R0
    · obtain ⟨p, rfl⟩ := hi
      rw [hrowp k p]
      exact 𝔭.zero_mem
    · exact hrow_other k i hi
  have hsum_cols : ∀ f : Fin s → K,
      (∑ i : Fin s, f i) = (∑ q' : Fin ρ, f (C0 q')) + ∑ k : Fin (s - ρ), f (col k) := by
    intro f
    let S1 : Finset (Fin s) := Finset.univ.image C0
    let S2 : Finset (Fin s) := Finset.univ.image col
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨q', _, hq'⟩ := hx1
      obtain ⟨k, _, hk⟩ := hx2
      exact hcol_not k ⟨q', hq'.trans hk.symm⟩
    have hunion : S1 ∪ S2 = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_cases hi : i ∈ Set.range C0
      · obtain ⟨q', hq'⟩ := hi
        apply Finset.mem_union_left
        rw [Finset.mem_image]
        exact ⟨q', Finset.mem_univ _, hq'⟩
      · obtain ⟨k, hk⟩ := hcol_surj i hi
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_univ _, hk⟩
    calc
      (∑ i : Fin s, f i) = ∑ i ∈ S1 ∪ S2, f i := by rw [hunion]
      _ = ∑ i ∈ S1, f i + ∑ i ∈ S2, f i := Finset.sum_union hdisj
      _ = ∑ q' : Fin ρ, f (C0 q') + ∑ k : Fin (s - ρ), f (col k) := by
            congr 1
            · dsimp [S1]
              rw [Finset.sum_image (fun x _ y _ hxy => C0.injective hxy)]
            · dsimp [S2]
              rw [Finset.sum_image (fun x _ y _ hxy => hcol_inj hxy)]
  let AbarB : Matrix (Fin ρ) (Fin ρ) K := Abar.submatrix R0 C0
  have hBbar_eq : AbarB = B.map q := by
    simpa [AbarB, Abar, B, ρ] using (Matrix.submatrix_map q R0 C0 A)
  have hBwbar : ∀ k, AbarB.mulVec (fun p => q (w k p)) =
      - (q φ • (fun p => q (colVec k p))) := by
    intro k
    funext p
    have hb := RingHom.map_mulVec q B (w k) p
    have hbw := congrFun (hBw k) p
    have hleft : q ((B.mulVec (w k)) p) = -(q φ * q (colVec k p)) := by
      rw [hbw]
      simp [map_neg, map_mul, Pi.smul_apply, smul_eq_mul]
    rw [← hBbar_eq] at hb
    rw [hleft] at hb
    have hsym : (AbarB.mulVec (fun p => q (w k p))) p =
        - (q φ * q (colVec k p)) := by
      simpa [Function.comp_def] using hb.symm
    simpa [Pi.smul_apply, smul_eq_mul] using hsym
  have hAbarB_det : AbarB.det = q φ := by
    rw [hBbar_eq]
    simpa [φ] using (RingHom.map_det q B).symm
  have hAbarB_inj : ∀ x : Fin ρ → K, AbarB.mulVec x = 0 → x = 0 := by
    intro x hx
    have h0 : AbarB.adjugate.mulVec (AbarB.mulVec x) = 0 := by
      rw [hx]
      simp
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h0
    have h0' : (q φ) • x = 0 := by
      rwa [← hAbarB_det]
    funext p
    have hp := congrFun h0' p
    simp [Pi.smul_apply, smul_eq_mul] at hp
    exact hp.resolve_left hφbar_ne
  have hspanning : ∀ c : Fin s → R, (∀ i, A.mulVec c i ∈ 𝔭) →
      ∃ lam : Fin (s - ρ) → R, ∀ i, φ * c i - ∑ k, lam k * v k i ∈ 𝔭 := by
    intro c hc
    refine ⟨fun k => c (col k), ?_⟩
    let cbar : Fin s → K := fun i => q (c i)
    have hrowc : ∀ p : Fin ρ, AbarB.mulVec (fun q' => cbar (C0 q')) p =
        - (∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p)) := by
      intro p
      have hc0 : q ((A.mulVec c) (R0 p)) = 0 := (hqker _).mpr (hc (R0 p))
      have hm := RingHom.map_mulVec q A c (R0 p)
      rw [hc0] at hm
      have hArow0 : (Abar.mulVec cbar) (R0 p) = 0 := by
        simpa [Abar, cbar, Function.comp_def] using hm.symm
      let f : Fin s → K := fun i => Abar (R0 p) i * cbar i
      have hs := hsum_cols f
      have hzero : (∑ q' : Fin ρ, f (C0 q')) + ∑ k : Fin (s - ρ), f (col k) = 0 := by
        rw [← hs]
        exact hArow0
      have hfirst : (∑ q' : Fin ρ, f (C0 q')) =
          AbarB.mulVec (fun q' => cbar (C0 q')) p := rfl
      have hsecond : (∑ k : Fin (s - ρ), f (col k)) =
          ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [f]
        rw [show Abar (R0 p) (col k) = q (colVec k p) from rfl, mul_comm]
      rw [hfirst, hsecond] at hzero
      calc
        AbarB.mulVec (fun q' => cbar (C0 q')) p =
            (AbarB.mulVec (fun q' => cbar (C0 q')) p +
              ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p)) -
              ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p) := by ring
        _ = 0 - ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p) := by rw [hzero]
        _ = - (∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p)) := by ring
    let cCbar : Fin ρ → K := fun q' => cbar (C0 q')
    let sumW : Fin ρ → K := fun p => ∑ k : Fin (s - ρ), cbar (col k) * q (w k p)
    have hWvec : AbarB.mulVec sumW =
        fun p => - (q φ * ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p)) := by
      funext p
      calc
        AbarB.mulVec sumW p =
            ∑ q' : Fin ρ, AbarB p q' * (∑ k : Fin (s - ρ), cbar (col k) * q (w k q')) := by
              simp [sumW, Matrix.mulVec, dotProduct]
        _ = ∑ k : Fin (s - ρ), cbar (col k) *
              (∑ q' : Fin ρ, AbarB p q' * q (w k q')) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q' _ => ?_
              ring
        _ = ∑ k : Fin (s - ρ), cbar (col k) *
              (AbarB.mulVec (fun p => q (w k p)) p) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mulVec, dotProduct]
        _ = ∑ k : Fin (s - ρ), cbar (col k) * (-(q φ * q (colVec k p))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [congrFun (hBwbar k) p]
              simp [Pi.smul_apply, smul_eq_mul]
        _ = - (q φ * ∑ k : Fin (s - ρ), cbar (col k) * q (colVec k p)) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
    have hBeq : AbarB.mulVec (q φ • cCbar) = AbarB.mulVec sumW := by
      funext p
      rw [Matrix.mulVec_smul, hWvec]
      have h := hrowc p
      change (q φ • AbarB.mulVec cCbar) p = _
      rw [Pi.smul_apply, smul_eq_mul, h]
      ring
    have hx0 : AbarB.mulVec (q φ • cCbar - sumW) = 0 := by
      rw [Matrix.mulVec_sub, hBeq, sub_self]
    have hx := hAbarB_inj _ hx0
    have hpiv_eq : ∀ p : Fin ρ, q φ * cbar (C0 p) =
        ∑ k : Fin (s - ρ), cbar (col k) * q (w k p) := by
      intro p
      have h := congrFun hx p
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, cCbar, sumW] at h
      exact h
    have hnonpiv_eq : ∀ k0 : Fin (s - ρ), q φ * cbar (col k0) =
        ∑ k : Fin (s - ρ), cbar (col k) * q (v k (col k0)) := by
      intro k0
      have hsum : (∑ k : Fin (s - ρ), cbar (col k) * q (v k (col k0))) =
          cbar (col k0) * q φ := by
        rw [Finset.sum_eq_single k0]
        · rw [hv_diag k0]
        · intro k _ hne
          have hcolne : col k0 ≠ col k := by
            intro hcol
            exact hne (hcol_inj hcol).symm
          rw [hv_other k (col k0) (hcol_not k0) hcolne, map_zero, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_univ k0)).elim
      rw [hsum, mul_comm]
    have hid : ∀ i, q φ * cbar i =
        ∑ k : Fin (s - ρ), cbar (col k) * q (v k i) := by
      intro i
      by_cases hi : i ∈ Set.range C0
      · obtain ⟨p, rfl⟩ := hi
        simpa [hv_piv] using hpiv_eq p
      · obtain ⟨k0, hk0⟩ := hcol_surj i hi
        rw [← hk0]
        exact hnonpiv_eq k0
    intro i
    apply (hqker _).mp
    have hqdiff : q (φ * c i - ∑ k : Fin (s - ρ), c (col k) * v k i) = 0 := by
      rw [map_sub, map_mul, map_sum]
      simp only [map_mul]
      rw [show q φ * q (c i) =
          ∑ k : Fin (s - ρ), q (c (col k)) * q (v k i) from hid i]
      exact sub_self _
    exact hqdiff
  refine ⟨φ, v, hφ_notMem, hφ_deg, hv_deg, hAv_mem, hspanning⟩

set_option maxHeartbeats 4000000 in
/-- L5-a1b split helper (i), Cramer over a prime quotient. For a prime ideal `p` of
`R = F[x,t,z,Y]` and `A : Matrix (Fin r) (Fin s) R` with entries of total degree `<= d`, put
`rho = rank(A mod p)` over `K = Frac(R/p)`. There are a nonzero minor `phi <= det` of an
`rho x rho` submatrix (`phi ∉ p`) and vectors `v_k` with entries of total degree `<= (rho+1)*d`,
`A v_k ∈ p^r`, spanning the kernel modulo `p` after scaling by `phi`. -/
theorem l5a1b_cramer_mod (S : FrobSystem 𝔽) {r s d : ℕ}
    (A : Matrix (Fin r) (Fin s) (MvPolynomial (Fin S.NN) 𝔽))
    (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (𝔭 : Ideal (MvPolynomial (Fin S.NN) 𝔽)) [𝔭.IsPrime] :
    let R := MvPolynomial (Fin S.NN) 𝔽
    let K := FractionRing (R ⧸ 𝔭)
    let Abar : Matrix (Fin r) (Fin s) K :=
      A.map (fun x => algebraMap (R ⧸ 𝔭) K (Ideal.Quotient.mk 𝔭 x))
    let ρ := Abar.rank
    ∃ (φ : R) (v : Fin (s - ρ) → Fin s → R),
      φ ∉ 𝔭 ∧ φ.totalDegree ≤ ρ * d ∧
      (∀ k i, (v k i).totalDegree ≤ (ρ + 1) * d) ∧
      (∀ k i, A.mulVec (v k) i ∈ 𝔭) ∧
      (∀ c : Fin s → R, (∀ i, A.mulVec c i ∈ 𝔭) →
        ∃ lam : Fin (s - ρ) → R, ∀ i, φ * c i - ∑ k, lam k * v k i ∈ 𝔭) := by
  exact l5a1b_cramer_mod_gen (n := S.NN) A hA 𝔭

abbrev baseN (S : FrobSystem 𝔽) : ℕ := S.m + (S.h + 1)
abbrev embBase (S : FrobSystem 𝔽) : Fin (baseN S) → Fin S.NN :=
  fun b => Fin.castAdd S.D b
lemma baseN_add_D (S : FrobSystem 𝔽) : baseN S + S.D = S.NN := by
  dsimp [baseN]
noncomputable def eVar (S : FrobSystem 𝔽) :
    Fin S.D ⊕ Fin (baseN S) ≃ Fin S.NN :=
  (Equiv.sumComm (Fin S.D) (Fin (baseN S))).trans
    (finSumFinEquiv.trans (finCongr (baseN_add_D S)))
private lemma eVar_inl (S : FrobSystem 𝔽) (k : Fin S.D) : eVar S (Sum.inl k) = S.iY k := by
  apply Fin.ext
  simp [eVar, embBase, baseN, FrobSystem.iY, FrobSystem.NN]
private lemma eVar_inr (S : FrobSystem 𝔽) (b : Fin (baseN S)) : eVar S (Sum.inr b) = embBase S b := by
  apply Fin.ext
  simp [eVar, embBase, baseN, FrobSystem.iY, FrobSystem.NN]
private lemma symm_eVar_iY (S : FrobSystem 𝔽) (k : Fin S.D) :
    (eVar S).symm (S.iY k) = Sum.inl k := by
  rw [← eVar_inl S k, Equiv.symm_apply_apply]
private lemma symm_eVar_base (S : FrobSystem 𝔽) (b : Fin (baseN S)) :
    (eVar S).symm (embBase S b) = Sum.inr b := by
  rw [← eVar_inr S b, Equiv.symm_apply_apply]
noncomputable def splitAlg (S : FrobSystem 𝔽) :
    MvPolynomial (Fin S.NN) 𝔽 ≃ₐ[𝔽]
      MvPolynomial (Fin S.D) (MvPolynomial (Fin (baseN S)) 𝔽) :=
  ((MvPolynomial.renameEquiv 𝔽 (eVar S).symm).trans
    (MvPolynomial.sumAlgEquiv 𝔽 (Fin S.D) (Fin (baseN S))))
lemma splitAlg_X_Y (S : FrobSystem 𝔽) (k : Fin S.D) :
    splitAlg S (MvPolynomial.X (S.iY k)) = MvPolynomial.X k := by
  dsimp [splitAlg]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, symm_eVar_iY]
  simp
lemma splitAlg_X_base (S : FrobSystem 𝔽) (b : Fin (baseN S)) :
    splitAlg S (MvPolynomial.X (embBase S b)) = MvPolynomial.C (MvPolynomial.X b) := by
  dsimp [splitAlg]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, symm_eVar_base]
  simp
private lemma splitAlg_C (S : FrobSystem 𝔽) (c : 𝔽) :
    splitAlg S (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  dsimp [splitAlg]
  simp

private lemma aeval_splitAlg {S : FrobSystem 𝔽} {M : Type*} [CommRing M] [Algebra 𝔽 M]
    (w : Fin S.NN → M) (f : MvPolynomial (Fin S.NN) 𝔽) :
    let evBase : MvPolynomial (Fin (baseN S)) 𝔽 →ₐ[𝔽] M :=
      MvPolynomial.aeval (fun b => w (embBase S b))
    let vY : Fin S.D → M := fun k => w (S.iY k)
    MvPolynomial.aeval w f =
      MvPolynomial.eval₂Hom evBase.toRingHom vY (splitAlg S f) := by
  classical
  intro evBase vY
  let lhs : MvPolynomial (Fin S.NN) 𝔽 →+* M :=
    (MvPolynomial.aeval (R := 𝔽) w).toRingHom
  let rhs : MvPolynomial (Fin S.NN) 𝔽 →+* M :=
    (MvPolynomial.eval₂Hom evBase.toRingHom vY).comp (splitAlg S).toRingHom
  have h : lhs = rhs := by
    apply RingHom.ext
    intro p0
    apply MvPolynomial.hom_eq_hom (R := 𝔽) (S₂ := M) lhs rhs
    · ext c
      change lhs (MvPolynomial.C c) = rhs (MvPolynomial.C c)
      simp [lhs, rhs, evBase, splitAlg_C, MvPolynomial.eval₂Hom_C,
        MvPolynomial.aeval_C]
    · intro i
      change lhs (MvPolynomial.X i) = rhs (MvPolynomial.X i)
      cases hi : (eVar S).symm i with
      | inl k =>
          have hik : i = S.iY k := by
            have h1 : eVar S (Sum.inl k) = i := by
              rw [← hi, Equiv.apply_symm_apply]
            rw [← h1, eVar_inl]
          subst hik
          simp [lhs, rhs, vY, splitAlg_X_Y, MvPolynomial.aeval_X,
            MvPolynomial.eval₂Hom_X, MvPolynomial.eval₂Hom]
      | inr b =>
          have hib : i = embBase S b := by
            have h1 : eVar S (Sum.inr b) = i := by
              rw [← hi, Equiv.apply_symm_apply]
            rw [← h1, eVar_inr]
          subst hib
          simp [lhs, rhs, evBase, splitAlg_X_base, MvPolynomial.aeval_X,
            MvPolynomial.eval₂Hom_C]
  exact congrArg (fun φ : MvPolynomial (Fin S.NN) 𝔽 →+* M => φ f) h

private lemma aeval_split_sum {S : FrobSystem 𝔽} {M : Type*} [CommRing M] [Algebra 𝔽 M]
    (w : Fin S.NN → M) (f : MvPolynomial (Fin S.NN) 𝔽) :
    let evBase : MvPolynomial (Fin (baseN S)) 𝔽 →ₐ[𝔽] M :=
      MvPolynomial.aeval (fun b => w (embBase S b))
    MvPolynomial.aeval w f =
      ∑ e ∈ (splitAlg S f).support,
        evBase ((splitAlg S f).coeff e) *
          (∏ k : Fin S.D, w (S.iY k) ^ e k) := by
  classical
  intro evBase
  rw [aeval_splitAlg]
  conv_lhs => rw [MvPolynomial.as_sum (splitAlg S f)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp [evBase, MvPolynomial.eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]


private lemma totalDegree_sum_le_forall_coeff {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) {M : ℕ}
    (hM : ∀ i ∈ s, (f i).totalDegree ≤ M) :
    (∑ i ∈ s, f i).totalDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      exact max_le (hM a (Finset.mem_insert_self a s))
        (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

private noncomputable def yExpOf (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) : Fin S.D →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (eVar S).symm μ)).1
private noncomputable def baseExpOf (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) :
    Fin (baseN S) →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (eVar S).symm μ)).2

private lemma splitAlg_monomial (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) (a : 𝔽) :
    splitAlg S (MvPolynomial.monomial μ a) =
      MvPolynomial.monomial (yExpOf S μ)
        (MvPolynomial.monomial (baseExpOf S μ) a) := by
  dsimp [splitAlg]
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  simp [MvPolynomial.sumAlgEquiv, MvPolynomial.monomial,
    Finsupp.sumFinsuppEquivProdFinsupp, yExpOf, baseExpOf]

private lemma splitAlg_coeff_sum (S : FrobSystem 𝔽) (f : MvPolynomial (Fin S.NN) 𝔽)
    (e : Fin S.D →₀ ℕ) :
    (splitAlg S f).coeff e =
      ∑ μ ∈ f.support,
        if yExpOf S μ = e then
          MvPolynomial.monomial (baseExpOf S μ) (f.coeff μ)
        else 0 := by
  classical
  have hmap : splitAlg S f =
      ∑ μ ∈ f.support, splitAlg S (MvPolynomial.monomial μ (f.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
  rw [hmap, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [splitAlg_monomial, MvPolynomial.coeff_monomial]

private lemma totalDegree_splitAlg_coeff_le (S : FrobSystem 𝔽)
    (f : MvPolynomial (Fin S.NN) 𝔽) (e : Fin S.D →₀ ℕ) :
    ((splitAlg S f).coeff e).totalDegree ≤ f.totalDegree := by
  classical
  rw [splitAlg_coeff_sum]
  refine totalDegree_sum_le_forall_coeff _ _ fun μ hμ => ?_
  by_cases h : yExpOf S μ = e
  · rw [if_pos h]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hμdeg : (μ.sum fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hμ
    have hsum : ((baseExpOf S μ).sum (fun _ e => e)) ≤ μ.sum fun _ e => e := by
      let ν := Finsupp.mapDomain (eVar S).symm μ
      let pr := Finsupp.sumFinsuppEquivProdFinsupp ν
      have hmap : ν.sum (fun _ e => e) = μ.sum (fun _ e => e) := by
        dsimp [ν]
        simpa using Finsupp.sum_mapDomain_index_inj (f := (eVar S).symm)
          (s := μ) (h := fun _ e => e) (eVar S).symm.injective
      have hsplit : pr.1.sum (fun _ e => e) + pr.2.sum (fun _ e => e) =
          ν.sum (fun _ e => e) := by
        have hνeq : pr.1.sumElim pr.2 = ν := by
          dsimp [pr]
          rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
          exact Equiv.symm_apply_apply _ ν
        rw [← hνeq, Finsupp.sum_sumElim]
        rfl
      have hsplit_red :
          (yExpOf S μ).sum (fun _ e => e) +
            (baseExpOf S μ).sum (fun _ e => e) = μ.sum (fun _ e => e) := by
        simpa [pr, ν, yExpOf, baseExpOf, hmap] using hsplit
      omega
    exact hsum.trans hμdeg
  · rw [if_neg h]
    simp

private lemma yExpOf_apply (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) (k : Fin S.D) :
    yExpOf S μ k = μ (S.iY k) := by
  dsimp [yExpOf]
  simp [Finsupp.sumFinsuppEquivProdFinsupp, eVar_inl]
private lemma baseExpOf_apply (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ)
    (b : Fin (baseN S)) : baseExpOf S μ b = μ (embBase S b) := by
  dsimp [baseExpOf]
  simp [Finsupp.sumFinsuppEquivProdFinsupp, eVar_inr]
private lemma yExpOf_sum_eq (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) :
    (yExpOf S μ).sum (fun _ e => e) = ∑ k : Fin S.D, μ (S.iY k) := by
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [yExpOf_apply]
private lemma baseExpOf_sum_eq (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) :
    (baseExpOf S μ).sum (fun _ e => e) = ∑ b : Fin (baseN S), μ (embBase S b) := by
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [baseExpOf_apply]
private lemma exp_pair_inj (S : FrobSystem 𝔽) {μ₁ μ₂ : Fin S.NN →₀ ℕ}
    (hy : yExpOf S μ₁ = yExpOf S μ₂) (hb : baseExpOf S μ₁ = baseExpOf S μ₂) : μ₁ = μ₂ := by
  have h1 : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (eVar S).symm μ₁) =
      Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (eVar S).symm μ₂) := by
    apply Prod.ext
    · exact hy
    · exact hb
  have h2 := Finsupp.sumFinsuppEquivProdFinsupp.injective h1
  exact Finsupp.mapDomain_injective (eVar S).symm.injective h2

noncomputable def zMono (S : FrobSystem 𝔽) (e : Fin S.D →₀ ℕ) :
    MvPolynomial (Fin S.NN) 𝔽 :=
  ∏ k : Fin S.D, (MvPolynomial.X (S.iY k)) ^ e k

private lemma splitAlg_renameBase (S : FrobSystem 𝔽)
    (f : MvPolynomial (Fin (baseN S)) 𝔽) :
    splitAlg S (MvPolynomial.rename (embBase S) f) = MvPolynomial.C f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp [splitAlg_C]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p b hp =>
      have hren : MvPolynomial.rename (embBase S) (p * MvPolynomial.X b) =
          MvPolynomial.rename (embBase S) p * MvPolynomial.X (embBase S b) := by
        simp
      rw [hren, map_mul, hp, splitAlg_X_base]
      simp [map_mul]

private lemma splitAlg_zMono (S : FrobSystem 𝔽) (e : Fin S.D →₀ ℕ) :
    splitAlg S (zMono S e) =
      MvPolynomial.monomial e (1 : MvPolynomial (Fin (baseN S)) 𝔽) := by
  classical
  dsimp [zMono]
  rw [map_prod]
  simp only [map_pow, splitAlg_X_Y, map_one]
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (by intro; simp)]

private lemma decomp_splitAlg (S : FrobSystem 𝔽) (f : MvPolynomial (Fin S.NN) 𝔽) :
    f = ∑ e ∈ (splitAlg S f).support,
      MvPolynomial.rename (embBase S) ((splitAlg S f).coeff e) * zMono S e := by
  classical
  apply (splitAlg S).injective
  rw [map_sum]
  have hf := MvPolynomial.as_sum (splitAlg S f)
  calc
    splitAlg S f = ∑ e ∈ (splitAlg S f).support,
        MvPolynomial.monomial e ((splitAlg S f).coeff e) := hf
    _ = ∑ e ∈ (splitAlg S f).support,
        splitAlg S (MvPolynomial.rename (embBase S) ((splitAlg S f).coeff e) * zMono S e) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [map_mul, splitAlg_renameBase, splitAlg_zMono]
          rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]
          simp

private noncomputable def scaleExp {S : FrobSystem 𝔽} (J : ℕ) (e : Fin S.D →₀ ℕ) :
    Fin S.D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k => J * e k)

private lemma scaleExp_apply {S : FrobSystem 𝔽} (J : ℕ) (e : Fin S.D →₀ ℕ)
    (k : Fin S.D) : scaleExp J e k = J * e k := by
  simp [scaleExp, Finsupp.equivFunOnFinite_symm_apply_apply]

private lemma powY_zMono (S : FrobSystem 𝔽) (J : ℕ) (e : Fin S.D →₀ ℕ) :
    S.powY J (zMono S e) = zMono S (scaleExp (S := S) J e) := by
  classical
  have hvar : ∀ k : Fin S.D,
      S.powY J (MvPolynomial.X (S.iY k)) = (MvPolynomial.X (S.iY k)) ^ J := by
    intro k
    dsimp [FrobSystem.powY]
    change MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.NN =>
      if (i : ℕ) < S.m + (S.h + 1) then
        (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽)
      else (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) ^ J)
      (MvPolynomial.X (S.iY k) : MvPolynomial (Fin S.NN) 𝔽) =
      (MvPolynomial.X (S.iY k) : MvPolynomial (Fin S.NN) 𝔽) ^ J
    rw [MvPolynomial.aeval_X]
    have hnot : ¬ (S.iY k).val < S.m + (S.h + 1) := by
      simp [FrobSystem.iY, FrobSystem.NN]
    simp [hnot]
  dsimp [zMono]
  rw [map_prod]
  simp only [map_pow, hvar]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [scaleExp_apply, ← pow_mul]

private lemma yExpOf_sum_le (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) :
    (yExpOf S μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
  have htot : μ.sum (fun _ e => e) = ∑ i : Fin S.NN, μ i := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  have hsplit : (μ.sum (fun _ e => e)) =
      (∑ k : Fin S.D, μ (S.iY k)) + ∑ b : Fin (baseN S), μ (embBase S b) := by
    rw [htot]
    calc
      (∑ i : Fin S.NN, μ i) =
          ∑ x : Fin S.D ⊕ Fin (baseN S), μ (eVar S x) := by
            rw [Equiv.sum_comp (eVar S) (fun i => μ i)]
      _ = ∑ k : Fin S.D, μ (eVar S (Sum.inl k)) +
            ∑ b : Fin (baseN S), μ (eVar S (Sum.inr b)) := by
            rw [Fintype.sum_sum_type]
      _ = ∑ k : Fin S.D, μ (S.iY k) + ∑ b : Fin (baseN S), μ (embBase S b) := by
            simp [eVar_inl, eVar_inr]
  have hy := yExpOf_sum_eq S μ
  have hb := baseExpOf_sum_eq S μ
  omega

private lemma baseExpOf_sum_le (S : FrobSystem 𝔽) (μ : Fin S.NN →₀ ℕ) :
    (baseExpOf S μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
  have htot : μ.sum (fun _ e => e) = ∑ i : Fin S.NN, μ i := by
    rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  have hsplit : (μ.sum (fun _ e => e)) =
      (∑ k : Fin S.D, μ (S.iY k)) + ∑ b : Fin (baseN S), μ (embBase S b) := by
    rw [htot]
    calc
      (∑ i : Fin S.NN, μ i) =
          ∑ x : Fin S.D ⊕ Fin (baseN S), μ (eVar S x) := by
            rw [Equiv.sum_comp (eVar S) (fun i => μ i)]
      _ = ∑ k : Fin S.D, μ (eVar S (Sum.inl k)) +
            ∑ b : Fin (baseN S), μ (eVar S (Sum.inr b)) := by
            rw [Fintype.sum_sum_type]
      _ = ∑ k : Fin S.D, μ (S.iY k) + ∑ b : Fin (baseN S), μ (embBase S b) := by
            simp [eVar_inl, eVar_inr]
  have hy := yExpOf_sum_eq S μ
  have hb := baseExpOf_sum_eq S μ
  omega

private lemma splitAlg_totalDegree_le (S : FrobSystem 𝔽) (f : MvPolynomial (Fin S.NN) 𝔽) :
    (splitAlg S f).totalDegree ≤ f.totalDegree := by
  classical
  have hF : splitAlg S f =
      ∑ μ ∈ f.support, splitAlg S (MvPolynomial.monomial μ (f.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
  rw [hF]
  refine totalDegree_sum_le_forall_coeff _ _ fun μ hμ => ?_
  rw [splitAlg_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  exact (yExpOf_sum_le S μ).trans (MvPolynomial.le_totalDegree hμ)

private lemma splitAlg_totalDegree_le_of_zdeg (S : FrobSystem 𝔽)
    {f : MvPolynomial (Fin S.NN) 𝔽} {H : ℕ}
    (h : ∀ μ ∈ f.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    (splitAlg S f).totalDegree ≤ H := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hcoeff : (splitAlg S f).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [splitAlg_coeff_sum] at hcoeff
  obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  by_cases hcond : yExpOf S μ = e
  · rw [if_pos hcond] at hterm
    have hμsupp : f.coeff μ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hterm
      exact hterm rfl
    rw [← hcond, yExpOf_sum_eq]
    exact h μ (MvPolynomial.mem_support_iff.mpr hμsupp)
  · rw [if_neg hcond] at hterm
    exact absurd rfl hterm

private lemma zdeg_of_splitAlg_totalDegree_le (S : FrobSystem 𝔽)
    {f : MvPolynomial (Fin S.NN) 𝔽} {B : ℕ}
    (h : (splitAlg S f).totalDegree ≤ B) :
    ∀ μ ∈ f.support, ∑ k : Fin S.D, μ (S.iY k) ≤ B := by
  classical
  intro μ hμ
  have hcoeffμ : f.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  have hmem : yExpOf S μ ∈ (splitAlg S f).support := by
    rw [MvPolynomial.mem_support_iff]
    intro hzeroCoeff
    have hterm (μ' : Fin S.NN →₀ ℕ) :
        ((if yExpOf S μ' = yExpOf S μ then
            MvPolynomial.monomial (baseExpOf S μ') (f.coeff μ') else 0 :
              MvPolynomial (Fin (baseN S)) 𝔽)).coeff (baseExpOf S μ) =
          if μ' = μ then f.coeff μ else 0 := by
      by_cases hy : yExpOf S μ' = yExpOf S μ
      · rw [if_pos hy, MvPolynomial.coeff_monomial]
        by_cases hb : baseExpOf S μ' = baseExpOf S μ
        · have hμeq : μ' = μ := exp_pair_inj S hy hb
          subst μ'
          simp
        · rw [if_neg hb, if_neg]
          intro h; exact hb (by rw [h])
      · rw [if_neg hy]
        have hne : μ' ≠ μ := fun hμeq => hy (by rw [hμeq])
        simp [hne]
    have hcoeff_eq : ((splitAlg S f).coeff (yExpOf S μ)).coeff (baseExpOf S μ) =
        f.coeff μ := by
      rw [splitAlg_coeff_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single μ]
      · simp [hterm μ]
      · intro μ' hμ' hne
        rw [hterm μ']
        simp [hne]
      · intro hnot
        exact absurd hμ hnot
    have hzero : ((splitAlg S f).coeff (yExpOf S μ)).coeff (baseExpOf S μ) = 0 := by
      rw [hzeroCoeff]
      simp
    exact hcoeffμ (by rw [← hcoeff_eq]; exact hzero)
  exact (by
    have hle := MvPolynomial.le_totalDegree hmem
    rw [yExpOf_sum_eq] at hle
    exact hle.trans h)

private lemma iY_not_lt_base (S : FrobSystem 𝔽) (k : Fin S.D) :
    ¬ (S.iY k).val < S.m + (S.h + 1) := by
  simp [FrobSystem.iY, FrobSystem.NN]

private lemma iY_not_mem_range_embBase (S : FrobSystem 𝔽) (k : Fin S.D) :
    S.iY k ∉ Set.range (embBase S) := by
  rintro ⟨b, hb⟩
  have hv := congrArg Fin.val hb
  simp [embBase, FrobSystem.iY, FrobSystem.NN, baseN] at hv
  omega

private lemma isBase_renameBase (S : FrobSystem 𝔽)
    (g : MvPolynomial (Fin (baseN S)) 𝔽) :
    S.IsBase (MvPolynomial.rename (embBase S) g) := by
  classical
  have hren : MvPolynomial.rename (embBase S) g =
      ∑ ν ∈ g.support, MvPolynomial.monomial (Finsupp.mapDomain (embBase S) ν) (g.coeff ν) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [MvPolynomial.rename_monomial]
  intro μ hμ k
  have hc : (MvPolynomial.rename (embBase S) g).coeff μ ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hμ
  rw [hren, MvPolynomial.coeff_sum] at hc
  obtain ⟨ν, hν, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [MvPolynomial.coeff_monomial] at hterm
  by_cases heq : Finsupp.mapDomain (embBase S) ν = μ
  · rw [if_pos heq] at hterm
    rw [← heq]
    exact Finsupp.mapDomain_notin_range ν (S.iY k) (iY_not_mem_range_embBase S k)
  · rw [if_neg heq] at hterm
    exact absurd rfl hterm

/-- L5-a1c helper B (paper `lem:vertical`, paragraph 3, the cylinder over `V`). The ideal of
polynomials vanishing on `{w : π w ∈ V}` (all other coordinates free) is prime, since `V` is
`𝔽`-irreducible and `M` is infinite (coefficients in the free coordinates vanish on `V`). SORRIED
(statement only). -/
theorem l5a1c_cyl_prime (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (hV : Var.IsIrredOver 𝔽 M V)
    (g₁ g₂ : MvPolynomial (Fin S.NN) 𝔽)
    (h : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w (g₁ * g₂) = 0) :
    (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w g₁ = 0) ∨
      (∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w g₂ = 0) := by
  classical
  let f := S.h + 1 + S.D
  have hfNN : S.m + f = S.NN := by
    change S.m + (S.h + 1 + S.D) = S.m + (S.h + 1) + S.D
    omega
  let e : Fin f ⊕ Fin S.m ≃ Fin S.NN :=
    (Equiv.sumComm (Fin f) (Fin S.m)).trans
      (finSumFinEquiv.trans (finCongr hfNN))
  have he_inr : ∀ i : Fin S.m, e (Sum.inr i) = S.ix i := by
    intro i
    apply Fin.ext
    change (i : ℕ) = (S.ix i : ℕ)
    rfl
  let splitEq : MvPolynomial (Fin S.NN) 𝔽 ≃+*
      MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽) :=
    ((MvPolynomial.renameEquiv 𝔽 e).symm.toRingEquiv).trans
      (MvPolynomial.sumAlgEquiv 𝔽 (Fin f) (Fin S.m)).toRingEquiv
  let split : MvPolynomial (Fin S.NN) 𝔽 → MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽) :=
    fun g => splitEq g
  have eval_split : ∀ (g : MvPolynomial (Fin S.NN) 𝔽) (w : Fin S.NN → M),
      MvPolynomial.aeval (R := 𝔽) w g =
        MvPolynomial.eval (fun j : Fin f => w (e (Sum.inl j)))
          (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.m => w (e (Sum.inr i)))).toRingHom
            (split g)) := by
    intro g w
    let xV : Fin S.m → M := fun i => w (e (Sum.inr i))
    let fV : Fin f → M := fun j => w (e (Sum.inl j))
    let lhs : MvPolynomial (Fin S.NN) 𝔽 →+* M :=
      (MvPolynomial.aeval (R := 𝔽) w).toRingHom
    let rhs : MvPolynomial (Fin S.NN) 𝔽 →+* M :=
      (MvPolynomial.eval fV).comp
        (((MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xV).toRingHom).comp
          (splitEq : MvPolynomial (Fin S.NN) 𝔽 →+* _)))
    change lhs g = rhs g
    have hfun : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [lhs, rhs, split, splitEq]
      · intro i
        rcases hij : e.symm i with j | k
        · have hi : i = e (Sum.inl j) := by
            rw [← hij]
            exact (e.apply_symm_apply i).symm
          rw [hi]
          have hsymm : (MvPolynomial.renameEquiv 𝔽 e).symm
              (MvPolynomial.X (e (Sum.inl j))) = MvPolynomial.X (Sum.inl j) := by
            apply (MvPolynomial.renameEquiv 𝔽 e).injective
            rw [AlgEquiv.apply_symm_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
          have hvar : splitEq (MvPolynomial.X (e (Sum.inl j))) = MvPolynomial.X j := by
            change MvPolynomial.sumAlgEquiv 𝔽 (Fin f) (Fin S.m)
              ((MvPolynomial.renameEquiv 𝔽 e).symm (MvPolynomial.X (e (Sum.inl j)))) =
                MvPolynomial.X j
            rw [hsymm, MvPolynomial.sumAlgEquiv_X_inl]
          simp [lhs, rhs, hvar, fV]
        · have hi : i = e (Sum.inr k) := by
            rw [← hij]
            exact (e.apply_symm_apply i).symm
          rw [hi]
          have hsymm : (MvPolynomial.renameEquiv 𝔽 e).symm
              (MvPolynomial.X (e (Sum.inr k))) = MvPolynomial.X (Sum.inr k) := by
            apply (MvPolynomial.renameEquiv 𝔽 e).injective
            rw [AlgEquiv.apply_symm_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
          have hvar : splitEq (MvPolynomial.X (e (Sum.inr k))) =
              MvPolynomial.C (MvPolynomial.X k) := by
            change MvPolynomial.sumAlgEquiv 𝔽 (Fin f) (Fin S.m)
              ((MvPolynomial.renameEquiv 𝔽 e).symm (MvPolynomial.X (e (Sum.inr k)))) =
                MvPolynomial.C (MvPolynomial.X k)
            rw [hsymm, MvPolynomial.sumAlgEquiv_X_inr]
          simp [lhs, rhs, hvar, xV]
    exact congrArg (fun h : MvPolynomial (Fin S.NN) 𝔽 →+* M => h g) hfun
  let I : Ideal (MvPolynomial (Fin S.m) 𝔽) := vanishingIdeal 𝔽 V
  haveI : I.IsPrime := hV.2.2
  haveI : IsDomain (MvPolynomial (Fin S.m) 𝔽 ⧸ I) := Ideal.Quotient.isDomain I
  let bar : MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽) →+*
      MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽 ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hker : ∀ g : MvPolynomial (Fin S.NN) 𝔽,
      bar (split g) = 0 ↔ ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w g = 0 := by
    intro g
    constructor
    · intro hzero w hw
      let xV : Fin S.m → M := fun i => w (e (Sum.inr i))
      have hxV : xV ∈ V := by
        have hfun : (fun i : Fin S.m => w (S.ix i)) = xV := by
          funext i
          simp [xV, he_inr]
        rwa [hfun] at hw
      have hmap0 : MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xV).toRingHom (split g) = 0 := by
        apply MvPolynomial.ext
        intro μ
        have hzc : (0 : MvPolynomial (Fin f) M).coeff μ = 0 := by simp
        rw [hzc, MvPolynomial.coeff_map]
        have hcoeff : Ideal.Quotient.mk I ((split g).coeff μ) = 0 := by
          have hc := congrArg (fun q : MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽 ⧸ I) =>
            q.coeff μ) hzero
          simpa [bar, MvPolynomial.coeff_map] using hc
        have hmem : (split g).coeff μ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hcoeff
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) xV hxV
      rw [eval_split g w, hmap0]
      simp
    · intro hvan
      apply MvPolynomial.ext
      intro μ
      have hzc : (0 : MvPolynomial (Fin f) (MvPolynomial (Fin S.m) 𝔽 ⧸ I)).coeff μ = 0 := by simp
      rw [hzc]
      change (MvPolynomial.map (Ideal.Quotient.mk I) (split g)).coeff μ = 0
      rw [MvPolynomial.coeff_map]
      rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      let Qx : MvPolynomial (Fin f) M :=
        MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom (split g)
      have hQx0 : Qx = 0 := by
        apply MvPolynomial.funext
        intro y
        let w : Fin S.NN → M := fun i => match e.symm i with
          | Sum.inl j => y j
          | Sum.inr k => x k
        have hw : (fun i => w (S.ix i)) ∈ V := by
          have hfun : (fun i : Fin S.m => w (S.ix i)) = x := by
            funext i
            rw [← he_inr i]
            have hs : e.symm (e (Sum.inr i)) = Sum.inr i := e.symm_apply_apply _
            simp [w, hs]
          rwa [hfun]
        have hfree : (fun j : Fin f => w (e (Sum.inl j))) = y := by
          funext j
          simp [w]
        have hxw : (fun i : Fin S.m => w (e (Sum.inr i))) = x := by
          funext i
          have hs : e.symm (e (Sum.inr i)) = Sum.inr i := e.symm_apply_apply _
          simp [w, hs]
        have hev := eval_split g w
        rw [hvan w hw] at hev
        have hev' : MvPolynomial.eval y Qx = 0 := by
          rw [← hfree]
          have hQx : Qx = MvPolynomial.map
              (MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.m => w (e (Sum.inr i)))).toRingHom
              (split g) := by
            dsimp [Qx]
            rw [← hxw]
          rw [hQx]
          exact hev.symm
        exact hev' 
      have hcoeff := congrArg (fun q : MvPolynomial (Fin f) M => q.coeff μ) hQx0
      simpa [Qx, MvPolynomial.coeff_map] using hcoeff
  have hprod : bar (split (g₁ * g₂)) = 0 := by
    rw [hker]
    intro w hw
    exact h w hw
  have hsplit_mul : split (g₁ * g₂) = split g₁ * split g₂ :=
    map_mul splitEq g₁ g₂
  have hbarmul : bar (split (g₁ * g₂)) = bar (split g₁) * bar (split g₂) := by
    rw [hsplit_mul]
    exact map_mul bar _ _
  have hmulzero : bar (split g₁) * bar (split g₂) = 0 := by
    rw [← hbarmul]
    exact hprod
  rcases mul_eq_zero.mp hmulzero with h1 | h2
  · left
    exact (hker g₁).mp h1
  · right
    exact (hker g₂).mp h2


private noncomputable def withY (S : FrobSystem 𝔽) {M : Type*} (w : Fin S.NN → M)
    (y : Fin S.D → M) : Fin S.NN → M := fun j =>
  match (eVar S).symm j with
  | Sum.inl k => y k
  | Sum.inr b => w (embBase S b)
private lemma withY_iY (S : FrobSystem 𝔽) {M : Type*} (w : Fin S.NN → M)
    (y : Fin S.D → M) (k : Fin S.D) : withY S w y (S.iY k) = y k := by
  simp [withY, symm_eVar_iY]
private lemma withY_embBase (S : FrobSystem 𝔽) {M : Type*} (w : Fin S.NN → M)
    (y : Fin S.D → M) (b : Fin (baseN S)) : withY S w y (embBase S b) = w (embBase S b) := by
  simp [withY, symm_eVar_base]
private lemma withY_ix (S : FrobSystem 𝔽) {M : Type*} (w : Fin S.NN → M)
    (y : Fin S.D → M) (i : Fin S.m) : withY S w y (S.ix i) = w (S.ix i) := by
  have hix : S.ix i = embBase S (Fin.castAdd (S.h + 1) i) := rfl
  rw [hix, withY_embBase]
private lemma withY_over {S : FrobSystem 𝔽} {M : Type*} {V : Set (Fin S.m → M)}
    {w : Fin S.NN → M} (hw : (fun i => w (S.ix i)) ∈ V) (y : Fin S.D → M) :
    (fun i => withY S w y (S.ix i)) ∈ V := by
  have hfun : (fun i => withY S w y (S.ix i)) = (fun i => w (S.ix i)) := by
    funext i; exact withY_ix S w y i
  rwa [hfun]

private lemma aeval_map_split (S : FrobSystem 𝔽) {M : Type*} [Field M]
    (Dpoly : MvPolynomial (Fin S.NN) 𝔽)
    (evBase : MvPolynomial (Fin (baseN S)) 𝔽 →+* M) (y : Fin S.D → M) :
    MvPolynomial.eval₂Hom (RingHom.id M) y
      (MvPolynomial.map evBase (splitAlg S Dpoly)) =
    ∑ e ∈ (splitAlg S Dpoly).support,
      evBase ((splitAlg S Dpoly).coeff e) * (∏ k : Fin S.D, y k ^ e k) := by
  classical
  have hmap : MvPolynomial.map evBase (splitAlg S Dpoly) =
      ∑ e ∈ (splitAlg S Dpoly).support,
        MvPolynomial.monomial e (evBase ((splitAlg S Dpoly).coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum (splitAlg S Dpoly)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.map_monomial]
  rw [hmap, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [show MvPolynomial.eval₂Hom (RingHom.id M) y
      (MvPolynomial.monomial e (evBase ((splitAlg S Dpoly).coeff e))) =
      MvPolynomial.eval₂ (RingHom.id M) y
        (MvPolynomial.monomial e (evBase ((splitAlg S Dpoly).coeff e))) from rfl]
  rw [MvPolynomial.eval₂_monomial]
  simp only [RingHom.id_apply]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by intro; simp)]

noncomputable def baseCylIdeal (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Ideal (MvPolynomial (Fin (baseN S)) 𝔽) where
  carrier := {f | ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
    MvPolynomial.aeval w (MvPolynomial.rename (embBase S) f) = 0}
  zero_mem' := by
    intro w hw
    simp
  add_mem' := by
    intro f g hf hg w hw
    simp [hf w hw, hg w hw]
  smul_mem' := by
    intro c f hf w hw
    rw [smul_eq_mul, map_mul, map_mul, hf w hw, mul_zero]

private lemma baseCylIdeal_isPrime (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (hV : Var.IsIrredOver 𝔽 M V) : (baseCylIdeal S V).IsPrime := by
  classical
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin (baseN S)) 𝔽) ∈ baseCylIdeal S V := by
      rw [htop]
      trivial
    obtain ⟨x, hx⟩ := hV.2.1
    let w : Fin S.NN → M := fun j => if h : (j : ℕ) < S.m then x ⟨j, h⟩ else 0
    have hw : (fun i => w (S.ix i)) ∈ V := by
      have hwx : (fun i => w (S.ix i)) = x := by
        funext i
        simp [w, FrobSystem.ix]
      rwa [hwx]
    have hzero := h1 w hw
    simp at hzero
  · intro f g hfg
    have hprod : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
        MvPolynomial.aeval w (MvPolynomial.rename (embBase S) f *
          MvPolynomial.rename (embBase S) g) = 0 := by
      intro w hw
      have h := hfg w hw
      simpa [map_mul] using h
    rcases l5a1c_cyl_prime S V hV _ _ hprod with hf | hg
    · left; exact hf
    · right; exact hg

private lemma eval_coeff_mem_baseCylIdeal (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (w : Fin S.NN → M) (hw : (fun i => w (S.ix i)) ∈ V)
    (f : MvPolynomial (Fin S.NN) 𝔽)
    (h : ∀ e ∈ (splitAlg S f).support, (splitAlg S f).coeff e ∈ baseCylIdeal S V) :
    MvPolynomial.aeval w f = 0 := by
  classical
  rw [aeval_split_sum]
  apply Finset.sum_eq_zero
  intro e he
  have hc := h e he
  have hbase : MvPolynomial.aeval (fun b => w (embBase S b))
      ((splitAlg S f).coeff e) = 0 := by
    have h0 := hc w hw
    rw [MvPolynomial.aeval_rename] at h0
    exact h0
  simp [hbase]

abbrev YIdx (D B : ℕ) :=
  {e : Fin D → Fin (B + 1) // (∑ k, (e k : ℕ)) ≤ B}

private lemma card_YIdx_le (D B : ℕ) :
    Fintype.card (YIdx D B) ≤ (B + 1) ^ D := by
  classical
  have h := Fintype.card_subtype_le (fun e : Fin D → Fin (B + 1) =>
    (∑ k, (e k : ℕ)) ≤ B)
  simpa [YIdx, Fintype.card_fun] using h

def yIdxFun {D B : ℕ} (e : YIdx D B) : Fin D → ℕ := fun k => (e.1 k : ℕ)

noncomputable def yIdxFinsupp {D B : ℕ} (e : YIdx D B) : Fin D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (yIdxFun e)

private lemma yIdxFinsupp_apply {D B : ℕ} (e : YIdx D B) (k : Fin D) :
    yIdxFinsupp e k = (e.1 k : ℕ) := by
  simp [yIdxFinsupp, yIdxFun, Finsupp.equivFunOnFinite_symm_apply_apply]

private lemma yIdxFinsupp_sum_le {D B : ℕ} (e : YIdx D B) :
    (yIdxFinsupp e).sum (fun _ n => n) ≤ B := by
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  simpa [yIdxFinsupp_apply] using e.2

private noncomputable def toYIdx {D B : ℕ} (e : Fin D →₀ ℕ)
    (h : e.sum (fun _ n => n) ≤ B) : YIdx D B := by
  classical
  have hle : ∀ k, e k ≤ B := by
    intro k
    have hsum_eq : e.sum (fun _ n => n) = ∑ i : Fin D, e i := by
      rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
    have hk : e k ≤ ∑ i : Fin D, e i := Finset.single_le_sum
      (f := fun i : Fin D => e i) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  refine ⟨fun k => ⟨e k, Nat.lt_succ_of_le (hle k)⟩, ?_⟩
  change (∑ k : Fin D, e k) ≤ B
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)] at h
  exact h

private lemma yIdxFinsupp_toYIdx {D B : ℕ} (e : Fin D →₀ ℕ)
    (h : e.sum (fun _ n => n) ≤ B) :
    yIdxFinsupp (toYIdx e h) = e := by
  classical
  ext k
  simp [yIdxFinsupp_apply, toYIdx]

private lemma totalDegree_prod_le_forall_coeff {n : ℕ} {F : Type*} [CommSemiring F]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

private lemma totalDegree_zMono_le (S : FrobSystem 𝔽) (e : Fin S.D →₀ ℕ) :
    (zMono S e).totalDegree ≤ e.sum (fun _ n => n) := by
  classical
  dsimp [zMono]
  refine (totalDegree_prod_le_forall_coeff Finset.univ _).trans ?_
  have hsum : (∑ k : Fin S.D,
        ((MvPolynomial.X (S.iY k) : MvPolynomial (Fin S.NN) 𝔽) ^ e k).totalDegree) =
      ∑ k : Fin S.D, e k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact MvPolynomial.totalDegree_X_pow _ _
  rw [hsum, Finsupp.sum_fintype _ _ (by intro; rfl)]

private lemma powY_renameBase (S : FrobSystem 𝔽) (J : ℕ)
    (g : MvPolynomial (Fin (baseN S)) 𝔽) :
    S.powY J (MvPolynomial.rename (embBase S) g) =
      MvPolynomial.rename (embBase S) g := by
  classical
  let f : Fin S.NN → MvPolynomial (Fin S.NN) 𝔽 := fun i =>
    if (i : ℕ) < S.m + (S.h + 1) then MvPolynomial.X i else MvPolynomial.X i ^ J
  have hcomp : f ∘ embBase S = MvPolynomial.X ∘ embBase S := by
    funext b
    dsimp [f, embBase, baseN]
    have hb : (b : ℕ) < S.m + (S.h + 1) := b.isLt
    simp [hb]
  change MvPolynomial.aeval f (MvPolynomial.rename (embBase S) g) =
    MvPolynomial.rename (embBase S) g
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.aeval (f ∘ embBase S) g = MvPolynomial.rename (embBase S) g
  rw [hcomp]
  exact congrArg (fun φ : MvPolynomial (Fin (baseN S)) 𝔽 →ₐ[𝔽]
      MvPolynomial (Fin S.NN) 𝔽 => φ g)
    (MvPolynomial.rename_eq_aeval (R := 𝔽) (embBase S)).symm

private lemma splitAlg_sum_zMono (S : FrobSystem 𝔽) {ι : Type*} (s : Finset ι)
    (c : ι → MvPolynomial (Fin (baseN S)) 𝔽) (e : ι → Fin S.D →₀ ℕ) :
    splitAlg S (∑ i ∈ s, MvPolynomial.rename (embBase S) (c i) * zMono S (e i)) =
      ∑ i ∈ s, MvPolynomial.monomial (e i) (c i) := by
  classical
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, splitAlg_renameBase, splitAlg_zMono]
  rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]
  simp

private lemma coeff_splitAlg_zMono_mul (S : FrobSystem 𝔽)
    {ι : Type*} (s : Finset ι) (c : ι → MvPolynomial (Fin (baseN S)) 𝔽)
    (e : ι → Fin S.D →₀ ℕ) (F : MvPolynomial (Fin S.NN) 𝔽) (ν : Fin S.D →₀ ℕ) :
    (splitAlg S ((∑ i ∈ s, MvPolynomial.rename (embBase S) (c i) * zMono S (e i)) * F)).coeff ν =
      ∑ i ∈ s, c i * (splitAlg S (zMono S (e i) * F)).coeff ν := by
  classical
  rw [map_mul, splitAlg_sum_zMono, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, splitAlg_zMono]
  rw [show MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.C (c i) * MvPolynomial.monomial (e i) (1 : MvPolynomial (Fin (baseN S)) 𝔽) by
        rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]; simp]
  rw [mul_assoc, MvPolynomial.C_mul', MvPolynomial.coeff_smul]
  simp [smul_eq_mul]


noncomputable def mkP (S : FrobSystem 𝔽) (H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    MvPolynomial (Fin S.NN) 𝔽 :=
  ∑ α : YIdx S.D H,
    MvPolynomial.rename (embBase S) (vQ α) * zMono S (yIdxFinsupp α)

private noncomputable def mkG (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽) :
    MvPolynomial (Fin S.NN) 𝔽 :=
  ∑ β : YIdx S.D Bd,
    MvPolynomial.rename (embBase S) (vG β) * zMono S (yIdxFinsupp β)

private lemma splitAlg_mkP (S : FrobSystem 𝔽) (H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    splitAlg S (mkP S H vQ) =
      ∑ α : YIdx S.D H,
        MvPolynomial.monomial (yIdxFinsupp α) (vQ α) := by
  classical
  dsimp [mkP]
  have h := splitAlg_sum_zMono S Finset.univ vQ (fun α => yIdxFinsupp α)
  simpa using h

private lemma splitAlg_mkG (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽) :
    splitAlg S (mkG S Bd vG) =
      ∑ β : YIdx S.D Bd,
        MvPolynomial.monomial (yIdxFinsupp β) (vG β) := by
  classical
  dsimp [mkG]
  have h := splitAlg_sum_zMono S Finset.univ vG (fun β => yIdxFinsupp β)
  simpa using h

private lemma splitAlg_powY_mkP (S : FrobSystem 𝔽) (J H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    splitAlg S (S.powY J (mkP S H vQ)) =
      ∑ α : YIdx S.D H,
        MvPolynomial.monomial (scaleExp (S := S) J (yIdxFinsupp α)) (vQ α) := by
  classical
  dsimp [mkP]
  rw [map_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α hi => ?_
  rw [map_mul, powY_renameBase, powY_zMono, map_mul, splitAlg_renameBase, splitAlg_zMono]
  rw [MvPolynomial.C_mul', MvPolynomial.smul_monomial]
  simp

private lemma coeff_splitAlg_mkG_mul (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽)
    (F : MvPolynomial (Fin S.NN) 𝔽) (ν : Fin S.D →₀ ℕ) :
    (splitAlg S (mkG S Bd vG * F)).coeff ν =
      ∑ β : YIdx S.D Bd, vG β *
        (splitAlg S (zMono S (yIdxFinsupp β) * F)).coeff ν := by
  classical
  dsimp [mkG]
  have h := coeff_splitAlg_zMono_mul S Finset.univ vG (fun β => yIdxFinsupp β) F ν
  simpa using h

private lemma splitAlg_mkG_totalDegree_le (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽) :
    (splitAlg S (mkG S Bd vG)).totalDegree ≤ Bd := by
  classical
  rw [splitAlg_mkG]
  refine (totalDegree_sum_le_forall_coeff _ _ fun β hβ => ?_)
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (yIdxFinsupp_sum_le β)

private lemma splitAlg_mkP_totalDegree_le (S : FrobSystem 𝔽) (H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    (splitAlg S (mkP S H vQ)).totalDegree ≤ H := by
  classical
  rw [splitAlg_mkP]
  refine (totalDegree_sum_le_forall_coeff _ _ fun α hα => ?_)
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (yIdxFinsupp_sum_le α)

private lemma mkP_totalDegree_le (S : FrobSystem 𝔽) (H d : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽)
    (hd : ∀ α, (vQ α).totalDegree ≤ d) :
    (mkP S H vQ).totalDegree ≤ d + H := by
  classical
  dsimp [mkP]
  refine (totalDegree_sum_le_forall_coeff _ _ fun α hα => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.rename (embBase S) (vQ α)).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le (embBase S) (vQ α)).trans (hd α)
  have h2 : (zMono S (yIdxFinsupp α)).totalDegree ≤ H :=
    (totalDegree_zMono_le S _).trans (yIdxFinsupp_sum_le α)
  exact Nat.add_le_add h1 h2

private lemma mkG_zdeg_le (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽) :
    ∀ μ ∈ (mkG S Bd vG).support, ∑ k : Fin S.D, μ (S.iY k) ≤ Bd :=
  zdeg_of_splitAlg_totalDegree_le S (splitAlg_mkG_totalDegree_le S Bd vG)

private lemma mkP_zdeg_le (S : FrobSystem 𝔽) (H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    ∀ μ ∈ (mkP S H vQ).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H :=
  zdeg_of_splitAlg_totalDegree_le S (splitAlg_mkP_totalDegree_le S H vQ)


private lemma coeff_splitAlg_mkP_mkG (S : FrobSystem 𝔽) {r : ℕ} (J H Bd : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽)
    (vG : Fin r → YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽)
    (F : Fin r → MvPolynomial (Fin S.NN) 𝔽) (ν : Fin S.D →₀ ℕ) :
    (splitAlg S (S.powY J (mkP S H vQ) +
      ∑ i : Fin r, mkG S Bd (vG i) * F i)).coeff ν =
      (∑ α : YIdx S.D H,
        if scaleExp (S := S) J (yIdxFinsupp α) = ν then vQ α else 0) +
      ∑ i : Fin r, ∑ β : YIdx S.D Bd,
        vG i β * (splitAlg S (zMono S (yIdxFinsupp β) * F i)).coeff ν := by
  classical
  rw [map_add, MvPolynomial.coeff_add, splitAlg_powY_mkP, MvPolynomial.coeff_sum]
  congr 1
  · refine Finset.sum_congr rfl fun α hα => ?_
    rw [MvPolynomial.coeff_monomial]
  · rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact coeff_splitAlg_mkG_mul S Bd (vG i) (F i) ν


lemma coeff_mem_baseCylIdeal_of_aeval_zero (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (Dpoly : MvPolynomial (Fin S.NN) 𝔽)
    (hD : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
      MvPolynomial.aeval w Dpoly = 0)
    (e : Fin S.D →₀ ℕ) : (splitAlg S Dpoly).coeff e ∈ baseCylIdeal S V := by
  classical
  intro w hw
  let evBase : MvPolynomial (Fin (baseN S)) 𝔽 →+* M :=
    (MvPolynomial.aeval (fun b => w (embBase S b))).toRingHom
  have hpoly : MvPolynomial.map evBase (splitAlg S Dpoly) = 0 := by
    apply MvPolynomial.funext
    intro y
    have h1 : MvPolynomial.aeval (withY S w y) Dpoly =
        MvPolynomial.eval₂Hom (RingHom.id M) y
          (MvPolynomial.map evBase (splitAlg S Dpoly)) := by
      rw [aeval_split_sum, aeval_map_split]
      refine Finset.sum_congr rfl fun e' he' => ?_
      congr 1
      · have hfun : (fun b => withY S w y (embBase S b)) =
            (fun b => w (embBase S b)) := by
          funext b
          exact withY_embBase S w y b
        rw [hfun]
        rfl
      · refine Finset.prod_congr rfl fun k hk => ?_
        rw [withY_iY]
    have hzero := hD (withY S w y) (withY_over hw y)
    rw [h1] at hzero
    simpa using hzero
  have hcoeff := congrArg (fun P : MvPolynomial (Fin S.D) M => P.coeff e) hpoly
  simp only [MvPolynomial.coeff_map, map_zero] at hcoeff
  have hbase : MvPolynomial.aeval (fun b => w (embBase S b))
      ((splitAlg S Dpoly).coeff e) = 0 := hcoeff
  rw [MvPolynomial.aeval_rename]
  exact hbase


private lemma scaleExp_sum {S : FrobSystem 𝔽} (J : ℕ) (e : Fin S.D →₀ ℕ) :
    (scaleExp (S := S) J e).sum (fun _ n => n) = J * e.sum (fun _ n => n) := by
  classical
  rw [Finsupp.sum_fintype _ _ (by intro; rfl)]
  have h1 : (∑ k : Fin S.D, (scaleExp (S := S) J e) k) =
      ∑ k : Fin S.D, J * e k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact scaleExp_apply J e k
  rw [h1, Finsupp.sum_fintype _ _ (by intro; rfl), Finset.mul_sum]

private lemma yIdxFinsupp_injective {D B : ℕ} :
    Function.Injective (fun α : YIdx D B => yIdxFinsupp α) := by
  intro a b h
  change yIdxFinsupp a = yIdxFinsupp b at h
  apply Subtype.ext
  funext k
  apply Fin.ext
  have hk := congrArg (fun f : Fin D →₀ ℕ => f k) h
  simpa [yIdxFinsupp_apply] using hk

private noncomputable def coeffVec (S : FrobSystem 𝔽) (B : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    YIdx S.D B → MvPolynomial (Fin (baseN S)) 𝔽 := fun α =>
  if yIdxFinsupp α ∈ (splitAlg S P).support then
    (splitAlg S P).coeff (yIdxFinsupp α) else 0

private lemma mkP_coeffVec (S : FrobSystem 𝔽) (B : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽)
    (hP : (splitAlg S P).totalDegree ≤ B) :
    mkP S B (coeffVec S B P) = P := by
  classical
  apply (splitAlg S).injective
  rw [splitAlg_mkP]
  have himage : (Finset.univ.filter fun α : YIdx S.D B =>
      yIdxFinsupp α ∈ (splitAlg S P).support).image yIdxFinsupp =
      (splitAlg S P).support := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_image] at he
      obtain ⟨α, hα, hαe⟩ := he
      rw [← hαe]
      exact (Finset.mem_filter.mp hα).2
    · intro he
      have hsum : e.sum (fun _ n => n) ≤ B :=
        (MvPolynomial.le_totalDegree he).trans hP
      let α : YIdx S.D B := toYIdx e hsum
      have hαe : yIdxFinsupp α = e := yIdxFinsupp_toYIdx e hsum
      rw [Finset.mem_image]
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hαe]; exact he⟩, hαe⟩
  calc
    (∑ α : YIdx S.D B,
        MvPolynomial.monomial (yIdxFinsupp α) (coeffVec S B P α)) =
      ∑ α ∈ Finset.univ.filter (fun α : YIdx S.D B =>
          yIdxFinsupp α ∈ (splitAlg S P).support),
          MvPolynomial.monomial (yIdxFinsupp α) (coeffVec S B P α) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α hα => ?_
        by_cases h : yIdxFinsupp α ∈ (splitAlg S P).support
        · simp [coeffVec, h]
        · simp [coeffVec, h]
    _ = ∑ e ∈ (splitAlg S P).support,
          MvPolynomial.monomial e ((splitAlg S P).coeff e) := by
        conv_rhs => rw [← himage]
        rw [Finset.sum_image (f := fun e : Fin S.D →₀ ℕ =>
            MvPolynomial.monomial e ((splitAlg S P).coeff e))
          (g := fun α : YIdx S.D B => yIdxFinsupp α)
          (s := Finset.univ.filter (fun α : YIdx S.D B =>
            yIdxFinsupp α ∈ (splitAlg S P).support))
          (fun a ha b hb hab => yIdxFinsupp_injective hab)]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hmem := (Finset.mem_filter.mp hα).2
        simp [coeffVec, hmem]
    _ = splitAlg S P := (MvPolynomial.as_sum (splitAlg S P)).symm

private lemma coeff_splitAlg_mkP_apply (S : FrobSystem 𝔽) (H : ℕ)
    (vQ : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) (ν : YIdx S.D H) :
    (splitAlg S (mkP S H vQ)).coeff (yIdxFinsupp ν) = vQ ν := by
  classical
  rw [splitAlg_mkP, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ν]
  · rw [MvPolynomial.coeff_monomial]
    simp
  · intro α hα hne
    rw [MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    exact hne (yIdxFinsupp_injective heq)
  · intro hnot
    exact absurd (Finset.mem_univ ν) hnot

private lemma coeff_splitAlg_mkG_apply (S : FrobSystem 𝔽) (Bd : ℕ)
    (vG : YIdx S.D Bd → MvPolynomial (Fin (baseN S)) 𝔽) (ν : YIdx S.D Bd) :
    (splitAlg S (mkG S Bd vG)).coeff (yIdxFinsupp ν) = vG ν := by
  classical
  rw [splitAlg_mkG, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single ν]
  · rw [MvPolynomial.coeff_monomial]
    simp
  · intro α hα hne
    rw [MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    exact hne (yIdxFinsupp_injective heq)
  · intro hnot
    exact absurd (Finset.mem_univ ν) hnot

private lemma coeff_splitAlg_renameBase_mul (S : FrobSystem 𝔽)
    (a : MvPolynomial (Fin (baseN S)) 𝔽) (P : MvPolynomial (Fin S.NN) 𝔽)
    (e : Fin S.D →₀ ℕ) :
    (splitAlg S (MvPolynomial.rename (embBase S) a * P)).coeff e =
      a * (splitAlg S P).coeff e := by
  rw [map_mul, splitAlg_renameBase, MvPolynomial.C_mul', MvPolynomial.coeff_smul]
  simp [smul_eq_mul]

private lemma coeff_splitAlg_powY_mkP_apply (S : FrobSystem 𝔽) (J H : ℕ)
    (v : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) (e : Fin S.D →₀ ℕ) :
    (splitAlg S (S.powY J (mkP S H v))).coeff e =
      ∑ α : YIdx S.D H,
        if scaleExp (S := S) J (yIdxFinsupp α) = e then v α else 0 := by
  classical
  rw [splitAlg_powY_mkP, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [MvPolynomial.coeff_monomial]

private lemma mem_baseCylIdeal_of_coeff_mem (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (f : MvPolynomial (Fin S.NN) 𝔽)
    (h : ∀ e ∈ (splitAlg S f).support, (splitAlg S f).coeff e ∈ baseCylIdeal S V) :
    ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
      MvPolynomial.aeval w f = 0 :=
  fun w hw => eval_coeff_mem_baseCylIdeal S V w hw f h

private lemma mkP_linear_comb (S : FrobSystem 𝔽) (H : ℕ) {ι : Type*}
    (s : Finset ι) (a : MvPolynomial (Fin (baseN S)) 𝔽)
    (v : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽)
    (w : ι → YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽)
    (lam : ι → MvPolynomial (Fin (baseN S)) 𝔽) :
    mkP S H (fun α => a * v α - ∑ k ∈ s, lam k * w k α) =
      MvPolynomial.rename (embBase S) a * mkP S H v -
        ∑ k ∈ s, MvPolynomial.rename (embBase S) (lam k) * mkP S H (w k) := by
  classical
  dsimp [mkP]
  have h1 : MvPolynomial.rename (embBase S) a *
      (∑ α : YIdx S.D H,
        MvPolynomial.rename (embBase S) (v α) * zMono S (yIdxFinsupp α)) =
      ∑ α : YIdx S.D H,
        MvPolynomial.rename (embBase S) (a * v α) * zMono S (yIdxFinsupp α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← mul_assoc, ← map_mul]
  have h2 : (∑ k ∈ s, MvPolynomial.rename (embBase S) (lam k) *
        (∑ α : YIdx S.D H,
          MvPolynomial.rename (embBase S) (w k α) * zMono S (yIdxFinsupp α))) =
      ∑ α : YIdx S.D H,
        (∑ k ∈ s, MvPolynomial.rename (embBase S) (lam k * w k α)) *
          zMono S (yIdxFinsupp α) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_assoc, ← map_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [map_sub, map_sum, sub_mul, Finset.sum_mul]


private lemma totalDegree_C_mul_le (S : FrobSystem 𝔽) (a : MvPolynomial (Fin (baseN S)) 𝔽)
    (P : MvPolynomial (Fin S.D) (MvPolynomial (Fin (baseN S)) 𝔽)) :
    (MvPolynomial.C a * P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.C_mul', MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hmP : m ∈ P.support := MvPolynomial.support_smul hm
  exact Finset.le_sup (f := fun s : Fin S.D →₀ ℕ => s.sum fun _ e => e) hmP

private lemma exists_renameBase_of_isBase (S : FrobSystem 𝔽)
    {f : MvPolynomial (Fin S.NN) 𝔽} (hf : S.IsBase f) :
    ∃ g : MvPolynomial (Fin (baseN S)) 𝔽, MvPolynomial.rename (embBase S) g = f := by
  classical
  have hsupp : ∀ e ∈ (splitAlg S f).support, e = 0 := by
    intro e he
    have hc : (splitAlg S f).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [splitAlg_coeff_sum] at hc
    obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    by_cases hcond : yExpOf S μ = e
    · rw [if_pos hcond] at hterm
      have hμsupp : f.coeff μ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hterm
        exact hterm rfl
      have hy : yExpOf S μ = 0 := by
        ext k
        rw [yExpOf_apply]
        exact hf μ (MvPolynomial.mem_support_iff.mpr hμsupp) k
      exact hcond.symm.trans hy
    · rw [if_neg hcond] at hterm
      exact absurd rfl hterm
  let g : MvPolynomial (Fin (baseN S)) 𝔽 := (splitAlg S f).coeff 0
  have hsplit : splitAlg S f = MvPolynomial.C g := by
    by_cases h0 : (0 : Fin S.D →₀ ℕ) ∈ (splitAlg S f).support
    · rw [show splitAlg S f =
          ∑ e ∈ (splitAlg S f).support,
            MvPolynomial.monomial e ((splitAlg S f).coeff e) from
        MvPolynomial.as_sum (splitAlg S f)]
      rw [Finset.sum_eq_single 0]
      · rw [MvPolynomial.monomial_zero']
      · intro e he hne
        exact absurd (hsupp e he) hne
      · intro hnot
        exact absurd h0 hnot
    · have hempty : (splitAlg S f).support = ∅ := by
        ext μ
        constructor
        · intro hμ
          have hμ0 := hsupp μ hμ
          subst hμ0
          exact False.elim (h0 hμ)
        · intro hμ
          exact absurd hμ (by simp)
      have hzero : splitAlg S f = 0 := by
        rw [show splitAlg S f =
            ∑ e ∈ (splitAlg S f).support,
              MvPolynomial.monomial e ((splitAlg S f).coeff e) from
          MvPolynomial.as_sum (splitAlg S f)]
        rw [hempty]
        simp
      have hg0 : g = 0 := by
        dsimp [g]
        exact MvPolynomial.notMem_support_iff.mp h0
      rw [hzero, hg0, map_zero]
  have hthis : splitAlg S (MvPolynomial.rename (embBase S) g) = splitAlg S f := by
    rw [splitAlg_renameBase]
    exact hsplit.symm
  exact ⟨g, (splitAlg S).injective hthis⟩

private lemma renameBase_mul_mkP (S : FrobSystem 𝔽) (H : ℕ)
    (a : MvPolynomial (Fin (baseN S)) 𝔽)
    (v : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) :
    MvPolynomial.rename (embBase S) a * mkP S H v =
      mkP S H (fun α => a * v α) := by
  classical
  dsimp [mkP]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← mul_assoc, ← map_mul]

private lemma coeff_splitAlg_renameBase_mkP (S : FrobSystem 𝔽) (H : ℕ)
    (a : MvPolynomial (Fin (baseN S)) 𝔽)
    (v : YIdx S.D H → MvPolynomial (Fin (baseN S)) 𝔽) (ν : YIdx S.D H) :
    (splitAlg S (MvPolynomial.rename (embBase S) a * mkP S H v)).coeff
      (yIdxFinsupp ν) = a * v ν := by
  rw [renameBase_mul_mkP, coeff_splitAlg_mkP_apply]

private lemma mkG_coeffVec (S : FrobSystem 𝔽) (B : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽)
    (hP : (splitAlg S P).totalDegree ≤ B) :
    mkG S B (coeffVec S B P) = P := by
  classical
  apply (splitAlg S).injective
  rw [splitAlg_mkG]
  have himage : (Finset.univ.filter fun α : YIdx S.D B =>
      yIdxFinsupp α ∈ (splitAlg S P).support).image yIdxFinsupp =
      (splitAlg S P).support := by
    ext e
    constructor
    · intro he
      rw [Finset.mem_image] at he
      obtain ⟨α, hα, hαe⟩ := he
      rw [← hαe]
      exact (Finset.mem_filter.mp hα).2
    · intro he
      have hsum : e.sum (fun _ n => n) ≤ B :=
        (MvPolynomial.le_totalDegree he).trans hP
      let α : YIdx S.D B := toYIdx e hsum
      have hαe : yIdxFinsupp α = e := yIdxFinsupp_toYIdx e hsum
      rw [Finset.mem_image]
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hαe]; exact he⟩, hαe⟩
  calc
    (∑ α : YIdx S.D B,
        MvPolynomial.monomial (yIdxFinsupp α) (coeffVec S B P α)) =
      ∑ α ∈ Finset.univ.filter (fun α : YIdx S.D B =>
          yIdxFinsupp α ∈ (splitAlg S P).support),
          MvPolynomial.monomial (yIdxFinsupp α) (coeffVec S B P α) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun α hα => ?_
        by_cases h : yIdxFinsupp α ∈ (splitAlg S P).support
        · simp [coeffVec, h]
        · simp [coeffVec, h]
    _ = ∑ e ∈ (splitAlg S P).support,
          MvPolynomial.monomial e ((splitAlg S P).coeff e) := by
        conv_rhs => rw [← himage]
        rw [Finset.sum_image (f := fun e : Fin S.D →₀ ℕ =>
            MvPolynomial.monomial e ((splitAlg S P).coeff e))
          (g := fun α : YIdx S.D B => yIdxFinsupp α)
          (s := Finset.univ.filter (fun α : YIdx S.D B =>
            yIdxFinsupp α ∈ (splitAlg S P).support))
          (fun a ha b hb hab => yIdxFinsupp_injective hab)]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hmem := (Finset.mem_filter.mp hα).2
        simp [coeffVec, hmem]
    _ = splitAlg S P := (MvPolynomial.as_sum (splitAlg S P)).symm

set_option maxHeartbeats 4000000 in
/-- L5-a1 helper 2 (paper `lem:vertical`, paragraph 3, linear algebra). Given `Rel` for every
element of `𝒥_{J,H}`, the solution space of the homogeneous system over `𝖥` is spanned by
polynomial vectors of bounded size and degree (nonzero maximal minor and Cramer,
`Var.exists_cramer_kernel`, `Var.exists_nonzero_maximal_minor`). Output: `n` basis polynomials
with `Rel`, `indep` and `span`. Depends only on the bound `K₁` of helper 1. SORRIED. -/
theorem l5a1_kernel_basis (S : FrobSystem 𝔽) : ∀ K₁ : ℕ, ∃ K₂ : ℕ, ∀ (V : Set (Fin S.m → M))
    (W : Set (Fin S.NN → M)) (dV H J Bd r : ℕ) (F : Fin r → MvPolynomial (Fin S.NN) 𝔽),
    Var.IsIrredOver 𝔽 M V → Var.IsIrredOver 𝔽 M W →
    (∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) → Var.deg V ≤ (dV : ℕ∞) → Var.deg W ≤ (H : ℕ∞) →
    r ≤ (dV + H + 2) ^ K₁ → Bd ≤ (dV + H + 2) ^ K₁ → (∀ i, (F i).totalDegree ≤ (dV + H + 2) ^ K₁) →
    (∀ i, ∀ w ∈ W, aeval w (F i) = 0) →
    (∀ Q : MvPolynomial (Fin S.NN) 𝔽, (∀ μ ∈ Q.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) →
      S.powY J Q ∈ vanishingIdeal 𝔽 W → l5a1_Rel S V F J Bd Q) →
    ∃ (n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽), n ≤ (dV + H + 2) ^ K₂ ∧
      (∀ j, (P j).totalDegree ≤ (dV + H + 2) ^ K₂) ∧
      (∀ j, ∀ μ ∈ (P j).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) ∧
      (∀ j, l5a1_Rel S V F J Bd (P j)) ∧ l5a1_Indep S V P ∧ l5a1_Span S V W J H P := by
  intro K₁
  refine ⟨4 * (K₁ + 1) * (S.D + 2) + 10, ?_⟩
  intro V W dV H J Bd r F hV hW hsub hdV hH hr hBd hFd hFv hrel
  classical
  let Qb := dV + H + 2
  let Kdeg := Qb ^ K₁
  let Mrow := max (H * J) (Bd + Kdeg)
  let colT := YIdx S.D H ⊕ (Fin r × YIdx S.D Bd)
  let eRow : YIdx S.D Mrow ≃ Fin (Fintype.card (YIdx S.D Mrow)) := Fintype.equivFin _
  let eCol : colT ≃ Fin (Fintype.card colT) := Fintype.equivFin _
  let entry : YIdx S.D Mrow → colT → MvPolynomial (Fin (baseN S)) 𝔽 := fun row col =>
    match col with
    | Sum.inl α =>
        if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp row then 1 else 0
    | Sum.inr iβ =>
        (splitAlg S (zMono S (yIdxFinsupp iβ.2) * F iβ.1)).coeff (yIdxFinsupp row)
  let A : Matrix (Fin (Fintype.card (YIdx S.D Mrow))) (Fin (Fintype.card colT))
      (MvPolynomial (Fin (baseN S)) 𝔽) := fun i j => entry (eRow.symm i) (eCol.symm j)
  have hAdeg : ∀ i j, (A i j).totalDegree ≤ Bd + Kdeg := by
    intro i j
    dsimp [A, entry]
    cases hc : eCol.symm j with
    | inl α =>
        dsimp [entry]
        split_ifs <;> simp [Nat.zero_le]
    | inr iβ =>
        refine (totalDegree_splitAlg_coeff_le S _ _).trans ?_
        have h1 : (zMono S (yIdxFinsupp iβ.2)).totalDegree ≤ Bd :=
          (totalDegree_zMono_le S _).trans (yIdxFinsupp_sum_le iβ.2)
        have h2 : (F iβ.1).totalDegree ≤ Kdeg := hFd iβ.1
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)
  have hp0 : (baseCylIdeal S V).IsPrime := baseCylIdeal_isPrime S V hV
  haveI : (baseCylIdeal S V).IsPrime := hp0
  let R0 := MvPolynomial (Fin (baseN S)) 𝔽
  let K0 := FractionRing (R0 ⧸ baseCylIdeal S V)
  let AbarK : Matrix (Fin (Fintype.card (YIdx S.D Mrow))) (Fin (Fintype.card colT)) K0 :=
    A.map (fun x => algebraMap (R0 ⧸ baseCylIdeal S V) K0
      (Ideal.Quotient.mk (baseCylIdeal S V) x))
  let ρ := AbarK.rank
  obtain ⟨φ0, v0, hφ0_not, hφ0_deg, hv0_deg, hv0_mem, hv0_span⟩ :=
    l5a1b_cramer_mod_gen (n := baseN S) A hAdeg (baseCylIdeal S V)
  let vCol : Fin (Fintype.card colT - ρ) → colT → R0 := fun k c => v0 k (eCol c)
  let Pfun : Fin (Fintype.card colT - ρ) → MvPolynomial (Fin S.NN) 𝔽 := fun k =>
    mkP S H (fun α => vCol k (Sum.inl α))
  let Gfun : Fin (Fintype.card colT - ρ) → Fin r → MvPolynomial (Fin S.NN) 𝔽 := fun k i =>
    mkG S Bd (fun β => vCol k (Sum.inr (i, β)))
  let Dfun : Fin (Fintype.card colT - ρ) → MvPolynomial (Fin S.NN) 𝔽 := fun k =>
    S.powY J (Pfun k) + ∑ i : Fin r, Gfun k i * F i
  have hrow_eq : ∀ k (ν : YIdx S.D Mrow),
      (splitAlg S (Dfun k)).coeff (yIdxFinsupp ν) = (A.mulVec (v0 k)) (eRow ν) := by
    intro k ν
    dsimp [Dfun, Pfun, Gfun]
    rw [coeff_splitAlg_mkP_mkG S J H Bd (fun α => vCol k (Sum.inl α))
      (fun i β => vCol k (Sum.inr (i, β))) F (yIdxFinsupp ν)]
    have hmv : (A.mulVec (v0 k)) (eRow ν) =
        ∑ c : colT, entry ν c * vCol k c := by
      have hdot : (A.mulVec (v0 k)) (eRow ν) =
          ∑ j : Fin (Fintype.card colT), entry ν (eCol.symm j) * v0 k j := by
        simp [A, Matrix.mulVec, dotProduct]
      rw [hdot, ← Equiv.sum_comp eCol (fun j : Fin (Fintype.card colT) =>
        entry ν (eCol.symm j) * v0 k j)]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [vCol]
    rw [hmv]
    change (∑ α : YIdx S.D H,
        if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν then
          vCol k (Sum.inl α) else 0) +
      ∑ i : Fin r, ∑ β : YIdx S.D Bd,
        vCol k (Sum.inr (i, β)) *
          (splitAlg S (zMono S (yIdxFinsupp β) * F i)).coeff (yIdxFinsupp ν) =
      ∑ c : YIdx S.D H ⊕ (Fin r × YIdx S.D Bd), entry ν c * vCol k c
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun α hα => ?_
      dsimp [entry]
      by_cases h : scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν
      · simp [h]
      · simp [h]
    · refine Finset.sum_congr rfl fun i hi => ?_
      refine Finset.sum_congr rfl fun β hβ => ?_
      dsimp [entry]
      rw [mul_comm]
  have hrow_mem : ∀ k (ν : YIdx S.D Mrow),
      (splitAlg S (Dfun k)).coeff (yIdxFinsupp ν) ∈ baseCylIdeal S V := by
    intro k ν
    rw [hrow_eq]
    exact hv0_mem k (eRow ν)
  have hPdeg : ∀ k, (splitAlg S (S.powY J (Pfun k))).totalDegree ≤ J * H := by
    intro k
    dsimp [Pfun]
    rw [splitAlg_powY_mkP]
    refine (totalDegree_sum_le_forall_coeff _ _ fun α hα => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change (scaleExp (S := S) J (yIdxFinsupp α)).sum (fun _ n => n) ≤ J * H
    rw [scaleExp_sum]
    exact Nat.mul_le_mul_left J (yIdxFinsupp_sum_le α)
  have hMJ : J * H ≤ Mrow := by
    rw [mul_comm]
    exact le_max_left _ _
  have hBK : Bd + Kdeg ≤ Mrow := le_max_right _ _
  have hD_deg : ∀ k, (splitAlg S (Dfun k)).totalDegree ≤ Mrow := by
    intro k
    dsimp [Dfun]
    rw [map_add, map_sum]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (hPdeg k).trans hMJ
    · refine (totalDegree_sum_le_forall_coeff _ _ fun i hi => ?_).trans hBK
      dsimp [Gfun]
      rw [map_mul]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      exact Nat.add_le_add (splitAlg_mkG_totalDegree_le S Bd _)
        ((splitAlg_totalDegree_le S (F i)).trans (hFd i))
  have hcoeff_mem : ∀ k, ∀ e ∈ (splitAlg S (Dfun k)).support,
      (splitAlg S (Dfun k)).coeff e ∈ baseCylIdeal S V := by
    intro k e he
    have hesum : e.sum (fun _ n => n) ≤ Mrow :=
      (MvPolynomial.le_totalDegree he).trans (hD_deg k)
    let ν : YIdx S.D Mrow := toYIdx e hesum
    have hν : yIdxFinsupp ν = e := yIdxFinsupp_toYIdx e hesum
    rw [← hν]
    exact hrow_mem k ν
  have hD_vanish : ∀ k, ∀ w : Fin S.NN → M,
      (fun i => w (S.ix i)) ∈ V → MvPolynomial.aeval w (Dfun k) = 0 := by
    intro k w hw
    exact eval_coeff_mem_baseCylIdeal S V w hw (Dfun k) (hcoeff_mem k)
  have hVexists : ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V := by
    obtain ⟨x, hx⟩ := hV.2.1
    refine ⟨fun j => if h : (j : ℕ) < S.m then x ⟨j, h⟩ else 0, ?_⟩
    have hfun : (fun i => (if h : (S.ix i : Fin S.NN).val < S.m then
        x ⟨(S.ix i : Fin S.NN).val, h⟩ else 0)) = x := by
      funext i
      simp [FrobSystem.ix]
    rwa [hfun]
  have hRel : ∀ k, l5a1_Rel S V F J Bd (Pfun k) := by
    intro k
    refine ⟨1, ?_, ?_, fun i => -Gfun k i, ?_, ?_⟩
    · intro μ hμ kY
      have hμ0 : μ = 0 := by
        simpa [MvPolynomial.support_one] using hμ
      rw [hμ0]
      simp
    · obtain ⟨w, hw⟩ := hVexists
      refine ⟨w, hw, ?_⟩
      simp
    · intro i μ hμ
      have hmem : μ ∈ (Gfun k i).support := by
        simpa [MvPolynomial.support_neg] using hμ
      exact mkG_zdeg_le S Bd (fun β => vCol k (Sum.inr (i, β))) μ hmem
    · intro w hw
      have hz := hD_vanish k w hw
      dsimp [Dfun] at hz
      rw [map_add, map_sum] at hz
      simp only [map_mul] at hz
      rw [one_mul]
      have hneg : (∑ i : Fin r, MvPolynomial.aeval w (-Gfun k i) *
          MvPolynomial.aeval w (F i)) =
          -(∑ i : Fin r, MvPolynomial.aeval w (Gfun k i) *
            MvPolynomial.aeval w (F i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_neg]
        ring
      rw [hneg]
      linear_combination hz
  have hSpan_full : l5a1_Span S V W J H Pfun := by
    intro Q hQz hQvan
    obtain ⟨φ, hφbase, hφne, g, hgz, hgrel⟩ := hrel Q hQz hQvan
    obtain ⟨φb, hφb⟩ := exists_renameBase_of_isBase S hφbase
    have hQdeg : (splitAlg S Q).totalDegree ≤ H := splitAlg_totalDegree_le_of_zdeg S hQz
    let cFull : colT → R0 := fun c =>
      match c with
      | Sum.inl α => φb * coeffVec S H Q α
      | Sum.inr iβ => -coeffVec S Bd (g iβ.1) iβ.2
    let cIndex : Fin (Fintype.card colT) → R0 := fun j => cFull (eCol.symm j)
    let Dpoly : MvPolynomial (Fin S.NN) 𝔽 :=
      φ * S.powY J Q - ∑ i : Fin r, g i * F i
    have hD_vanish : ∀ w : Fin S.NN → M,
        (fun i => w (S.ix i)) ∈ V → MvPolynomial.aeval w Dpoly = 0 := by
      intro w hw
      have hEq := hgrel w hw
      dsimp [Dpoly]
      rw [map_sub, map_sum]
      simp only [map_mul]
      have hEq' : MvPolynomial.aeval w φ * MvPolynomial.aeval w (S.powY J Q) =
          ∑ i : Fin r, MvPolynomial.aeval w (g i) * MvPolynomial.aeval w (F i) := by
        simpa [map_mul] using hEq
      rw [hEq', sub_self]
    have hA_mulvec : ∀ ν : YIdx S.D Mrow,
        (A.mulVec cIndex) (eRow ν) = (splitAlg S Dpoly).coeff (yIdxFinsupp ν) := by
      intro ν
      have hmv : (A.mulVec cIndex) (eRow ν) = ∑ c : colT, entry ν c * cFull c := by
        have hdot : (A.mulVec cIndex) (eRow ν) =
            ∑ j : Fin (Fintype.card colT), entry ν (eCol.symm j) * cIndex j := by
          simp [A, Matrix.mulVec, dotProduct]
        rw [hdot, ← Equiv.sum_comp eCol (fun j : Fin (Fintype.card colT) =>
          entry ν (eCol.symm j) * cIndex j)]
        refine Finset.sum_congr rfl fun c hc => ?_
        simp [cIndex]
      have hQmk : mkP S H (coeffVec S H Q) = Q := mkP_coeffVec S H Q hQdeg
      have htermQ : (splitAlg S (φ * S.powY J Q)).coeff (yIdxFinsupp ν) =
          ∑ α : YIdx S.D H,
            (if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν then 1 else 0) *
              (φb * coeffVec S H Q α) := by
        have hφQ : φ * S.powY J Q =
            MvPolynomial.rename (embBase S) φb *
              S.powY J (mkP S H (coeffVec S H Q)) := by
          conv_lhs => rw [← hQmk]
          rw [hφb]
        rw [hφQ, coeff_splitAlg_renameBase_mul]
        have hpow := coeff_splitAlg_powY_mkP_apply S J H (coeffVec S H Q)
          (yIdxFinsupp ν)
        calc φb * (splitAlg S
              (S.powY J (mkP S H (coeffVec S H Q)))).coeff (yIdxFinsupp ν)
            = φb * (∑ α : YIdx S.D H,
                if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν
                  then coeffVec S H Q α else 0) := by rw [hpow]
          _ = ∑ α : YIdx S.D H,
                (if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν then 1 else 0) *
                  (φb * coeffVec S H Q α) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α hα => ?_
              split_ifs <;> simp
      have htermG : ∀ i : Fin r,
          (splitAlg S (g i * F i)).coeff (yIdxFinsupp ν) =
            ∑ β : YIdx S.D Bd,
              coeffVec S Bd (g i) β *
                (splitAlg S (zMono S (yIdxFinsupp β) * F i)).coeff (yIdxFinsupp ν) := by
        intro i
        have hgdeg : (splitAlg S (g i)).totalDegree ≤ Bd :=
          splitAlg_totalDegree_le_of_zdeg S (hgz i)
        conv_lhs => rw [← mkG_coeffVec S Bd (g i) hgdeg]
        exact coeff_splitAlg_mkG_mul S Bd (coeffVec S Bd (g i)) (F i) (yIdxFinsupp ν)
      rw [hmv, Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp [Dpoly]
      rw [map_sub, map_sum, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
      rw [htermQ]
      simp_rw [htermG]
      have hL : (∑ α : YIdx S.D H, entry ν (Sum.inl α) * cFull (Sum.inl α)) =
          ∑ α : YIdx S.D H,
            (if scaleExp (S := S) J (yIdxFinsupp α) = yIdxFinsupp ν then 1 else 0) *
              (φb * coeffVec S H Q α) := by
        refine Finset.sum_congr rfl fun α hα => ?_
        simp [entry, cFull]
      have hR : (∑ i : Fin r, ∑ β : YIdx S.D Bd,
            entry ν (Sum.inr (i, β)) * cFull (Sum.inr (i, β))) =
          -(∑ i : Fin r, ∑ β : YIdx S.D Bd,
            coeffVec S Bd (g i) β *
              (splitAlg S (zMono S (yIdxFinsupp β) * F i)).coeff (yIdxFinsupp ν)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp [entry, cFull]
        ring
      rw [hL, hR]
      ring
    have hAmem : ∀ i, A.mulVec cIndex i ∈ baseCylIdeal S V := by
      intro i
      have hν := coeff_mem_baseCylIdeal_of_aeval_zero S V Dpoly hD_vanish
        (yIdxFinsupp (eRow.symm i))
      rw [← hA_mulvec (eRow.symm i)] at hν
      simpa [eRow] using hν
    obtain ⟨lam, hlam⟩ := hv0_span cIndex hAmem
    let φ' : MvPolynomial (Fin S.NN) 𝔽 :=
      MvPolynomial.rename (embBase S) (φ0 * φb)
    have hφ0_not' : φ0 ∉ baseCylIdeal S V := hφ0_not
    have hφb_not : φb ∉ baseCylIdeal S V := by
      intro hmem
      obtain ⟨wφ, hwφ, hφne⟩ := hφne
      have hzero : MvPolynomial.aeval wφ (MvPolynomial.rename (embBase S) φb) = 0 :=
        hmem wφ hwφ
      rw [hφb] at hzero
      exact hφne hzero
    have hprod_not : φ0 * φb ∉ baseCylIdeal S V := by
      intro hprod
      rcases hp0.mem_or_mem hprod with h | h
      · exact hφ0_not' h
      · exact hφb_not h
    have hφ'base : S.IsBase φ' := isBase_renameBase S (φ0 * φb)
    have hφ'ne : ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧
        MvPolynomial.aeval w φ' ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hmem : φ0 * φb ∈ baseCylIdeal S V := by
        intro w hw
        simpa [φ'] using hno w hw
      exact hprod_not hmem
    let cAll : Fin (Fintype.card colT - ρ) → MvPolynomial (Fin S.NN) 𝔽 :=
      fun k => MvPolynomial.rename (embBase S) (lam k)
    have hcAllbase : ∀ k, S.IsBase (cAll k) := fun k => isBase_renameBase S (lam k)
    let Dspan : MvPolynomial (Fin S.NN) 𝔽 :=
      φ' * Q - ∑ k : Fin (Fintype.card colT - ρ), cAll k * Pfun k
    have hcoeff_span_mem : ∀ ν : YIdx S.D H,
        (splitAlg S Dspan).coeff (yIdxFinsupp ν) ∈ baseCylIdeal S V := by
      intro ν
      have hrelcoeff := hlam (eCol (Sum.inl ν))
      have hrelcoeff' : φ0 * (φb * coeffVec S H Q ν) -
          ∑ k : Fin (Fintype.card colT - ρ), lam k * vCol k (Sum.inl ν) ∈
            baseCylIdeal S V := by
        simpa [cIndex, cFull, vCol] using hrelcoeff
      have hQmk : mkP S H (coeffVec S H Q) = Q := mkP_coeffVec S H Q hQdeg
      have hcoeff_eq : (splitAlg S Dspan).coeff (yIdxFinsupp ν) =
          φ0 * (φb * coeffVec S H Q ν) -
            ∑ k : Fin (Fintype.card colT - ρ), lam k * vCol k (Sum.inl ν) := by
        dsimp [Dspan, φ', cAll]
        rw [map_sub, map_sum, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
        conv_lhs => rw [← hQmk]
        rw [coeff_splitAlg_renameBase_mul]
        rw [coeff_splitAlg_mkP_apply]
        have hsum : (∑ k : Fin (Fintype.card colT - ρ),
              (splitAlg S (MvPolynomial.rename (embBase S) (lam k) * Pfun k)).coeff
                (yIdxFinsupp ν)) =
            ∑ k : Fin (Fintype.card colT - ρ), lam k * vCol k (Sum.inl ν) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          dsimp [Pfun]
          exact coeff_splitAlg_renameBase_mkP S H (lam k)
            (fun α => vCol k (Sum.inl α)) ν
        rw [hsum]
        ring
      rw [hcoeff_eq]
      exact hrelcoeff'
    have hDspan_deg : (splitAlg S Dspan).totalDegree ≤ H := by
      dsimp [Dspan, φ']
      rw [map_sub, map_sum]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [map_mul, splitAlg_renameBase]
        exact (totalDegree_C_mul_le S (φ0 * φb) (splitAlg S Q)).trans hQdeg
      · refine (totalDegree_sum_le_forall_coeff _ _ fun k hk => ?_)
        rw [map_mul, splitAlg_renameBase]
        refine (totalDegree_C_mul_le S (lam k) (splitAlg S (Pfun k))).trans ?_
        dsimp [Pfun]
        exact splitAlg_mkP_totalDegree_le S H _
    have hDspan_vanish : ∀ w : Fin S.NN → M,
        (fun i => w (S.ix i)) ∈ V → MvPolynomial.aeval w Dspan = 0 := by
      intro w hw
      refine eval_coeff_mem_baseCylIdeal S V w hw Dspan ?_
      intro e he
      have hsum : e.sum (fun _ n => n) ≤ H :=
        (MvPolynomial.le_totalDegree he).trans hDspan_deg
      let ν : YIdx S.D H := toYIdx e hsum
      have hν : yIdxFinsupp ν = e := yIdxFinsupp_toYIdx e hsum
      rw [← hν]
      exact hcoeff_span_mem ν
    exact ⟨φ', cAll, hφ'base, hcAllbase, hφ'ne, hDspan_vanish⟩
  let eQ : YIdx S.D H ≃ Fin (Fintype.card (YIdx S.D H)) := Fintype.equivFin _
  let q0 : R0 →+* K0 :=
    (algebraMap (R0 ⧸ baseCylIdeal S V) K0).comp
      (Ideal.Quotient.mk (baseCylIdeal S V))
  let MQ : Matrix (Fin (Fintype.card (YIdx S.D H)))
      (Fin (Fintype.card colT - ρ)) R0 :=
    fun i k => vCol k (Sum.inl (eQ.symm i))
  let MQbar : Matrix (Fin (Fintype.card (YIdx S.D H)))
      (Fin (Fintype.card colT - ρ)) K0 := MQ.map q0
  have hq0ker : ∀ x : R0, q0 x = 0 ↔ x ∈ baseCylIdeal S V := by
    intro x
    constructor
    · intro hx
      have h1 : algebraMap (R0 ⧸ baseCylIdeal S V) K0
          (Ideal.Quotient.mk (baseCylIdeal S V) x) = 0 := hx
      have h2 := (IsFractionRing.injective (R0 ⧸ baseCylIdeal S V) K0)
        (by simpa using h1)
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
    · intro hx
      have h2 : Ideal.Quotient.mk (baseCylIdeal S V) x = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      change (algebraMap (R0 ⧸ baseCylIdeal S V) K0)
        (Ideal.Quotient.mk (baseCylIdeal S V) x) = 0
      rw [h2, map_zero]
  let ρQ := MQbar.rank
  obtain ⟨Rq, Cq, hdetQ, hspanQ⟩ := Var.exists_nonzero_maximal_minor MQbar
  let BQ : Matrix (Fin ρQ) (Fin ρQ) R0 := MQ.submatrix Rq Cq
  let ΔQ : R0 := BQ.det
  have hqΔ : q0 ΔQ = (MQbar.submatrix Rq Cq).det := by
    dsimp [ΔQ, BQ]
    rw [RingHom.map_det]
    congr 1
  have hΔQ_not : ΔQ ∉ baseCylIdeal S V := by
    intro hmem
    have h0 : q0 ΔQ = 0 := (hq0ker ΔQ).mpr hmem
    rw [hqΔ] at h0
    exact hdetQ h0
  have hqΔ_ne : q0 ΔQ ≠ 0 := fun h => hΔQ_not ((hq0ker ΔQ).mp h)
  let βQ : Fin (Fintype.card colT - ρ) → Fin ρQ → R0 := fun k p =>
    (BQ.adjugate.mulVec (fun q => MQ (Rq q) k)) p
  let Bbar : Matrix (Fin ρQ) (Fin ρQ) K0 := MQbar.submatrix Rq Cq
  have hβbar : ∀ k (p : Fin ρQ),
      q0 (βQ k p) =
        (Bbar.adjugate.mulVec (fun q => MQbar (Rq q) k)) p := by
    intro k p
    have hmap := RingHom.map_mulVec q0 BQ.adjugate (fun q => MQ (Rq q) k) p
    have hBmap : q0.mapMatrix BQ = Bbar := by
      ext i j
      simp [BQ, Bbar, MQbar]
    dsimp [βQ]
    rw [hmap]
    change (q0.mapMatrix BQ.adjugate).mulVec
      (fun q => q0 (MQ (Rq q) k)) p = _
    rw [RingHom.map_adjugate, hBmap]
    rfl
  have hBadj : ∀ k : Fin (Fintype.card colT - ρ),
      Bbar.mulVec (Bbar.adjugate.mulVec (fun q => MQbar (Rq q) k)) =
        (q0 ΔQ) • (fun q => MQbar (Rq q) k) := by
    intro k
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, ← hqΔ, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hrelK : ∀ (i : Fin (Fintype.card (YIdx S.D H)))
      (k : Fin (Fintype.card colT - ρ)),
      q0 ΔQ * MQbar i k =
        ∑ p : Fin ρQ, MQbar i (Cq p) * q0 (βQ k p) := by
    intro i k
    obtain ⟨α, hα⟩ :=
      (Submodule.mem_span_range_iff_exists_fun K0).mp (hspanQ i)
    have hrowx : ∀ j, MQbar i j = ∑ q : Fin ρQ, α q * MQbar (Rq q) j := by
      intro j
      have h := congrFun hα j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
    have hβvec : (fun p : Fin ρQ => q0 (βQ k p)) =
        Bbar.adjugate.mulVec (fun q => MQbar (Rq q) k) := by
      ext p
      exact hβbar k p
    have hbadj : ∀ q : Fin ρQ,
        (∑ p : Fin ρQ, Bbar q p * q0 (βQ k p)) =
          q0 ΔQ * MQbar (Rq q) k := by
      intro q
      have h := congrFun (hBadj k) q
      have h' : (Bbar.mulVec (fun p => q0 (βQ k p))) q =
          (q0 ΔQ • (fun q => MQbar (Rq q) k)) q := by
        rw [hβvec]
        exact h
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h'
    calc
      q0 ΔQ * MQbar i k
          = ∑ q : Fin ρQ, α q * (q0 ΔQ * MQbar (Rq q) k) := by
            rw [hrowx k, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            ring
      _ = ∑ q : Fin ρQ, α q *
            (∑ p : Fin ρQ, Bbar q p * q0 (βQ k p)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [hbadj q]
      _ = ∑ p : Fin ρQ, (∑ q : Fin ρQ, α q * Bbar q p) *
            q0 (βQ k p) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q hq => ?_
            ring
      _ = ∑ p : Fin ρQ, MQbar i (Cq p) * q0 (βQ k p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            congr 1
            rw [hrowx (Cq p)]
            refine Finset.sum_congr rfl fun q hq => ?_
            rfl
  have hcol_rel_mem : ∀ (i : Fin (Fintype.card (YIdx S.D H)))
      (k : Fin (Fintype.card colT - ρ)),
      ΔQ * MQ i k - ∑ p : Fin ρQ, βQ k p * MQ i (Cq p) ∈
        baseCylIdeal S V := by
    intro i k
    apply (hq0ker _).mp
    have hMi : q0 (MQ i k) = MQbar i k := rfl
    have hMsel : ∀ p : Fin ρQ, q0 (MQ i (Cq p)) = MQbar i (Cq p) :=
      fun p => rfl
    rw [map_sub, map_sum]
    simp only [map_mul]
    simp_rw [hMi, hMsel]
    rw [hrelK i k]
    have hcomm : (∑ p : Fin ρQ, q0 (βQ k p) * MQbar i (Cq p)) =
        ∑ p : Fin ρQ, MQbar i (Cq p) * q0 (βQ k p) := by
      refine Finset.sum_congr rfl fun p hp => mul_comm _ _
    rw [hcomm]
    exact sub_self _
  let Psel : Fin ρQ → MvPolynomial (Fin S.NN) 𝔽 := fun j => Pfun (Cq j)
  have hPsel_rel : ∀ j, l5a1_Rel S V F J Bd (Psel j) := by
    intro j
    exact hRel (Cq j)
  have hPsel_indep : l5a1_Indep S V Psel := by
    intro c hcbase hsumvan
    have hchoose : ∀ j, ∃ g, MvPolynomial.rename (embBase S) g = c j :=
      fun j => exists_renameBase_of_isBase S (hcbase j)
    choose c0 hc0 using hchoose
    let Dsum : MvPolynomial (Fin S.NN) 𝔽 := ∑ j : Fin ρQ, c j * Psel j
    have hcoeff_sum : ∀ ν : YIdx S.D H,
        (splitAlg S Dsum).coeff (yIdxFinsupp ν) =
          ∑ j : Fin ρQ, c0 j * vCol (Cq j) (Sum.inl ν) := by
      intro ν
      dsimp [Dsum]
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp [Psel, Pfun]
      rw [← hc0 j]
      exact coeff_splitAlg_renameBase_mkP S H (c0 j)
        (fun α => vCol (Cq j) (Sum.inl α)) ν
    have hqzero : ∀ ν : YIdx S.D H,
        ∑ j : Fin ρQ, q0 (c0 j) * MQbar (eQ ν) (Cq j) = 0 := by
      intro ν
      have hmem := coeff_mem_baseCylIdeal_of_aeval_zero S V Dsum hsumvan
        (yIdxFinsupp ν)
      rw [hcoeff_sum ν] at hmem
      have h0 : q0 (∑ j : Fin ρQ,
          c0 j * vCol (Cq j) (Sum.inl ν)) = 0 := (hq0ker _).mpr hmem
      rw [map_sum] at h0
      simp only [map_mul] at h0
      have hmap : ∀ j : Fin ρQ,
          q0 (vCol (Cq j) (Sum.inl ν)) = MQbar (eQ ν) (Cq j) := by
        intro j
        have hbar : MQbar (eQ ν) (Cq j) =
            q0 (vCol (Cq j) (Sum.inl (eQ.symm (eQ ν)))) := rfl
        rw [hbar]
        congr 1
        rw [eQ.symm_apply_apply]
      simpa only [hmap] using h0
    have hBvec : Bbar.mulVec (fun j : Fin ρQ => q0 (c0 j)) = 0 := by
      funext r
      have h := hqzero (eQ.symm (Rq r))
      simp only [Equiv.apply_symm_apply] at h
      change (∑ j : Fin ρQ, Bbar r j * q0 (c0 j)) = 0
      rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Bbar]
      ring
    have hzero_c : ∀ j : Fin ρQ, q0 (c0 j) = 0 := by
      have hleft : Bbar.adjugate.mulVec (Bbar.mulVec (fun j => q0 (c0 j))) =
          (q0 ΔQ) • (fun j => q0 (c0 j)) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← hqΔ,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      have hvec : (q0 ΔQ) • (fun j : Fin ρQ => q0 (c0 j)) = 0 := by
        rw [← hleft, hBvec]
        simp
      intro j
      have hcoord := congrFun hvec j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left hqΔ_ne
    intro j w hw
    have hmem : c0 j ∈ baseCylIdeal S V := (hq0ker (c0 j)).mp (hzero_c j)
    rw [← hc0 j]
    exact hmem w hw
  have hPsel_coeff_rel : ∀ (k : Fin (Fintype.card colT - ρ))
      (α : YIdx S.D H),
      ΔQ * vCol k (Sum.inl α) -
        ∑ p : Fin ρQ, βQ k p * vCol (Cq p) (Sum.inl α) ∈
          baseCylIdeal S V := by
    intro k α
    have h := hcol_rel_mem (eQ α) k
    simpa [MQ, vCol] using h
  have hPfun_to_sel : ∀ k : Fin (Fintype.card colT - ρ),
      ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
        MvPolynomial.aeval w
          (MvPolynomial.rename (embBase S) ΔQ * Pfun k -
            ∑ p : Fin ρQ,
              MvPolynomial.rename (embBase S) (βQ k p) * Psel p) = 0 := by
    intro k w hw
    let Rpoly : MvPolynomial (Fin S.NN) 𝔽 :=
      MvPolynomial.rename (embBase S) ΔQ * Pfun k -
        ∑ p : Fin ρQ,
          MvPolynomial.rename (embBase S) (βQ k p) * Psel p
    have hcoeff : ∀ α : YIdx S.D H,
        (splitAlg S Rpoly).coeff (yIdxFinsupp α) =
          ΔQ * vCol k (Sum.inl α) -
            ∑ p : Fin ρQ, βQ k p * vCol (Cq p) (Sum.inl α) := by
      intro α
      dsimp [Rpoly, Psel, Pfun]
      rw [map_sub, map_sum, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
      have h1 := coeff_splitAlg_renameBase_mkP S H ΔQ
        (fun α => vCol k (Sum.inl α)) α
      have h2 : (∑ p : Fin ρQ,
          (splitAlg S (MvPolynomial.rename (embBase S) (βQ k p) *
            mkP S H (fun α => vCol (Cq p) (Sum.inl α)))).coeff
              (yIdxFinsupp α)) =
          ∑ p : Fin ρQ, βQ k p * vCol (Cq p) (Sum.inl α) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact coeff_splitAlg_renameBase_mkP S H (βQ k p)
          (fun α => vCol (Cq p) (Sum.inl α)) α
      rw [h1, h2]
    have hRdeg : (splitAlg S Rpoly).totalDegree ≤ H := by
      dsimp [Rpoly]
      rw [map_sub, map_sum]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [map_mul, splitAlg_renameBase]
        refine (totalDegree_C_mul_le S ΔQ (splitAlg S (Pfun k))).trans ?_
        dsimp [Pfun]
        exact splitAlg_mkP_totalDegree_le S H _
      · refine (totalDegree_sum_le_forall_coeff _ _ fun p hp => ?_)
        rw [map_mul, splitAlg_renameBase]
        refine (totalDegree_C_mul_le S (βQ k p)
          (splitAlg S (Psel p))).trans ?_
        dsimp [Psel, Pfun]
        exact splitAlg_mkP_totalDegree_le S H _
    refine eval_coeff_mem_baseCylIdeal S V w hw Rpoly ?_
    intro e he
    have hsum : e.sum (fun _ n => n) ≤ H :=
      (MvPolynomial.le_totalDegree he).trans hRdeg
    let α : YIdx S.D H := toYIdx e hsum
    have hαe : yIdxFinsupp α = e := yIdxFinsupp_toYIdx e hsum
    rw [← hαe, hcoeff α]
    exact hPsel_coeff_rel k α
  have hPsel_span : l5a1_Span S V W J H Psel := by
    intro Q hQz hQvan
    obtain ⟨φS, ck, hφSbase, hckbase, hφSne, hckvanish⟩ :=
      hSpan_full Q hQz hQvan
    obtain ⟨φbS, hφbS⟩ := exists_renameBase_of_isBase S hφSbase
    have hckchoose : ∀ k : Fin (Fintype.card colT - ρ),
        ∃ g, MvPolynomial.rename (embBase S) g = ck k :=
      fun k => exists_renameBase_of_isBase S (hckbase k)
    choose ck0 hck0 using hckchoose
    let φnew : MvPolynomial (Fin S.NN) 𝔽 :=
      MvPolynomial.rename (embBase S) (ΔQ * φbS)
    let cnew : Fin ρQ → MvPolynomial (Fin S.NN) 𝔽 := fun p =>
      MvPolynomial.rename (embBase S)
        (∑ k : Fin (Fintype.card colT - ρ), ck0 k * βQ k p)
    have hφnewbase : S.IsBase φnew := isBase_renameBase S _
    have hcnewbase : ∀ p, S.IsBase (cnew p) := fun p => isBase_renameBase S _
    have hφbS_not : φbS ∉ baseCylIdeal S V := by
      intro hmem
      obtain ⟨wφ, hwφ, hφne⟩ := hφSne
      have hzero : MvPolynomial.aeval wφ
          (MvPolynomial.rename (embBase S) φbS) = 0 := hmem wφ hwφ
      rw [hφbS] at hzero
      exact hφne hzero
    have hprodnot : ΔQ * φbS ∉ baseCylIdeal S V := by
      intro hprod
      rcases hp0.mem_or_mem hprod with h | h
      · exact hΔQ_not h
      · exact hφbS_not h
    have hφnewne : ∃ w : Fin S.NN → M,
        (fun i => w (S.ix i)) ∈ V ∧ MvPolynomial.aeval w φnew ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hmem : ΔQ * φbS ∈ baseCylIdeal S V := by
        intro w hw
        simpa [φnew] using hno w hw
      exact hprodnot hmem
    have hφnew_eq : φnew =
        MvPolynomial.rename (embBase S) ΔQ * φS := by
      dsimp [φnew]
      rw [map_mul, hφbS]
    have hcn_eq : ∀ p : Fin ρQ,
        cnew p = ∑ k : Fin (Fintype.card colT - ρ),
          ck k * MvPolynomial.rename (embBase S) (βQ k p) := by
      intro p
      dsimp [cnew]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_mul, ← hck0 k]
    let Dfull : MvPolynomial (Fin S.NN) 𝔽 :=
      φS * Q - ∑ k : Fin (Fintype.card colT - ρ), ck k * Pfun k
    let Enew : MvPolynomial (Fin S.NN) 𝔽 :=
      φnew * Q - ∑ p : Fin ρQ, cnew p * Psel p
    have hEdecomp : Enew =
        MvPolynomial.rename (embBase S) ΔQ * Dfull +
          ∑ k : Fin (Fintype.card colT - ρ),
            ck k * (MvPolynomial.rename (embBase S) ΔQ * Pfun k -
              ∑ p : Fin ρQ,
                MvPolynomial.rename (embBase S) (βQ k p) * Psel p) := by
      dsimp [Enew, Dfull]
      rw [hφnew_eq]
      simp_rw [hcn_eq]
      have h1 : MvPolynomial.rename (embBase S) ΔQ *
          (φS * Q - ∑ k : Fin (Fintype.card colT - ρ), ck k * Pfun k) =
          MvPolynomial.rename (embBase S) ΔQ * (φS * Q) -
            ∑ k : Fin (Fintype.card colT - ρ),
              MvPolynomial.rename (embBase S) ΔQ * (ck k * Pfun k) := by
        rw [mul_sub, Finset.mul_sum]
      have h2 : (∑ k : Fin (Fintype.card colT - ρ),
          ck k * (MvPolynomial.rename (embBase S) ΔQ * Pfun k -
            ∑ p : Fin ρQ,
              MvPolynomial.rename (embBase S) (βQ k p) * Psel p)) =
          (∑ k : Fin (Fintype.card colT - ρ),
              ck k * (MvPolynomial.rename (embBase S) ΔQ * Pfun k)) -
            ∑ p : Fin ρQ, (∑ k : Fin (Fintype.card colT - ρ),
              ck k * MvPolynomial.rename (embBase S) (βQ k p)) * Psel p := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        ring
      rw [h1, h2]
      have hcancel : (∑ k : Fin (Fintype.card colT - ρ),
          MvPolynomial.rename (embBase S) ΔQ * (ck k * Pfun k)) =
          ∑ k : Fin (Fintype.card colT - ρ),
            ck k * (MvPolynomial.rename (embBase S) ΔQ * Pfun k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        ring
      rw [hcancel]
      ring
    have hEnew_vanish : ∀ w : Fin S.NN → M,
        (fun i => w (S.ix i)) ∈ V → MvPolynomial.aeval w Enew = 0 := by
      intro w hw
      have hD0 : MvPolynomial.aeval w Dfull = 0 := hckvanish w hw
      rw [hEdecomp, map_add, map_mul, hD0, mul_zero, zero_add, map_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [map_mul, hPfun_to_sel k w hw, mul_zero]
    exact ⟨φnew, cnew, hφnewbase, hcnewbase, hφnewne, hEnew_vanish⟩
  have hPsel_zdeg : ∀ j, ∀ μ ∈ (Psel j).support,
      ∑ k : Fin S.D, μ (S.iY k) ≤ H := by
    intro j μ hμ
    dsimp [Psel, Pfun] at hμ
    exact mkP_zdeg_le S H (fun α => vCol (Cq j) (Sum.inl α)) μ hμ
  have hQb2 : 2 ≤ Qb := by dsimp [Qb]; omega
  have hQbpos : 0 < Qb := by omega
  have hHle : H ≤ Qb := by dsimp [Qb]; omega
  have hH1le : H + 1 ≤ Qb := by dsimp [Qb]; omega
  have hKpos : 1 ≤ Kdeg := Nat.one_le_pow K₁ Qb hQbpos
  have hBd1 : Bd + 1 ≤ Qb ^ (K₁ + 1) := by
    have hmul : Kdeg + 1 ≤ Kdeg * Qb := by
      calc Kdeg + 1 ≤ 2 * Kdeg := by omega
        _ ≤ Qb * Kdeg := Nat.mul_le_mul_right Kdeg hQb2
        _ = Kdeg * Qb := Nat.mul_comm _ _
    calc Bd + 1 ≤ Kdeg + 1 := Nat.add_le_add_right hBd 1
      _ ≤ Kdeg * Qb := hmul
      _ = Qb ^ (K₁ + 1) := by
            dsimp [Kdeg]
            rw [pow_succ]
  have hcardH : Fintype.card (YIdx S.D H) ≤ Qb ^ S.D :=
    (card_YIdx_le S.D H).trans (Nat.pow_le_pow_left hH1le S.D)
  have hcardBd : Fintype.card (YIdx S.D Bd) ≤ Qb ^ (S.D * (K₁ + 1)) := by
    refine (card_YIdx_le S.D Bd).trans ?_
    refine (Nat.pow_le_pow_left hBd1 S.D).trans ?_
    rw [← pow_mul]
    rw [show (K₁ + 1) * S.D = S.D * (K₁ + 1) by ring]
  let Ecard := K₁ + S.D * (K₁ + 1)
  have hcardCol : Fintype.card colT ≤ Qb ^ (Ecard + 1) := by
    dsimp [colT]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hHpow : Fintype.card (YIdx S.D H) ≤ Qb ^ Ecard := by
      refine hcardH.trans ?_
      have hDle' : S.D ≤ S.D * (K₁ + 1) := by
        have h := Nat.mul_le_mul_left S.D (show 1 ≤ K₁ + 1 by omega)
        simpa using h
      have hDle : S.D ≤ Ecard := by
        dsimp [Ecard]
        omega
      exact Nat.pow_le_pow_right hQbpos hDle
    have hBdprod : r * Fintype.card (YIdx S.D Bd) ≤ Qb ^ Ecard := by
      have h := Nat.mul_le_mul hr hcardBd
      calc r * Fintype.card (YIdx S.D Bd)
          ≤ Qb ^ K₁ * Qb ^ (S.D * (K₁ + 1)) := h
        _ = Qb ^ Ecard := by
              dsimp [Ecard]
              rw [← pow_add]
    have hsum : Fintype.card (YIdx S.D H) +
        r * Fintype.card (YIdx S.D Bd) ≤ 2 * Qb ^ Ecard := by
      exact (Nat.add_le_add hHpow hBdprod).trans (by omega)
    have hpos : 1 ≤ Qb ^ Ecard := Nat.one_le_pow _ _ hQbpos
    calc Fintype.card (YIdx S.D H) + r * Fintype.card (YIdx S.D Bd)
        ≤ 2 * Qb ^ Ecard := hsum
      _ ≤ Qb * Qb ^ Ecard := Nat.mul_le_mul_right _ hQb2
      _ = Qb ^ (Ecard + 1) := by rw [pow_succ']
  have hρQle_col : ρQ ≤ Fintype.card colT := by
    have hle_m : ρQ ≤ Fintype.card colT - ρ := by
      have h := Fintype.card_le_of_embedding Cq
      simpa using h
    exact hle_m.trans (Nat.sub_le _ _)
  have hρle_col : ρ ≤ Fintype.card colT := by
    dsimp [ρ]
    exact AbarK.rank_le_width
  have hmainExp : Ecard + K₁ + 4 ≤ 4 * (K₁ + 1) * (S.D + 2) + 10 := by
    calc Ecard + K₁ + 4
        = S.D * (K₁ + 1) + (2 * K₁ + 4) := by
            dsimp [Ecard]
            ring
      _ ≤ 4 * (S.D * (K₁ + 1)) + 8 * (K₁ + 1) :=
            Nat.add_le_add (by omega) (by omega)
      _ = 4 * (K₁ + 1) * (S.D + 2) := by ring
      _ ≤ 4 * (K₁ + 1) * (S.D + 2) + 10 := Nat.le_add_right _ _
  have hcount : ρQ ≤ Qb ^ (4 * (K₁ + 1) * (S.D + 2) + 10) := by
    have h1 : ρQ ≤ Qb ^ (Ecard + 1) := hρQle_col.trans hcardCol
    have h2 : Ecard + 1 ≤ 4 * (K₁ + 1) * (S.D + 2) + 10 := by omega
    exact h1.trans (Nat.pow_le_pow_right hQbpos h2)
  have hd0 : Bd + Kdeg ≤ Qb ^ (K₁ + 1) := by
    have hBd' : Bd ≤ Kdeg := hBd
    calc Bd + Kdeg ≤ Kdeg + Kdeg := Nat.add_le_add_right hBd' Kdeg
      _ = 2 * Kdeg := by omega
      _ ≤ Qb * Kdeg := Nat.mul_le_mul_right Kdeg hQb2
      _ = Qb ^ (K₁ + 1) := by conv_rhs => rw [pow_succ']
  have hρp1 : ρ + 1 ≤ Qb ^ (Ecard + 2) := by
    have h1 : ρ + 1 ≤ Qb ^ (Ecard + 1) + 1 :=
      Nat.add_le_add_right (hρle_col.trans hcardCol) 1
    have hpos : 1 ≤ Qb ^ (Ecard + 1) := Nat.one_le_pow _ _ hQbpos
    calc ρ + 1 ≤ Qb ^ (Ecard + 1) + 1 := h1
      _ ≤ 2 * Qb ^ (Ecard + 1) := by omega
      _ ≤ Qb * Qb ^ (Ecard + 1) := Nat.mul_le_mul_right _ hQb2
      _ = Qb ^ (Ecard + 2) := by
            have : Ecard + 2 = (Ecard + 1) + 1 := by omega
            rw [this]
            conv_rhs => rw [pow_succ']
  have hproddeg : (ρ + 1) * (Bd + Kdeg) ≤ Qb ^ (Ecard + K₁ + 3) := by
    calc (ρ + 1) * (Bd + Kdeg)
        ≤ Qb ^ (Ecard + 2) * Qb ^ (K₁ + 1) := Nat.mul_le_mul hρp1 hd0
      _ = Qb ^ ((Ecard + 2) + (K₁ + 1)) := by rw [← pow_add]
      _ = Qb ^ (Ecard + K₁ + 3) := by congr 1; omega
  have hPsel_deg_le : ∀ j, (Psel j).totalDegree ≤
      ((ρ + 1) * (Bd + Kdeg)) + H := by
    intro j
    dsimp [Psel, Pfun]
    refine mkP_totalDegree_le S H ((ρ + 1) * (Bd + Kdeg))
      (fun α => vCol (Cq j) (Sum.inl α)) ?_
    intro α
    simpa [ρ] using hv0_deg (Cq j) (eCol (Sum.inl α))
  have hPdegBound : ∀ j, (Psel j).totalDegree ≤
      Qb ^ (4 * (K₁ + 1) * (S.D + 2) + 10) := by
    intro j
    have hHpow : H ≤ Qb ^ (Ecard + K₁ + 3) := by
      refine hHle.trans ?_
      calc Qb = Qb ^ 1 := (pow_one Qb).symm
        _ ≤ Qb ^ (Ecard + K₁ + 3) :=
              Nat.pow_le_pow_right hQbpos (by omega)
    have hsum : ((ρ + 1) * (Bd + Kdeg)) + H ≤
        2 * Qb ^ (Ecard + K₁ + 3) :=
      (Nat.add_le_add hproddeg hHpow).trans (by omega)
    have hstep : 2 * Qb ^ (Ecard + K₁ + 3) ≤
        Qb ^ (Ecard + K₁ + 3 + 1) := by
      calc 2 * Qb ^ (Ecard + K₁ + 3)
          ≤ Qb * Qb ^ (Ecard + K₁ + 3) :=
            Nat.mul_le_mul_right _ hQb2
        _ = Qb ^ (Ecard + K₁ + 3 + 1) := by
              conv_rhs => rw [pow_succ']
    have hExp : Ecard + K₁ + 3 + 1 ≤ 4 * (K₁ + 1) * (S.D + 2) + 10 := by
      omega
    exact (hPsel_deg_le j).trans (hsum.trans (hstep.trans
      (Nat.pow_le_pow_right hQbpos hExp)))
  refine ⟨ρQ, Psel, hcount, hPdegBound, hPsel_zdeg, hPsel_rel,
    hPsel_indep, hPsel_span⟩

/-- L5-a1c helper C (base products). Products of base polynomials are base. -/
theorem l5a1c_isBase_mul (S : FrobSystem 𝔽) {f g : MvPolynomial (Fin S.NN) 𝔽}
    (hf : S.IsBase f) (hg : S.IsBase g) : S.IsBase (f * g) := by
  classical
  intro μ hμ k
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul f g hμ)
  rw [Finsupp.add_apply, hf a ha k, hg b hb k, add_zero]

/-- L5-a1c helper D (base polynomials are fixed by `powY`). -/
theorem l5a1c_powY_isBase (S : FrobSystem 𝔽) (J : ℕ) {f : MvPolynomial (Fin S.NN) 𝔽}
    (hf : S.IsBase f) : S.powY J f = f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum (S.powY J)]
  apply Finset.sum_congr rfl
  intro μ hμ
  have hfac : ∀ i : Fin S.NN,
      (if (i : ℕ) < S.m + (S.h + 1) then (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽)
        else (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) ^ J) ^ μ i
        = (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) ^ μ i := by
    intro i
    by_cases hi : (i : ℕ) < S.m + (S.h + 1)
    · simp [hi]
    · have hi2 : (i : ℕ) < S.m + (S.h + 1) + S.D := i.2
      have hk : i = S.iY ⟨(i : ℕ) - (S.m + (S.h + 1)), by omega⟩ := by
        apply Fin.ext
        simp only [FrobSystem.iY, Fin.val_natAdd, Fin.val_mk]
        omega
      have h0 : μ i = 0 := by
        rw [hk]
        exact hf μ hμ _
      simp [h0]
  unfold FrobSystem.powY
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  simp only [Finsupp.prod]
  exact Finset.prod_congr rfl fun i _ => hfac i

private lemma l5a1c_aeval_aut_fixed {n : ℕ} (τ : M ≃ₐ[𝔽] M) (x : Fin n → M)
    (P : MvPolynomial (Fin n) 𝔽) :
    MvPolynomial.aeval (fun i => τ (x i)) P = τ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

lemma l5a1c_isClosedOver_baseChange {k : ℕ} {Z : Set (Fin k → M)}
    (hZ : Var.IsClosedOver 𝔽 M Z) : Var.IsClosedOver M M Z := by
  obtain ⟨I, hZeq⟩ := hZ
  refine ⟨Ideal.span (MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin k) 𝔽))), ?_⟩
  rw [hZeq]
  ext x
  have hmap_eval : ∀ f : MvPolynomial (Fin k) 𝔽,
      MvPolynomial.aeval (R := M) x (MvPolynomial.map (algebraMap 𝔽 M) f) =
        MvPolynomial.aeval (R := 𝔽) x f := by
    intro f
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.zeroLocus_span]
  change (∀ p ∈ I, MvPolynomial.aeval x p = 0) ↔
    ∀ g ∈ MvPolynomial.map (algebraMap 𝔽 M) '' (I : Set (MvPolynomial (Fin k) 𝔽)),
      MvPolynomial.aeval (R := M) x g = 0
  constructor
  · intro hx g hg
    obtain ⟨f, hf, rfl⟩ := hg
    rw [hmap_eval]
    exact hx f hf
  · intro hx f hf
    have h := hx (MvPolynomial.map (algebraMap 𝔽 M) f) ⟨f, hf, rfl⟩
    rwa [hmap_eval] at h

private noncomputable def l5a1cProjBase (S : FrobSystem 𝔽) :
    (Fin S.NN → M) →ᵃ[M] (Fin (S.m + (S.h + 1)) → M) :=
  (LinearMap.pi fun i => LinearMap.proj (Fin.castAdd S.D i)).toAffineMap

@[simp] private lemma l5a1cProjBase_apply (S : FrobSystem 𝔽) (w : Fin S.NN → M)
    (i : Fin (S.m + (S.h + 1))) :
    (l5a1cProjBase S).toFun w i = w (Fin.castAdd S.D i) := rfl

private lemma l5a1c_proj_closure_isClosedOver [PerfectField 𝔽]
    (S : FrobSystem 𝔽) {Z : Set (Fin S.NN → M)} (hZ : Var.IsClosedOver 𝔽 M Z) :
    Var.IsClosedOver 𝔽 M
      (MvPolynomial.zeroLocus M (MvPolynomial.vanishingIdeal M ((l5a1cProjBase S).toFun '' Z))) := by
  apply Var.isClosedOver_closure_of_aut_stable
  intro τ y hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨I, hI⟩ := hZ
  have hwτ : (fun i => τ (w i)) ∈ Z := by
    rw [hI] at hw ⊢
    rw [MvPolynomial.mem_zeroLocus_iff] at hw ⊢
    intro P hP
    rw [l5a1c_aeval_aut_fixed τ w P]
    rw [hw P hP, map_zero]
  refine ⟨fun i => τ (w i), hwτ, ?_⟩
  change (l5a1cProjBase S).toFun (fun i => τ (w i)) =
    (fun i : Fin (S.m + (S.h + 1)) => τ ((l5a1cProjBase S).toFun w i))
  funext i
  simp [l5a1cProjBase_apply]

private lemma l5a1c_cylinder_isClosedOver (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsClosedOver M M V) :
    Var.IsClosedOver M M
      {z : Fin (S.m + (S.h + 1)) → M |
        (fun i : Fin S.m => z (Fin.castAdd (S.h + 1) i)) ∈ V} := by
  classical
  obtain ⟨I, hVeq⟩ := hV
  refine ⟨Ideal.span (MvPolynomial.rename (Fin.castAdd (S.h + 1)) '' (I : Set _)), ?_⟩
  rw [hVeq]
  ext z
  constructor
  · intro hz f hf
    refine Submodule.span_induction (p := fun f _ => MvPolynomial.aeval z f = 0) ?_ ?_ ?_ ?_ hf
    · rintro g ⟨p, hp, rfl⟩
      rw [MvPolynomial.aeval_rename]
      exact hz p hp
    · simp
    · intro a b ha hb hpa hpb
      rw [map_add, hpa, hpb, add_zero]
    · intro a b hb hpb
      change MvPolynomial.aeval z (a * b) = 0
      rw [map_mul, hpb, mul_zero]
  · intro hz p hp
    have hmem : MvPolynomial.rename (Fin.castAdd (S.h + 1)) p ∈
        Ideal.span (MvPolynomial.rename (Fin.castAdd (S.h + 1)) '' (I : Set _)) :=
      Ideal.subset_span ⟨p, hp, rfl⟩
    have h := hz _ hmem
    rwa [MvPolynomial.aeval_rename] at h

lemma l5a1c_isBase_exists_rename (S : FrobSystem 𝔽)
    {g : MvPolynomial (Fin S.NN) 𝔽} (hg : S.IsBase g) :
    ∃ f : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      MvPolynomial.rename (Fin.castAdd S.D) f = g := by
  classical
  have hvars : (g.vars : Set (Fin S.NN)) ⊆ Set.range (Fin.castAdd S.D) := by
    intro i hi
    by_cases hlt : (i : ℕ) < S.m + (S.h + 1)
    · refine ⟨⟨i.1, hlt⟩, ?_⟩
      ext
      simp [Fin.castAdd]
    · have hi2 : (i : ℕ) < S.m + (S.h + 1) + S.D := i.2
      have hiY : i = S.iY ⟨(i : ℕ) - (S.m + (S.h + 1)), by omega⟩ := by
        apply Fin.ext
        simp [FrobSystem.iY]
        omega
      change i ∈ g.vars at hi
      rw [MvPolynomial.mem_vars_iff_mem_support] at hi
      obtain ⟨μ, hμ, hμi⟩ := hi
      rw [hiY] at hμi
      have h0 : μ (S.iY ⟨(i : ℕ) - (S.m + (S.h + 1)), by omega⟩) = 0 := hg μ hμ _
      exact absurd h0 (Finsupp.mem_support_iff.mp hμi)
  exact MvPolynomial.exists_rename_eq_of_vars_subset_range g (Fin.castAdd S.D)
    (Fin.castAdd_injective (S.m + (S.h + 1)) S.D) (by simpa using hvars)

/-- L5-a1c helper A (paper `lem:vertical`, paragraph 3, dichotomy for the generic fibre). Either
some base polynomial `ψ` of degree `≤ H + 1` vanishes on `W` but not on `V × 𝔸^{h+1}`
(non-dominant case), or every base polynomial vanishing on `W` vanishes on the whole cylinder over
`V` (dominant case). Route: `closure(π W)` is defined over `𝔽`, has degree `≤ deg W ≤ H`
(`Var.deg_closure_image_le`, descent), and is cut out by its `𝔽`-equations of degree `≤ deg`
(`Var.eq_zeroLocus_deg_le_over`); if they all vanish on the cylinder then the closure contains it.
SORRIED (statement only). -/
theorem l5a1c_dichotomy (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (W : Set (Fin S.NN → M))
    (H : ℕ) (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) (hH : Var.deg W ≤ (H : ℕ∞)) :
    (∃ ψ : MvPolynomial (Fin S.NN) 𝔽, S.IsBase ψ ∧ ψ.totalDegree ≤ H + 1 ∧
        (∀ w ∈ W, aeval w ψ = 0) ∧
        ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w ψ ≠ 0) ∨
    (∀ g : MvPolynomial (Fin S.NN) 𝔽, S.IsBase g → (∀ w ∈ W, aeval w g = 0) →
        ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w g = 0) := by
  classical
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  let proj : (Fin S.NN → M) → (Fin (S.m + (S.h + 1)) → M) :=
    (l5a1cProjBase (M := M) S).toFun
  let Y : Set (Fin (S.m + (S.h + 1)) → M) :=
    MvPolynomial.zeroLocus M (MvPolynomial.vanishingIdeal M (proj '' W))
  let Cyl : Set (Fin (S.m + (S.h + 1)) → M) :=
    {z | (fun i : Fin S.m => z (Fin.castAdd (S.h + 1) i)) ∈ V}
  have hYF : Var.IsClosedOver 𝔽 M Y :=
    l5a1c_proj_closure_isClosedOver S hW.1
  have hWM : Var.IsClosedOver M M W := l5a1c_isClosedOver_baseChange hW.1
  have hYdeg : Var.deg Y ≤ (H : ℕ∞) :=
    (Var.deg_closure_image_le hWM (l5a1cProjBase S)).trans hH
  have hYfin : Var.deg Y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top H) hYdeg
  have hCylM : Var.IsClosedOver M M Cyl :=
    l5a1c_cylinder_isClosedOver S (l5a1c_isClosedOver_baseChange hV.1)
  have hYsub : Y ⊆ Cyl := by
    obtain ⟨J, hJCyl⟩ := hCylM
    have hJle : J ≤ MvPolynomial.vanishingIdeal M (proj '' W) := by
      intro p hp
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨w, hw, rfl⟩
      have hzCyl : proj w ∈ Cyl := by
        change (fun i : Fin S.m => w (Fin.castAdd S.D (Fin.castAdd (S.h + 1) i))) ∈ V
        exact hsub w hw
      have hzloc : proj w ∈ MvPolynomial.zeroLocus M J := by
        rw [← hJCyl]
        exact hzCyl
      exact (MvPolynomial.mem_zeroLocus_iff.mp hzloc) p hp
    intro y hy
    rw [hJCyl]
    exact MvPolynomial.zeroLocus_anti_mono hJle hy
  by_cases hYC : Y = Cyl
  · -- dominant case
    right
    intro g hg hgW w hwV
    obtain ⟨f, hfg⟩ := l5a1c_isBase_exists_rename S hg
    have hmap_eval : ∀ (z : Fin (S.m + (S.h + 1)) → M)
        (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽),
        MvPolynomial.aeval (R := M) z (MvPolynomial.map (algebraMap 𝔽 M) p) =
          MvPolynomial.aeval (R := 𝔽) z p := by
      intro z p
      simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have heval_g : ∀ w : Fin S.NN → M,
        MvPolynomial.aeval (R := 𝔽) w g =
          MvPolynomial.aeval (R := 𝔽) (proj w) f := by
      intro w
      rw [← hfg]
      rw [MvPolynomial.aeval_rename]
      congr 1
    have hmap_mem : MvPolynomial.map (algebraMap 𝔽 M) f ∈
        MvPolynomial.vanishingIdeal M (proj '' W) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨w, hw, rfl⟩
      rw [hmap_eval]
      have h0 := hgW w hw
      rw [heval_g w] at h0
      exact h0
    have hfY : ∀ y ∈ Y, MvPolynomial.aeval (R := 𝔽) y f = 0 := by
      intro y hy
      have hy0 := (MvPolynomial.mem_zeroLocus_iff.mp hy)
        (MvPolynomial.map (algebraMap 𝔽 M) f) hmap_mem
      rwa [hmap_eval] at hy0
    have hwCyl : proj w ∈ Cyl := by
      change (fun i : Fin S.m => w (Fin.castAdd S.D (Fin.castAdd (S.h + 1) i))) ∈ V
      exact hwV
    have hwY : proj w ∈ Y := by
      rw [hYC]
      exact hwCyl
    have h0 := hfY (proj w) hwY
    rw [heval_g w]
    exact h0
  · -- non-dominant case
    left
    have hex : ∃ z0, z0 ∈ Cyl ∧ z0 ∉ Y := by
      by_contra hcon
      have hsub' : Cyl ⊆ Y := by
        intro z hz
        by_contra hzY
        exact hcon ⟨z, hz, hzY⟩
      exact hYC (Set.Subset.antisymm hYsub hsub')
    obtain ⟨z0, hz0Cyl, hz0notY⟩ := hex
    have hcut := Var.eq_zeroLocus_deg_le_over hYF hYfin
    rw [hcut] at hz0notY
    have hz0notY' : ¬ (∀ f ∈ {f ∈ MvPolynomial.vanishingIdeal 𝔽 Y |
        (f.totalDegree : ℕ∞) ≤ Var.deg Y},
        MvPolynomial.aeval (R := 𝔽) z0 f = 0) := by
      simpa [MvPolynomial.zeroLocus_span] using hz0notY
    have hexf : ∃ f : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        f ∈ MvPolynomial.vanishingIdeal 𝔽 Y ∧ (f.totalDegree : ℕ∞) ≤ Var.deg Y ∧
          MvPolynomial.aeval (R := 𝔽) z0 f ≠ 0 := by
      by_contra hno
      apply hz0notY'
      intro f hf
      by_contra hne
      exact hno ⟨f, hf.1, hf.2, hne⟩
    obtain ⟨f, hfYmem, hfdeg, hfz⟩ := hexf
    have hfH : f.totalDegree ≤ H := by
      have h1 : (f.totalDegree : ℕ∞) ≤ (H : ℕ∞) := hfdeg.trans hYdeg
      exact_mod_cast h1
    let ψ : MvPolynomial (Fin S.NN) 𝔽 := MvPolynomial.rename (Fin.castAdd S.D) f
    have hψB : S.IsBase ψ := by
      intro μ hμ k
      have hinj : Function.Injective (Fin.castAdd S.D) :=
        Fin.castAdd_injective (S.m + (S.h + 1)) S.D
      change μ ∈ (MvPolynomial.rename (Fin.castAdd S.D) f).support at hμ
      rw [MvPolynomial.support_rename_of_injective (p := f) hinj] at hμ
      obtain ⟨μ0, hμ0, rfl⟩ := Finset.mem_image.mp hμ
      have hnotrange : S.iY k ∉ Set.range (Fin.castAdd S.D) := by
        rintro ⟨j, hj⟩
        have hval : (S.iY k : ℕ) = (j : ℕ) := by
          rw [← hj]
          simp [Fin.castAdd]
        have h1 : (S.iY k : ℕ) = S.m + (S.h + 1) + (k : ℕ) := by
          simp [FrobSystem.iY]
        have h2 : (j : ℕ) < S.m + (S.h + 1) := j.isLt
        omega
      exact Finsupp.mapDomain_of_notMem_range μ0 (S.iY k) hnotrange
    have hψdeg : ψ.totalDegree ≤ H + 1 := by
      have hle := MvPolynomial.totalDegree_rename_le (Fin.castAdd S.D) f
      exact hle.trans (hfH.trans (Nat.le_succ H))
    have hψW : ∀ w ∈ W, aeval w ψ = 0 := by
      intro w hw
      have hzw : proj w ∈ proj '' W := ⟨w, hw, rfl⟩
      have hzwY : proj w ∈ Y := by
        change proj w ∈ MvPolynomial.zeroLocus M (MvPolynomial.vanishingIdeal M (proj '' W))
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro p hp
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hp) (proj w) hzw
      have hfz := (MvPolynomial.mem_vanishingIdeal_iff.mp hfYmem) (proj w) hzwY
      dsimp [ψ]
      rw [MvPolynomial.aeval_rename]
      have hfun : (w ∘ Fin.castAdd S.D) = proj w := by
        funext i
        rfl
      rw [hfun]
      exact hfz
    refine ⟨ψ, hψB, hψdeg, hψW, ?_⟩
    let w0 : Fin S.NN → M := fun i =>
      if h : (i : ℕ) < S.m + (S.h + 1) then z0 ⟨i, h⟩ else 0
    have hxw0 : (fun i : Fin S.m => w0 (S.ix i)) ∈ V := by
      have hfun : (fun i : Fin S.m => w0 (S.ix i)) =
          (fun i : Fin S.m => z0 (Fin.castAdd (S.h + 1) i)) := by
        funext i
        have hix : (S.ix i : ℕ) < S.m + (S.h + 1) := by
          have hi := i.isLt
          simp [FrobSystem.ix]
          omega
        change (if h : (S.ix i : ℕ) < S.m + (S.h + 1) then
            z0 ⟨(S.ix i : ℕ), h⟩ else 0) = z0 (Fin.castAdd (S.h + 1) i)
        rw [dif_pos hix]
        congr 1
      rw [hfun]
      exact hz0Cyl
    have hw0proj : proj w0 = z0 := by
      funext j
      have hcast : (Fin.castAdd S.D j : Fin S.NN).1 < S.m + (S.h + 1) := j.isLt
      change (if h : (Fin.castAdd S.D j : ℕ) < S.m + (S.h + 1) then
          z0 ⟨(Fin.castAdd S.D j : ℕ), h⟩ else 0) = z0 j
      rw [dif_pos hcast]
      congr 1
    have hw0val : MvPolynomial.aeval (R := 𝔽) w0 ψ = MvPolynomial.aeval (R := 𝔽) z0 f := by
      dsimp [ψ]
      rw [MvPolynomial.aeval_rename]
      have hcomp : (w0 ∘ Fin.castAdd S.D) = proj w0 := by
        funext j
        rfl
      rw [hcomp, hw0proj]
    exact ⟨w0, hxw0, by rw [hw0val]; exact hfz⟩

/-- L5-a1 helper 3 (paper `lem:vertical`, paragraph 3, the generic fibre). Elements satisfying
`Rel` vanish on `W`: if `W` dominates `V × 𝔸^{h+1}` use irreducibility of `W` (a base `φ` not
vanishing on `V` is nonzero on a dense open of `W`); otherwise multiply by a base `ψ` vanishing
on the image of `W` but not on `V`, which keeps `indep` (domain) and `span` (replace `φ` by `ψφ`).
Degrees stay polynomially bounded. SORRIED. -/
theorem l5a1_vanish (S : FrobSystem 𝔽) : ∀ K₂ : ℕ, ∃ K₃ : ℕ, ∀ (V : Set (Fin S.m → M))
    (W : Set (Fin S.NN → M)) (dV H J Bd r n : ℕ) (F : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽),
    Var.IsIrredOver 𝔽 M V → Var.IsIrredOver 𝔽 M W →
    (∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) → Var.deg V ≤ (dV : ℕ∞) → Var.deg W ≤ (H : ℕ∞) →
    (∀ i, ∀ w ∈ W, aeval w (F i) = 0) →
    (∀ j, (P j).totalDegree ≤ (dV + H + 2) ^ K₂) →
    (∀ j, ∀ μ ∈ (P j).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) →
    (∀ j, l5a1_Rel S V F J Bd (P j)) → l5a1_Indep S V P → l5a1_Span S V W J H P →
    ∃ P' : Fin n → MvPolynomial (Fin S.NN) 𝔽, (∀ j, (P' j).totalDegree ≤ (dV + H + 2) ^ K₃) ∧
      (∀ j, ∀ μ ∈ (P' j).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) ∧
      (∀ j, S.powY J (P' j) ∈ vanishingIdeal 𝔽 W) ∧ l5a1_Indep S V P' ∧ l5a1_Span S V W J H P' := by
  intro K₂
  refine ⟨K₂ + 2, ?_⟩
  intro V W dV H J Bd r n F P hV hW hsub hdV hH hF hPd hPz hPrel hPi hPs
  have hN : ∀ a : ℕ, (dV + H + 2) ^ a + (dV + H + 2) ≤ (dV + H + 2) ^ (a + 2) := by
    intro a
    have h1 : 1 ≤ (dV + H + 2) ^ a := Nat.one_le_pow _ _ (by omega)
    have h2 : (dV + H + 2) ^ (a + 2) = (dV + H + 2) ^ a * ((dV + H + 2) * (dV + H + 2)) := by
      ring
    rw [h2]
    have hN2 : 2 ≤ dV + H + 2 := by omega
    have a1 : (dV + H + 2) ^ a ≤ (dV + H + 2) ^ a * (dV + H + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have a2 : dV + H + 2 ≤ (dV + H + 2) ^ a * (dV + H + 2) :=
      Nat.le_mul_of_pos_left _ h1
    have a3 := Nat.mul_le_mul_left ((dV + H + 2) ^ a * (dV + H + 2)) hN2
    nlinarith
  have hpow : ∀ a b : ℕ, a ≤ b → (dV + H + 2) ^ a ≤ (dV + H + 2) ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by omega) hab
  rcases l5a1c_dichotomy S V W H hV hW hsub hH with
    ⟨ψ, hψB, hψdeg, hψW, w₀, hw₀V, hψw₀⟩ | hdom
  · -- non-dominant case: multiply the vertical data by the base `ψ`
    refine ⟨fun j => ψ * P j, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have h1 : (ψ * P j).totalDegree ≤ ψ.totalDegree + (P j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      have h2 : ψ.totalDegree + (P j).totalDegree ≤ (dV + H + 2) ^ K₂ + (dV + H + 2) := by
        linarith [Nat.add_le_add (le_trans hψdeg (show H + 1 ≤ dV + H + 2 by omega)) (hPd j)]
      exact le_trans h1 (le_trans h2 (hN K₂))
    · intro j μ hμ
      have hμ' : μ ∈ (ψ * P j).support := hμ
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul ψ (P j) hμ')
      simp only [Finsupp.add_apply, hψB a ha, zero_add]
      exact hPz j b hb
    · intro j
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      show aeval w (S.powY J (ψ * P j)) = 0
      simp only [map_mul, l5a1c_powY_isBase S J hψB, hψW w hw, zero_mul]
    · intro c hc hsum
      have hc' : ∀ j, S.IsBase (c j * ψ) := fun j => l5a1c_isBase_mul S (hc j) hψB
      have hsum' : ∀ w' : Fin S.NN → M, (fun i => w' (S.ix i)) ∈ V →
          aeval w' (∑ j, (c j * ψ) * P j) = 0 := by
        intro w' hw'
        calc aeval w' (∑ j, (c j * ψ) * P j) = aeval w' (∑ j, c j * (ψ * P j)) :=
              congrArg (aeval w') (Finset.sum_congr rfl fun j _ => by ring)
          _ = 0 := hsum w' hw'
      have hall := hPi (fun j => c j * ψ) hc' hsum'
      intro j w hw
      rcases l5a1c_cyl_prime S V hV (c j) ψ (fun w' hw' => hall j w' hw') with h | h
      · exact h w hw
      · exact absurd (h w₀ hw₀V) hψw₀
    · intro Q hQ hQI
      obtain ⟨φ, c, hφB, hcB, hφw, hφeq⟩ := hPs Q hQ hQI
      have hnz : ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧ aeval w (ψ * φ) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rcases l5a1c_cyl_prime S V hV ψ φ hcon with h | h
        · exact hψw₀ (h w₀ hw₀V)
        · obtain ⟨w, hw, hne⟩ := hφw
          exact hne (h w hw)
      refine ⟨ψ * φ, c, l5a1c_isBase_mul S hψB hφB, hcB, hnz, ?_⟩
      intro w hw
      have e : ψ * φ * Q - ∑ j, c j * (ψ * P j) = ψ * (φ * Q - ∑ j, c j * P j) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      show aeval w (ψ * φ * Q - ∑ j, c j * (ψ * P j)) = 0
      rw [e, map_mul, hφeq w hw, mul_zero]
  · -- dominant case: `P` itself vanishes on `W`
    refine ⟨P, fun j => le_trans (hPd j) (hpow _ _ (by omega)), hPz, ?_, hPi, hPs⟩
    intro j
    obtain ⟨φ, hφB, hφw, g, _, hg⟩ := hPrel j
    have hprod : φ * S.powY J (P j) ∈ vanishingIdeal 𝔽 W := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      rw [hg w (hsub w hw)]
      exact Finset.sum_eq_zero fun i _ => by rw [hF i w hw, mul_zero]
    rcases hW.2.2.mem_or_mem hprod with hmem | hmem
    · obtain ⟨w, hw, hne⟩ := hφw
      exact absurd (hdom φ hφB (fun w' hw' => MvPolynomial.mem_vanishingIdeal_iff.1 hmem w' hw') w hw)
        hne
    · exact hmem

/-- L5-a core (paper `lem:vertical`, paragraphs 3-4). Pure algebra, uniform in the level: for
irreducible `V ⊆ M^m` and `W ⊆ M^NN` with `π(W) ⊆ V` (`π = S.ix`), `deg V ≤ dV`, `deg W ≤ H`,
there are `J`, `n`, `P` with all sizes bounded by `(dV + H + 2)^K` (`K` depends only on `S`) and
`IsVerticalCore S V W J H n P`. Proved from the helpers `l5a1_EN_relation`, `l5a1_kernel_basis`
and `l5a1_vanish` (exponents `K₁`, `K₂`, `K₃`, `K = K₁ + K₂ + K₃`). -/
theorem l5a_core (S : FrobSystem 𝔽) : ∃ K : ℕ, ∀ (V : Set (Fin S.m → M))
    (W : Set (Fin S.NN → M)) (dV H : ℕ),
    Var.IsIrredOver 𝔽 M V → Var.IsIrredOver 𝔽 M W →
    (∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) →
    Var.deg V ≤ (dV : ℕ∞) → Var.deg W ≤ (H : ℕ∞) →
    ∃ (J n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽),
      J ≤ (dV + H + 2) ^ K ∧ H ≤ J ∧ n ≤ (dV + H + 2) ^ K ∧
      (∀ j, (P j).totalDegree ≤ (dV + H + 2) ^ K) ∧
      IsVerticalCore S V W J H n P := by
  obtain ⟨K₁, h1⟩ := l5a1_EN_relation (M := M) S
  obtain ⟨K₂, h2⟩ := l5a1_kernel_basis (M := M) S K₁
  obtain ⟨K₃, h3⟩ := l5a1_vanish (M := M) S K₂
  refine ⟨K₁ + K₂ + K₃, ?_⟩
  intro V W dV H hV hW hsub hdV hH
  obtain ⟨J, r, Bd, F, hpow, hJH, hJ, hr, hBd, hFd, hFv, hrel⟩ :=
    h1 V W dV H H hV hW hsub hdV hH (by omega)
  have mono : ∀ a b : ℕ, a ≤ b → (dV + H + 2) ^ a ≤ (dV + H + 2) ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by omega) hab
  obtain ⟨n, P, hn, hPd, hPz, hPrel, hPi, hPs⟩ :=
    h2 V W dV H J Bd r F hV hW hsub hdV hH hr hBd hFd hFv hrel
  obtain ⟨P', hP'd, hP'z, hP'v, hP'i, hP's⟩ :=
    h3 V W dV H J Bd r n F P hV hW hsub hdV hH hFv hPd hPz hPrel hPi hPs
  refine ⟨J, n, P', le_trans hJ (mono _ _ (by omega)), hJH,
    le_trans hn (mono _ _ (by omega)),
    fun j => le_trans (hP'd j) (mono _ _ (by omega)), ?_⟩
  exact ⟨hpow, hP'v, hP'z, hP'i, hP's⟩

/-- L5-a (`lem:vertical`, first part of the proof). Core vertical data exist with `J`, `H`, `n`
and all degrees polynomially bounded, and with `H ≥ deg W ℓ`. Route (paper, paragraphs 3-4 of the
proof): `H := ` a polynomial bound for `deg W ℓ`; by (EN) (V6-4 `effective_nullstellensatz`) choose
`J` a power of `p` above the Nullstellensatz exponent, so that the defining property of
`𝒥_{J,H}` becomes the solvability of a homogeneous linear system over `𝔽(V)(t,z)` with
polynomially bounded size; Cramer's rule on a nonzero maximal minor (V6-3b-2 style) gives a basis
with polynomial entries; `indep`/`span` are the basis property over the function field, stated
with `IsBase` multipliers. -/
theorem exists_verticalCore (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {v w : ℕ}
    (hvw : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (V ℓ) = v ∧ Var.dim (W ℓ) = w) :
    ∃ (J Hd n : ℕ → ℕ) (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽),
      PolyBounded 𝒰 J ∧ PolyBounded 𝒰 Hd ∧ PolyBounded 𝒰 n ∧
      PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ), Hd ℓ ≤ J ℓ) ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.deg (W ℓ) ≤ Hd ℓ ∧
        IsVerticalCore S (V ℓ) (W ℓ) (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) := by
  obtain ⟨K, hK⟩ := l5a_core (M := M) S
  obtain ⟨Cv, hCv⟩ := H'.V_loci.deg
  obtain ⟨Cw, hCw⟩ := H'.W_loci.deg
  have hall : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.IsIrredOver 𝔽 M (W ℓ) ∧
        (∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ) ∧
        Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) ∧ Var.deg (W ℓ) ≤ ((ℓ ^ Cw : ℕ) : ℕ∞) := by
    filter_upwards [H'.V_loci.irred, H'.W_loci.irred, dimension_a_sub H', hCv, hCw]
      with ℓ h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have key : ∀ ℓ : ℕ, ∃ (J n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽),
      (Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.IsIrredOver 𝔽 M (W ℓ) ∧
        (∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ) ∧
        Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) ∧ Var.deg (W ℓ) ≤ ((ℓ ^ Cw : ℕ) : ℕ∞)) →
      (J ≤ (ℓ ^ Cv + ℓ ^ Cw + 2) ^ K ∧ (ℓ ^ Cw ≤ J) ∧
        n ≤ (ℓ ^ Cv + ℓ ^ Cw + 2) ^ K ∧
        (∀ j, (P j).totalDegree ≤ (ℓ ^ Cv + ℓ ^ Cw + 2) ^ K) ∧
        IsVerticalCore S (V ℓ) (W ℓ) J (ℓ ^ Cw) n P) := by
    intro ℓ
    by_cases hℓ : Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.IsIrredOver 𝔽 M (W ℓ) ∧
        (∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ) ∧
        Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) ∧ Var.deg (W ℓ) ≤ ((ℓ ^ Cw : ℕ) : ℕ∞)
    · obtain ⟨J, n, P, h⟩ := hK (V ℓ) (W ℓ) (ℓ ^ Cv) (ℓ ^ Cw) hℓ.1 hℓ.2.1 hℓ.2.2.1
        hℓ.2.2.2.1 hℓ.2.2.2.2
      exact ⟨J, n, P, fun _ => h⟩
    · exact ⟨0, 0, fun j => j.elim0, fun h => absurd h hℓ⟩
  choose J n P hkey using key
  have hJ : PolyBounded 𝒰 J := l5a_polyBounded_of_le 𝒰 H'.free J Cv Cw K
    (by filter_upwards [hall] with ℓ hℓ; exact (hkey ℓ hℓ).1)
  have hn : PolyBounded 𝒰 n := l5a_polyBounded_of_le 𝒰 H'.free n Cv Cw K
    (by filter_upwards [hall] with ℓ hℓ; exact (hkey ℓ hℓ).2.2.1)
  have hP : PolyBounded 𝒰 (fun ℓ => Finset.univ.sup fun j => (P ℓ j).totalDegree) :=
    l5a_polyBounded_of_le 𝒰 H'.free _ Cv Cw K
      (by
        filter_upwards [hall] with ℓ hℓ
        exact Finset.sup_le fun j _ => (hkey ℓ hℓ).2.2.2.1 j)
  have hHdJ : ∀ᶠ ℓ in (𝒰 : Filter ℕ), (fun ℓ => ℓ ^ Cw) ℓ ≤ J ℓ := by
    filter_upwards [hall] with ℓ hℓ
    exact (hkey ℓ hℓ).2.1
  refine ⟨J, fun ℓ => ℓ ^ Cw, n, P, hJ, ⟨Cw, Filter.Eventually.of_forall fun ℓ => le_rfl⟩,
    hn, hP, hHdJ, ?_⟩
  filter_upwards [hall] with ℓ hℓ
  exact ⟨hℓ.2.2.2.2, (hkey ℓ hℓ).2.2.2.2⟩

/-! ### L5-b helper interface (draft statements for owner review).

The geometric generic fibre of `W` over `F = 𝔽(V)(t,z)` is viewed over the algebraic closure
`l5bOmega = AlgebraicClosure l5bField`. The helper statements below split the proof of
`verticalCore_minor` as in the paper: generic-fibre geometry (`l5b_generic_fibre`), separating
linear forms and image hypersurfaces (`l5b_generic_forms`), p-power root descent to
`Q_j ∈ F[Z]` with full Jacobian rank (`l5b_equations`), spanning by the `P_j`
(`l5b_span_mem`), and the minor extraction from the Jacobian rank (`l5b_minor_nonzero`). -/

/-- Coordinate ring of `V × 𝔸^{h+1}` modulo the equations of `V`, over `𝔽`. -/
noncomputable abbrev l5bBaseCoord (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Type _ :=
  MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽 ⧸ vanishingIdeal 𝔽 V)

/-- The function field `F = 𝔽(V)(t,z)`. -/
noncomputable abbrev l5bField (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] : Type _ :=
  FractionRing (l5bBaseCoord S V)

/-- An algebraic closure of `F`. -/
noncomputable abbrev l5bOmega (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] : Type _ :=
  AlgebraicClosure (l5bField S V)

/-- Map a polynomial over `(x,t,z,Y)` to `F[Y]`. -/
noncomputable def l5bToK (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.D) (l5bField S V) :=
  l5a1e_toK S V

/-- Extend scalars from `F` to its algebraic closure. -/
noncomputable def l5bToOmega (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)]
    (p : MvPolynomial (Fin S.D) (l5bField S V)) :
    MvPolynomial (Fin S.D) (l5bOmega S V) :=
  MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V)) p

/-- Equations of the geometric generic fibre, extended to `Ω = AlgebraicClosure F`. -/
noncomputable def l5bGenEq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) :
    Fin r → MvPolynomial (Fin S.D) (l5bOmega S V) :=
  fun i => l5bToOmega S V (l5bToK S V (E i))

/-- The geometric generic fibre `R ⊆ 𝔸^D(Ω)`. -/
noncomputable def l5bGen (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) : Set (Fin S.D → l5bOmega S V) :=
  MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range (l5bGenEq S V E)))

/-- The image in `Ω = AlgebraicClosure F` of the generic point of `V × 𝔸^{h+1}`. -/
noncomputable def l5bGenericPt (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] : Fin (S.m + (S.h + 1)) → l5bOmega S V :=
  fun b => algebraMap (l5bBaseCoord S V) (l5bOmega S V)
    (l5a1e_baseMap S V (MvPolynomial.X b))

/-- Evaluating `l5bToOmega (l5bToK P)` at `x ∈ Ω^D` is the same as evaluating `P` at the
generic point of `V × 𝔸^{h+1}` together with `x`. -/
private lemma l5b_eval_toK (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (P : MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.D → l5bOmega S V) :
    MvPolynomial.eval x (l5bToOmega S V (l5bToK S V P)) =
      MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x) P := by
  classical
  have hX : ∀ k : Fin S.NN,
      MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (MvPolynomial.X k))) =
        MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x)
          (MvPolynomial.X k) := by
    intro k
    refine Fin.addCases (fun b => ?_) (fun c => ?_) k
    · simp only [l5bToOmega, l5bToK, l5a1e_toK_X_base, MvPolynomial.map_C,
        MvPolynomial.eval_C, MvPolynomial.aeval_X, Fin.append_left]
      exact (IsScalarTower.algebraMap_apply (l5bBaseCoord S V) (l5bField S V)
        (l5bOmega S V) (l5a1e_baseMap S V (MvPolynomial.X b))).symm
    · have hk : (Fin.natAdd (S.m + (S.h + 1)) c : Fin S.NN) = S.iY c := rfl
      rw [hk, l5bToOmega, l5bToK, l5a1e_toK_X_Y]
      simp only [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.aeval_X]
      rw [show S.iY c = Fin.natAdd (S.m + (S.h + 1)) c from rfl, Fin.append_right]
  have hΩadd : ∀ p q : MvPolynomial (Fin S.D) (l5bField S V),
      l5bToOmega S V (p + q) = l5bToOmega S V p + l5bToOmega S V q :=
    fun p q => map_add (MvPolynomial.map
      (algebraMap (l5bField S V) (l5bOmega S V))) p q
  have hΩmul : ∀ p q : MvPolynomial (Fin S.D) (l5bField S V),
      l5bToOmega S V (p * q) = l5bToOmega S V p * l5bToOmega S V q :=
    fun p q => map_mul (MvPolynomial.map
      (algebraMap (l5bField S V) (l5bOmega S V))) p q
  induction P using MvPolynomial.induction_on with
  | C a =>
      dsimp only [l5bToK, l5bToOmega, l5a1e_toK]
      rw [MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply 𝔽 (l5bField S V)
        (MvPolynomial (Fin S.D) (l5bField S V)),
        MvPolynomial.algebraMap_eq (l5bField S V) (Fin S.D),
        MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply 𝔽 (l5bField S V)
        (l5bOmega S V) a).symm
  | add P Q ihP ihQ =>
      change MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (P + Q))) =
        MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x) (P + Q)
      rw [map_add (l5bToK S V), hΩadd, map_add (MvPolynomial.eval x),
        map_add (MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x)),
        ihP, ihQ]
  | mul_X P k ih =>
      change MvPolynomial.eval x (l5bToOmega S V
        (l5bToK S V (P * MvPolynomial.X k))) =
        MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x)
          (P * MvPolynomial.X k)
      rw [map_mul (l5bToK S V), hΩmul, map_mul (MvPolynomial.eval x),
        map_mul (MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x))]
      rw [ih, hX k]

/-- Direction of the affine subspace fixing the base coordinates `(x,t,z)` to the generic point. -/
noncomputable def l5bSectionDir (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    Submodule (l5bOmega S V) (Fin S.NN → l5bOmega S V) where
  carrier := {v | ∀ b : Fin (S.m + (S.h + 1)), v (Fin.castAdd S.D b) = 0}
  add_mem' := by
    intro x y hx hy b
    simp [hx b, hy b]
  zero_mem' := by
    intro b
    simp
  smul_mem' := by
    intro c x hx b
    simp [hx b]

/-- The point with base coordinates equal to the generic point and zero `Y`-coordinates. -/
noncomputable def l5bSectionPoint (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] : Fin S.NN → l5bOmega S V :=
  Fin.append (l5bGenericPt S V) (fun _ : Fin S.D => 0)

/-- The affine subspace of `𝔸^{NN}(Ω)` fixing the base coordinates to the generic point. -/
noncomputable def l5bBaseAffine (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    AffineSubspace (l5bOmega S V) (Fin S.NN → l5bOmega S V) :=
  AffineSubspace.mk' (l5bSectionPoint S V) (l5bSectionDir S V)

private lemma l5b_mem_baseAffine (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (x : Fin S.NN → l5bOmega S V) :
    x ∈ l5bBaseAffine S V ↔
      ∀ b : Fin (S.m + (S.h + 1)), x (Fin.castAdd S.D b) = l5bGenericPt S V b := by
  rw [l5bBaseAffine, AffineSubspace.mem_mk']
  constructor
  · intro h b
    have hb := h b
    change x (Fin.castAdd S.D b) - (l5bSectionPoint S V) (Fin.castAdd S.D b) = 0 at hb
    rw [l5bSectionPoint, Fin.append_left] at hb
    exact sub_eq_zero.mp hb
  · intro h b
    change x (Fin.castAdd S.D b) - (l5bSectionPoint S V) (Fin.castAdd S.D b) = 0
    rw [l5bSectionPoint, Fin.append_left, h b, sub_self]

private lemma l5b_append_mem_baseAffine (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (x : Fin S.D → l5bOmega S V) :
    Fin.append (l5bGenericPt S V) x ∈ l5bBaseAffine S V := by
  rw [l5b_mem_baseAffine]
  intro b
  rw [Fin.append_left]

private lemma l5b_eq_append_of_mem_baseAffine (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (z : Fin S.NN → l5bOmega S V)
    (hz : z ∈ l5bBaseAffine S V) :
    z = Fin.append (l5bGenericPt S V) (fun c : Fin S.D => z (S.iY c)) := by
  funext i
  refine Fin.addCases (fun b => ?_) (fun c => ?_) i
  · rw [Fin.append_left]
    exact (l5b_mem_baseAffine S V z).mp hz b
  · have hi : (Fin.natAdd (S.m + (S.h + 1)) c : Fin S.NN) = S.iY c := rfl
    rw [Fin.append_right]
    exact congrArg z hi

private lemma l5b_mem_zeroLocus_span_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ}
    (f : Fin r → MvPolynomial (Fin S.NN) 𝔽) (z : Fin S.NN → l5bOmega S V) :
    z ∈ MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range f)) ↔
      ∀ i, MvPolynomial.aeval (R := 𝔽) z (f i) = 0 := by
  classical
  rw [MvPolynomial.zeroLocus_span]
  constructor
  · intro h i
    simpa using h (f i) ⟨i, rfl⟩
  · intro h P hP
    rcases hP with ⟨i, rfl⟩
    exact h i

private lemma l5b_gen_mem_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.D → l5bOmega S V) :
    x ∈ l5bGen S V E ↔
      ∀ i, MvPolynomial.aeval (R := 𝔽) (Fin.append (l5bGenericPt S V) x) (E i) = 0 := by
  classical
  rw [l5bGen, MvPolynomial.zeroLocus_span]
  constructor
  · intro h i
    have hi := h (l5bGenEq S V E i) ⟨i, rfl⟩
    have h1 : MvPolynomial.eval x (l5bGenEq S V E i) = 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using hi
    change MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (E i))) = 0 at h1
    rw [l5b_eval_toK S V (E i) x] at h1
    exact h1
  · intro h P hP
    rcases hP with ⟨i, rfl⟩
    rw [MvPolynomial.aeval_eq_eval]
    change MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (E i))) = 0
    rw [l5b_eval_toK S V (E i) x]
    exact h i

private lemma l5b_append_mem_zeroLocus_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.D → l5bOmega S V) :
    Fin.append (l5bGenericPt S V) x ∈
      MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ↔
      x ∈ l5bGen S V E := by
  rw [l5b_mem_zeroLocus_span_iff]
  exact (l5b_gen_mem_iff S V E x).symm

private lemma l5b_append_mem_section_iff (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.D → l5bOmega S V) :
    Fin.append (l5bGenericPt S V) x ∈
      (MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ∩
        (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V))) ↔
      x ∈ l5bGen S V E := by
  constructor
  · intro h
    exact (l5b_append_mem_zeroLocus_iff S V E x).mp h.1
  · intro hx
    exact ⟨(l5b_append_mem_zeroLocus_iff S V E x).mpr hx,
      l5b_append_mem_baseAffine S V x⟩

private lemma l5b_tail_mem_gen_of_mem_section (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽)
    (z : Fin S.NN → l5bOmega S V)
    (hz : z ∈ (MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ∩
        (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V)))) :
    (fun c : Fin S.D => z (S.iY c)) ∈ l5bGen S V E := by
  have hzapp := l5b_eq_append_of_mem_baseAffine S V z hz.2
  have hI : Fin.append (l5bGenericPt S V) (fun c : Fin S.D => z (S.iY c)) ∈
      MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) := by
    have hzI := hz.1
    rw [hzapp] at hzI
    exact hzI
  exact (l5b_append_mem_zeroLocus_iff S V E _).mp hI

/-- A closed set over an algebraically closed field is the zero set of its vanishing ideal. -/
lemma zeroLocus_vanishingIdeal_eq_of_isClosed {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} {Z : Set (Fin m → K)} (hZ : Var.IsClosedOver K K Z) :
    MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K Z) = Z := by
  obtain ⟨J, hJ⟩ := hZ
  rw [hJ, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  ext x
  rw [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx f hf
    exact hx f (Ideal.le_radical hf)
  · intro hx f hf
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
    have hpow : MvPolynomial.aeval (R := K) x (f ^ n) = 0 := by
      simpa using hx (f ^ n) hn
    rw [map_pow] at hpow
    exact eq_zero_of_pow_eq_zero hpow

lemma l5b_baseAffine_closed (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    Var.IsClosedOver (l5bOmega S V) (l5bOmega S V)
      (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V)) := by
  classical
  let J : Ideal (MvPolynomial (Fin S.NN) (l5bOmega S V)) :=
    Ideal.span (Set.range fun b : Fin (S.m + (S.h + 1)) =>
      MvPolynomial.X (Fin.castAdd S.D b) - MvPolynomial.C (l5bGenericPt S V b))
  refine ⟨J, ?_⟩
  ext z
  change z ∈ l5bBaseAffine S V ↔ z ∈ MvPolynomial.zeroLocus (l5bOmega S V) J
  rw [l5b_mem_baseAffine]
  constructor
  · intro hz
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V) J
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V)
      (Ideal.span (Set.range (fun b : Fin (S.m + (S.h + 1)) =>
        MvPolynomial.X (Fin.castAdd S.D b) - MvPolynomial.C (l5bGenericPt S V b))))
    rw [MvPolynomial.zeroLocus_span]
    rintro _ ⟨b', rfl⟩
    have hb := hz b'
    change MvPolynomial.aeval (R := l5bOmega S V) z
      (MvPolynomial.X (Fin.castAdd S.D b') -
        MvPolynomial.C (l5bGenericPt S V b')) = 0
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    change z (Fin.castAdd S.D b') - l5bGenericPt S V b' = 0
    rw [hb, sub_self]
  · intro hz b
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V) J at hz
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V)
      (Ideal.span (Set.range (fun b : Fin (S.m + (S.h + 1)) =>
        MvPolynomial.X (Fin.castAdd S.D b) - MvPolynomial.C (l5bGenericPt S V b)))) at hz
    rw [MvPolynomial.zeroLocus_span] at hz
    have hb := hz _ ⟨b, rfl⟩
    have hb' : z (Fin.castAdd S.D b) - l5bGenericPt S V b = 0 := by
      change MvPolynomial.aeval (R := l5bOmega S V) z
        (MvPolynomial.X (Fin.castAdd S.D b) -
          MvPolynomial.C (l5bGenericPt S V b)) = 0 at hb
      rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hb
      change z (Fin.castAdd S.D b) - l5bGenericPt S V b = 0 at hb
      exact hb
    exact sub_eq_zero.mp hb'

lemma l5b_zeroLocus_span_closed (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) :
    Var.IsClosedOver (l5bOmega S V) (l5bOmega S V)
      (MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E))) := by
  classical
  let φ : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.NN) (l5bOmega S V) :=
    MvPolynomial.map (algebraMap 𝔽 (l5bOmega S V))
  let J : Ideal (MvPolynomial (Fin S.NN) (l5bOmega S V)) :=
    Ideal.span (Set.range fun i => φ (E i))
  refine ⟨J, ?_⟩
  ext z
  rw [l5b_mem_zeroLocus_span_iff S V E z]
  constructor
  · intro hz
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V)
      (Ideal.span (Set.range fun i => φ (E i)))
    rw [MvPolynomial.zeroLocus_span]
    rintro _ ⟨i, rfl⟩
    rw [show MvPolynomial.aeval (R := l5bOmega S V) z (φ (E i)) =
        MvPolynomial.aeval (R := 𝔽) z (E i) from
      MvPolynomial.aeval_map_algebraMap (A := l5bOmega S V) z (E i)]
    exact hz i
  · intro hz i
    change z ∈ MvPolynomial.zeroLocus (l5bOmega S V)
      (Ideal.span (Set.range fun i => φ (E i))) at hz
    rw [MvPolynomial.zeroLocus_span] at hz
    have hi := hz (φ (E i)) ⟨i, rfl⟩
    rwa [show MvPolynomial.aeval (R := l5bOmega S V) z (φ (E i)) =
        MvPolynomial.aeval (R := 𝔽) z (E i) from
      MvPolynomial.aeval_map_algebraMap (A := l5bOmega S V) z (E i)] at hi

lemma l5b_isClosedOver_inter {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    {Z₁ Z₂ : Set (Fin m → K)} (h₁ : Var.IsClosedOver K K Z₁)
    (h₂ : Var.IsClosedOver K K Z₂) : Var.IsClosedOver K K (Z₁ ∩ Z₂) := by
  obtain ⟨I, hI⟩ := h₁
  obtain ⟨J, hJ⟩ := h₂
  refine ⟨I ⊔ J, ?_⟩
  ext x
  rw [Set.mem_inter_iff, hI, hJ]
  constructor
  · rintro ⟨hxI, hxJ⟩
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    rcases Submodule.mem_sup.mp hf with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    have hxI' := (MvPolynomial.mem_zeroLocus_iff.mp hxI) a ha
    have hxJ' := (MvPolynomial.mem_zeroLocus_iff.mp hxJ) b hb
    rw [hxI', hxJ', add_zero]
  · intro hx
    constructor
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_zeroLocus_iff.mp hx) f (Ideal.mem_sup_left hf)
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_zeroLocus_iff.mp hx) f (Ideal.mem_sup_right hf)

noncomputable def l5bProjLin (S : FrobSystem 𝔽) (Ω : Type*) [Field Ω] :
    (Fin S.NN → Ω) →ₗ[Ω] (Fin S.D → Ω) :=
  { toFun := fun z c => z (S.iY c)
    map_add' := by
      intro x y
      funext c
      rfl
    map_smul' := by
      intro a x
      funext c
      rfl }

noncomputable def l5bEmbedLin (S : FrobSystem 𝔽) (Ω : Type*) [Field Ω] :
    (Fin S.D → Ω) →ₗ[Ω] (Fin S.NN → Ω) :=
  { toFun := fun x => Fin.append (fun _ : Fin (S.m + (S.h + 1)) => (0 : Ω)) x
    map_add' := by
      intro x y
      funext i
      refine Fin.addCases (fun b => ?_) (fun c => ?_) i
      · simp [Pi.add_apply]
      · simp [Pi.add_apply]
    map_smul' := by
      intro a x
      funext i
      refine Fin.addCases (fun b => ?_) (fun c => ?_) i
      · simp [Pi.smul_apply]
      · simp [Pi.smul_apply] }

noncomputable def l5bEmbedAffine (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    (Fin S.D → l5bOmega S V) →ᵃ[l5bOmega S V] (Fin S.NN → l5bOmega S V) :=
  AffineMap.mk' (fun x => Fin.append (l5bGenericPt S V) x)
    (l5bEmbedLin S (l5bOmega S V)) (0 : Fin S.D → l5bOmega S V) (by
      intro x
      funext i
      refine Fin.addCases (fun b => ?_) (fun c => ?_) i <;>
        simp [l5bEmbedLin, Pi.add_apply])

lemma l5bProj_image_section (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) :
    (l5bProjLin S (l5bOmega S V)).toAffineMap ''
        (MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ∩
          (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V))) =
      l5bGen S V E := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact l5b_tail_mem_gen_of_mem_section S V E z hz
  · intro hx
    refine ⟨Fin.append (l5bGenericPt S V) x,
      (l5b_append_mem_section_iff S V E x).mpr hx, ?_⟩
    funext c
    change Fin.append (l5bGenericPt S V) x (S.iY c) = x c
    rw [show S.iY c = Fin.natAdd (S.m + (S.h + 1)) c from rfl, Fin.append_right]

lemma l5bEmbed_image_gen (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} (E : Fin r → MvPolynomial (Fin S.NN) 𝔽) :
    l5bEmbedAffine S V '' (l5bGen S V E) =
      (MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ∩
        (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V))) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Fin.append (l5bGenericPt S V) x ∈
      MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range E)) ∩
        (l5bBaseAffine S V : Set (Fin S.NN → l5bOmega S V))
    exact (l5b_append_mem_section_iff S V E x).mpr hx
  · intro hz
    refine ⟨fun c : Fin S.D => z (S.iY c),
      l5b_tail_mem_gen_of_mem_section S V E z hz, ?_⟩
    change Fin.append (l5bGenericPt S V) (fun c : Fin S.D => z (S.iY c)) = z
    exact (l5b_eq_append_of_mem_baseAffine S V z hz.2).symm

/-- Dimension of a zero set over an algebraically closed extension equals the Krull dimension
of the quotient over the base field. -/
private lemma l5b_dim_zeroLocus_eq_ringKrullDim {F K : Type*} [Field F] [Field K] [IsAlgClosed K]
    [Algebra F K] {m : ℕ} (I : Ideal (MvPolynomial (Fin m) F)) :
    Var.dim (MvPolynomial.zeroLocus K I) = ringKrullDim (MvPolynomial (Fin m) F ⧸ I) := by
  classical
  let R := MvPolynomial (Fin m) F
  let B := MvPolynomial (Fin m) K
  let φ : R →+* B := MvPolynomial.map (algebraMap F K)
  have hzero : zeroLocus K I = zeroLocus K (I.map φ) := by
    ext x
    change (∀ p ∈ I, (MvPolynomial.aeval (R := F) x) p = 0) ↔
      (∀ p ∈ I.map φ, (MvPolynomial.aeval (R := K) x) p = 0)
    have hcomap : Ideal.comap φ
        (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := F) x).toRingHom := by
      ext q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q]
    constructor
    · intro h p hp
      have hI : I ≤ Ideal.comap φ
          (RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) := by
        rw [hcomap]
        exact h
      have hle : I.map φ ≤ RingHom.ker
          (MvPolynomial.aeval (R := K) x).toRingHom :=
        (Ideal.map_le_iff_le_comap).mpr hI
      exact hle hp
    · intro h q hq
      have hmem : φ q ∈ I.map φ := Ideal.mem_map_of_mem _ hq
      have hz := h (φ q) hmem
      rwa [show (MvPolynomial.aeval (R := K) x) (φ q) =
          (MvPolynomial.aeval (R := F) x) q from
        MvPolynomial.aeval_map_algebraMap (A := K) x q] at hz
  have hrad : vanishingIdeal K (zeroLocus K I) = (I.map φ).radical := by
    rw [hzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) (I := I.map φ)
  let e1 : (R ⧸ I) ⊗[F] K ≃+* (R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K)) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := F) (S := F) (T := K) (A := R) I).toRingEquiv
  let ρ : R ⊗[F] K ≃+* B :=
    (Algebra.TensorProduct.comm F R K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv F K).toRingEquiv
  have hρ : ∀ q : R, ρ (algebraMap R (R ⊗[F] K) q) = φ q := by
    intro q
    change (MvPolynomial.algebraTensorAlgEquiv F K)
      ((Algebra.TensorProduct.comm F R K) (algebraMap R (R ⊗[F] K) q)) = φ q
    have h1 : algebraMap R (R ⊗[F] K) q = q ⊗ₜ[F] (1 : K) := rfl
    rw [h1, Algebra.TensorProduct.comm_tmul]
    rw [show (MvPolynomial.algebraTensorAlgEquiv (σ := Fin m) F K) ((1 : K) ⊗ₜ[F] q) =
        (1 : K) • MvPolynomial.map (algebraMap F K) q from
      MvPolynomial.algebraTensorAlgEquiv_tmul (R := F) (A := K) (σ := Fin m) (1 : K) q]
    simp [φ]
  have hmap' : ρ.toRingHom.comp (algebraMap R (R ⊗[F] K)) = φ := by
    apply RingHom.ext
    intro q
    exact hρ q
  have hmap : I.map φ = (I.map (algebraMap R (R ⊗[F] K))).map ρ := by
    rw [← hmap']
    exact (Ideal.map_map (algebraMap R (R ⊗[F] K)) ρ.toRingHom).symm
  let e2 : (R ⊗[F] K ⧸ I.map (algebraMap R (R ⊗[F] K))) ≃+* (B ⧸ I.map φ) :=
    Ideal.quotientEquiv (I.map (algebraMap R (R ⊗[F] K))) (I.map φ) ρ hmap
  have hdim : ringKrullDim (B ⧸ I.map φ) = ringKrullDim (R ⧸ I) := by
    calc ringKrullDim (B ⧸ I.map φ)
        = ringKrullDim ((R ⊗[F] K) ⧸ I.map (algebraMap R (R ⊗[F] K))) :=
          (ringKrullDim_eq_of_ringEquiv e2).symm
      _ = ringKrullDim ((R ⧸ I) ⊗[F] K) :=
          (ringKrullDim_eq_of_ringEquiv e1).symm
      _ = ringKrullDim (K ⊗[F] (R ⧸ I)) :=
          ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm F (R ⧸ I) K).toRingEquiv
      _ = ringKrullDim (R ⧸ I) :=
          TauCeti.ringKrullDim_tensorProduct_field_of_finiteType K (R ⧸ I)
  have hrad_dim : ringKrullDim (B ⧸ (I.map φ).radical) = ringKrullDim (B ⧸ I.map φ) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  unfold Var.dim
  rw [hrad, hrad_dim]
  exact hdim


/-- Degree of a variety defined over `F` is independent of the chosen algebraically closed
extension of `F`. -/
theorem deg_zeroLocus_eq_of_isAlgClosed {F M Ω : Type*} [Field F] [Field M] [Field Ω]
    [IsAlgClosed M] [IsAlgClosed Ω] [Algebra F M] [Algebra F Ω] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) F)) :
    Var.deg (MvPolynomial.zeroLocus M I) = Var.deg (MvPolynomial.zeroLocus Ω I) := by
  classical
  let R := TensorProduct F M Ω
  have htmul : (1 : R) ≠ 0 := by
    intro h
    obtain ⟨fm, hfm⟩ := Module.Projective.exists_dual_eq_one F (x := (1 : M)) one_ne_zero
    let idΩ : Ω →ₗ[F] Ω := LinearMap.id
    let g : R →ₗ[F] Ω := (TensorProduct.lid F Ω).toLinearMap.comp
      (TensorProduct.map (R₂ := F) fm idΩ)
    have hg : g (1 : R) = 1 := by
      change (TensorProduct.lid F Ω) (TensorProduct.map (R₂ := F) fm idΩ
        (1 : TensorProduct F M Ω)) = 1
      rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, TensorProduct.lid_tmul]
      simp [idΩ, hfm]
    rw [h] at hg
    simp at hg
  have hRnt : Nontrivial R := ⟨⟨0, 1, fun h => htmul h.symm⟩⟩
  obtain ⟨mmax, hmax⟩ := @Ideal.exists_maximal R _ hRnt
  letI hKfield : Field (TensorProduct F M Ω ⧸ mmax) := Ideal.Quotient.field mmax
  let fΩ : Ω →+* (TensorProduct F M Ω ⧸ mmax) :=
    (Ideal.Quotient.mk mmax).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := M) (B := Ω)).toRingHom
  letI algΩK : Algebra Ω (TensorProduct F M Ω ⧸ mmax) := fΩ.toAlgebra
  have hscΩK : IsScalarTower F Ω (TensorProduct F M Ω ⧸ mmax) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change Ideal.Quotient.mk mmax (algebraMap F R x) =
      fΩ (algebraMap F Ω x)
    change Ideal.Quotient.mk mmax (algebraMap F M x ⊗ₜ[F] (1 : Ω)) =
      Ideal.Quotient.mk mmax ((1 : M) ⊗ₜ[F] algebraMap F Ω x)
    congr 1
    rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have h1 := Var.deg_zeroLocus_eq (F := F) (Ω := M)
    (Ω' := AlgebraicClosure (TensorProduct F M Ω ⧸ mmax)) (I := I)
  have h2 := Var.deg_zeroLocus_eq (F := F) (Ω := Ω)
    (Ω' := AlgebraicClosure (TensorProduct F M Ω ⧸ mmax)) (I := I)
  exact h1.trans h2.symm

/-- The first `μ` standard coordinates inside `Fin D`. -/
noncomputable def l5bII {D μ : ℕ} (hμ : μ ≤ D) (a : Fin μ) : Fin D :=
  ⟨a.val, lt_of_lt_of_le a.isLt hμ⟩

/-- The coordinate `μ + j` inside `Fin D` for `j : Fin (D - μ)`. -/
noncomputable def l5bJJ {D μ : ℕ} (hμ : μ ≤ D) (j : Fin (D - μ)) : Fin D :=
  ⟨μ + j.val, by have := j.isLt; omega⟩

/-- The last variable of `Fin (μ + 1)`. -/
noncomputable def l5bLast (μ : ℕ) : Fin (μ + 1) := ⟨μ, Nat.lt_succ_self μ⟩

/-- The index in `Fin D` of the `a`-th linear form of row `j`: the first `μ` forms are
`l5bII`, the last one is `l5bJJ j`. -/
noncomputable def l5bRow {D μ : ℕ} (hμ : μ ≤ D) (j : Fin (D - μ))
    (a : Fin (μ + 1)) : Fin D :=
  Fin.append (fun b : Fin μ => l5bII hμ b) (fun _ : Fin 1 => l5bJJ hμ j) a

/-- Value at `y` of the `i`-th linear form with coefficient matrix `L`. -/
noncomputable def l5bCoordVal {K Ω : Type*} [CommSemiring K] [CommSemiring Ω] [Algebra K Ω]
    {D : ℕ} (L : Matrix (Fin D) (Fin D) K) (y : Fin D → Ω) (i : Fin D) : Ω :=
  ∑ k, algebraMap K Ω (L i k) * y k

/-- The vector `(ℓ_1(y),…,ℓ_μ(y),ℓ_j(y)) ∈ Ω^{μ+1}`. -/
noncomputable def l5bVec {K Ω : Type*} [CommSemiring K] [CommSemiring Ω] [Algebra K Ω]
    {D μ : ℕ} (hμ : μ ≤ D) (L : Matrix (Fin D) (Fin D) K)
    (j : Fin (D - μ)) (y : Fin D → Ω) : Fin (μ + 1) → Ω :=
  Fin.append (fun a : Fin μ => l5bCoordVal L y (l5bII hμ a))
    (fun _ : Fin 1 => l5bCoordVal L y (l5bJJ hμ j))
/-- The linear form with coefficient row `i` of `L`. -/
noncomputable def l5bLinPoly {K : Type*} [CommSemiring K] {D : ℕ}
    (L : Matrix (Fin D) (Fin D) K) (i : Fin D) : MvPolynomial (Fin D) K :=
  ∑ k : Fin D, MvPolynomial.C (L i k) * MvPolynomial.X k

/-- Pull back a polynomial in `μ + 1` variables along `(ℓ_1,…,ℓ_μ,ℓ_j)`. -/
noncomputable def l5bComp {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) : MvPolynomial (Fin D) K :=
  MvPolynomial.aeval (Fin.append
    (fun a : Fin μ => l5bLinPoly L (l5bII hμ a))
    (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j))) h

lemma l5b_eval_comp {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {D μ : ℕ} (hμ : μ ≤ D) (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) (y : Fin D → Ω) :
    MvPolynomial.aeval (R := Ω) y
        (MvPolynomial.map (algebraMap K Ω) (l5bComp hμ L j h)) =
      MvPolynomial.aeval (R := Ω) (l5bVec hμ L j y)
        (MvPolynomial.map (algebraMap K Ω) h) := by
  classical
  let φD : MvPolynomial (Fin D) K →+* MvPolynomial (Fin D) Ω :=
    MvPolynomial.map (algebraMap K Ω)
  let φμ : MvPolynomial (Fin (μ + 1)) K →+* MvPolynomial (Fin (μ + 1)) Ω :=
    MvPolynomial.map (algebraMap K Ω)
  let lhs : MvPolynomial (Fin (μ + 1)) K →+* Ω :=
    ((MvPolynomial.aeval (R := Ω) y).toRingHom.comp φD).comp
      (MvPolynomial.aeval (R := K)
        (Fin.append (fun a : Fin μ => l5bLinPoly L (l5bII hμ a))
          (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j)))).toRingHom
  let rhs : MvPolynomial (Fin (μ + 1)) K →+* Ω :=
    (MvPolynomial.aeval (R := Ω) (l5bVec hμ L j y)).toRingHom.comp φμ
  have hfun : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhs, rhs, φD, φμ]
    · intro a
      refine Fin.addCases (fun b : Fin μ => ?_) (fun c : Fin 1 => ?_) a
      · simp [lhs, rhs, φD, φμ, l5bLinPoly, l5bVec, l5bCoordVal, l5bII]
      · obtain ⟨c0, rfl⟩ : ∃ c0, c = 0 := ⟨0, Subsingleton.elim _ _⟩
        simp [lhs, rhs, φD, φμ, l5bLinPoly, l5bVec, l5bCoordVal, l5bJJ]
  simpa [lhs, rhs, φD, φμ, l5bComp] using DFunLike.congr_fun hfun h

lemma l5b_map_comp {K Ω : Type*} [CommSemiring K] [CommSemiring Ω] [Algebra K Ω]
    {D μ : ℕ} (hμ : μ ≤ D) (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) :
    MvPolynomial.map (algebraMap K Ω) (l5bComp hμ L j h) =
      l5bComp hμ (L.map (algebraMap K Ω)) j
        (MvPolynomial.map (algebraMap K Ω) h) := by
  classical
  let φD : MvPolynomial (Fin D) K →+* MvPolynomial (Fin D) Ω :=
    MvPolynomial.map (algebraMap K Ω)
  let φμ : MvPolynomial (Fin (μ + 1)) K →+* MvPolynomial (Fin (μ + 1)) Ω :=
    MvPolynomial.map (algebraMap K Ω)
  let lhs : MvPolynomial (Fin (μ + 1)) K →+* MvPolynomial (Fin D) Ω :=
    φD.comp (MvPolynomial.aeval (R := K)
      (Fin.append (fun a : Fin μ => l5bLinPoly L (l5bII hμ a))
        (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j)))).toRingHom
  let rhs : MvPolynomial (Fin (μ + 1)) K →+* MvPolynomial (Fin D) Ω :=
    (MvPolynomial.aeval (R := Ω)
      (Fin.append (fun a : Fin μ => l5bLinPoly (L.map (algebraMap K Ω)) (l5bII hμ a))
        (fun _ : Fin 1 => l5bLinPoly (L.map (algebraMap K Ω)) (l5bJJ hμ j)))).toRingHom.comp φμ
  have hfun : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhs, rhs, φD, φμ]
    · intro a
      refine Fin.addCases (fun b : Fin μ => ?_) (fun c : Fin 1 => ?_) a
      · simp [lhs, rhs, φD, φμ, l5bLinPoly, l5bII]
      · obtain ⟨c0, rfl⟩ : ∃ c0, c = 0 := ⟨0, Subsingleton.elim _ _⟩
        simp [lhs, rhs, φD, φμ, l5bLinPoly, l5bJJ]
  simpa [lhs, rhs, φD, φμ, l5bComp] using DFunLike.congr_fun hfun h

private lemma l5b_comp_C {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) (a : K) :
    l5bComp hμ L j (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [l5bComp]

private lemma l5b_comp_X {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) (a : Fin (μ + 1)) :
    l5bComp hμ L j (MvPolynomial.X a) =
      Fin.append (fun b : Fin μ => l5bLinPoly L (l5bII hμ b))
        (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j)) a := by
  simp [l5bComp]

private lemma l5b_comp_one {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) :
    l5bComp hμ L j (1 : MvPolynomial (Fin (μ + 1)) K) = 1 := by
  simp [l5bComp]

private lemma l5b_comp_zero {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) :
    l5bComp hμ L j (0 : MvPolynomial (Fin (μ + 1)) K) = 0 := by
  simp [l5bComp]

private lemma l5b_comp_add {K : Type*} [CommRing K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (p q : MvPolynomial (Fin (μ + 1)) K) :
    l5bComp hμ L j (p + q) = l5bComp hμ L j p + l5bComp hμ L j q := by
  simp [l5bComp]

private lemma l5b_comp_mul {K : Type*} [CommRing K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (p q : MvPolynomial (Fin (μ + 1)) K) :
    l5bComp hμ L j (p * q) = l5bComp hμ L j p * l5bComp hμ L j q := by
  simp [l5bComp]

lemma l5b_pderiv_comp {K : Type*} [CommRing K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) (k : Fin D) :
    MvPolynomial.pderiv k (l5bComp hμ L j h) =
      ∑ a : Fin (μ + 1), l5bComp hμ L j (MvPolynomial.pderiv a h) *
        MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X a)) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C c =>
      simp [l5bComp]
  | add p q hp hq =>
      rw [l5b_comp_add]
      rw [show MvPolynomial.pderiv k (l5bComp hμ L j p + l5bComp hμ L j q) =
        MvPolynomial.pderiv k (l5bComp hμ L j p) + MvPolynomial.pderiv k (l5bComp hμ L j q)
        from map_add (MvPolynomial.pderiv k) _ _]
      rw [hp, hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show MvPolynomial.pderiv a (p + q) = MvPolynomial.pderiv a p + MvPolynomial.pderiv a q
        from map_add (MvPolynomial.pderiv a) _ _]
      rw [l5b_comp_add, add_mul]
  | mul_X p b hp =>
      have hderivX : ∀ a : Fin (μ + 1),
          MvPolynomial.pderiv (R := K) a
              (MvPolynomial.X b : MvPolynomial (Fin (μ + 1)) K) =
            if a = b then (1 : MvPolynomial (Fin (μ + 1)) K) else 0 := by
        intro a
        rw [MvPolynomial.pderiv_X]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [l5b_comp_mul, MvPolynomial.pderiv_mul, hp]
      have hsecond : l5bComp hμ L j p *
          MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X b)) =
          ∑ a : Fin (μ + 1), l5bComp hμ L j p *
            (l5bComp hμ L j (MvPolynomial.pderiv a (MvPolynomial.X b)) *
              MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X a))) := by
        rw [Finset.sum_eq_single b]
        · rw [hderivX b, if_pos rfl, l5b_comp_one, one_mul]
        · intro a _ hab
          rw [hderivX a, if_neg hab, l5b_comp_zero, zero_mul, mul_zero]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      have hsum : ∑ a : Fin (μ + 1),
          l5bComp hμ L j (MvPolynomial.pderiv a (p * MvPolynomial.X b)) *
            MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X a)) =
          (∑ a : Fin (μ + 1), l5bComp hμ L j (MvPolynomial.pderiv a p) *
            MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X a))) *
              l5bComp hμ L j (MvPolynomial.X b) +
            l5bComp hμ L j p *
              MvPolynomial.pderiv k (l5bComp hμ L j (MvPolynomial.X b)) := by
        rw [Finset.sum_mul, hsecond, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MvPolynomial.pderiv_mul, l5b_comp_add, l5b_comp_mul, l5b_comp_mul]
        rw [hderivX a]
        by_cases hab : a = b
        · subst hab
          simp [l5b_comp_one, l5b_comp_zero]
          ring
        · simp [hab, l5b_comp_one, l5b_comp_zero]
          ring
      rw [hsum]

lemma l5b_ringHom_sum {α β ι : Type*} [NonAssocSemiring α] [NonAssocSemiring β]
    (φ : α →+* β) (s : Finset ι) (f : ι → α) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, ih, Finset.sum_insert ha]

lemma l5b_linearMap_sum {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (φ : M →ₗ[R] N) (s : Finset ι) (f : ι → M) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero, Finset.sum_empty]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, ih, Finset.sum_insert ha]

lemma l5bRow_castSucc {D μ : ℕ} (hμ : μ ≤ D) (j : Fin (D - μ))
    (b : Fin μ) : l5bRow hμ j (Fin.castSucc b) = l5bII hμ b := by
  change Fin.append (fun b : Fin μ => l5bII hμ b) (fun _ : Fin 1 => l5bJJ hμ j)
    (Fin.castAdd 1 b) = l5bII hμ b
  rw [Fin.append_left]

lemma l5bRow_last {D μ : ℕ} (hμ : μ ≤ D) (j : Fin (D - μ)) :
    l5bRow hμ j (Fin.last μ) = l5bJJ hμ j := by
  change Fin.append (fun b : Fin μ => l5bII hμ b) (fun _ : Fin 1 => l5bJJ hμ j)
    (Fin.natAdd μ (0 : Fin 1)) = l5bJJ hμ j
  rw [Fin.append_right]

lemma l5b_comp_X_eq_lin {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ)) (a : Fin (μ + 1)) :
    l5bComp hμ L j (MvPolynomial.X a) = l5bLinPoly L (l5bRow hμ j a) := by
  rw [l5b_comp_X]
  change Fin.append (fun b : Fin μ => l5bLinPoly L (l5bII hμ b))
      (fun _ : Fin 1 => l5bLinPoly L (l5bJJ hμ j)) a = _
  unfold l5bRow
  refine Fin.addCases (fun b => ?_) (fun d => ?_) a
  · simp only [Fin.append_left]
  · obtain ⟨d0, rfl⟩ : ∃ d0, d = 0 := ⟨0, Subsingleton.elim _ _⟩
    simp only [Fin.append_right]

lemma l5b_eval_comp_self {K : Type*} [Field K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) (y : Fin D → K) :
    MvPolynomial.eval y (l5bComp hμ L j h) =
      MvPolynomial.eval (l5bVec hμ L j y) h := by
  have hh := l5b_eval_comp (K := K) (Ω := K) hμ L j h y
  simpa using hh

lemma l5b_comp_pow {K : Type*} [CommSemiring K] {D μ : ℕ} (hμ : μ ≤ D)
    (L : Matrix (Fin D) (Fin D) K) (j : Fin (D - μ))
    (h : MvPolynomial (Fin (μ + 1)) K) (n : ℕ) :
    l5bComp hμ L j (h ^ n) = (l5bComp hμ L j h) ^ n := by
  dsimp [l5bComp]
  exact map_pow _ h n

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- L5-b1a helper (dimension of the generic fibre): the geometric generic fibre has dimension
`μ = dim W - dim(V × 𝔸^{h+1})`. -/
theorem l5b1_fibre_dim (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    Var.dim (l5bGen S V E) = (μ : WithBot ℕ∞) := by
  classical
  let P := MvPolynomial (Fin S.NN) 𝔽
  let Q : Ideal P := Ideal.span (Set.range E)
  let IW : Ideal P := MvPolynomial.vanishingIdeal 𝔽 W
  let C := P ⧸ IW
  haveI hIWprime : IW.IsPrime := hW.2.2
  haveI hCdom : IsDomain C := Ideal.Quotient.isDomain IW
  have hIWrad : IW = Q.radical := by
    dsimp [IW, Q]
    rw [hWzero]
    exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (I := Ideal.span (Set.range E))
  let xEmbed : MvPolynomial (Fin S.m) 𝔽 →+* C :=
    (Ideal.Quotient.mk IW).comp
      (MvPolynomial.rename (fun i : Fin S.m => S.ix i)).toRingHom
  have hIV_le : vanishingIdeal 𝔽 V ≤ RingHom.ker xEmbed := by
    intro f hf
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk IW
      (MvPolynomial.rename (fun i : Fin S.m => S.ix i) f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    have hf0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hf)
      (fun i => w (S.ix i)) (hsub w hw)
    rw [MvPolynomial.aeval_rename]
    exact hf0
  have hIV_le' : ∀ a ∈ vanishingIdeal 𝔽 V, xEmbed a = 0 := by
    intro a ha
    exact RingHom.mem_ker.mp (hIV_le ha)
  let AtoC : l5a1e_A S V →+* C :=
    Ideal.Quotient.lift (vanishingIdeal 𝔽 V) xEmbed hIV_le'
  let tzC : Fin (S.h + 1) → C :=
    fun j => Ideal.Quotient.mk IW (MvPolynomial.X (S.itz j))
  let BtoC : l5bBaseCoord S V →+* C := MvPolynomial.eval₂Hom AtoC tzC
  have hBtoC_baseMap : BtoC.comp (l5a1e_baseMap S V).toRingHom =
      (Ideal.Quotient.mk IW).comp (MvPolynomial.rename (embBase S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      show BtoC (l5a1e_baseMap S V (MvPolynomial.C a)) =
        Ideal.Quotient.mk IW (MvPolynomial.rename (embBase S) (MvPolynomial.C a))
      have hbase : l5a1e_baseMap S V (MvPolynomial.C a) =
          (MvPolynomial.C (algebraMap 𝔽 (l5a1e_A S V) a) : l5a1e_B S V) := by
        simp [l5a1e_baseMap]
      rw [hbase, show MvPolynomial.rename (embBase S) (MvPolynomial.C a) =
        MvPolynomial.C a by simp]
      have halg : (algebraMap 𝔽 (l5a1e_A S V) a) =
          Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a) := by
        change (algebraMap 𝔽 (l5a1e_A S V) a) =
          Ideal.Quotient.mk (vanishingIdeal 𝔽 V)
            ((algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽)) a)
        rw [Ideal.Quotient.mk_algebraMap]
      have hconst : BtoC (algebraMap 𝔽 (l5bBaseCoord S V) a) =
          Ideal.Quotient.mk IW (MvPolynomial.C a) := by
        rw [show (algebraMap 𝔽 (l5bBaseCoord S V) a) =
            (MvPolynomial.C (algebraMap 𝔽 (l5a1e_A S V) a) :
              MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)) by
          rw [IsScalarTower.algebraMap_apply 𝔽 (l5a1e_A S V)
            (MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V))]
          rw [MvPolynomial.algebraMap_eq (l5a1e_A S V) (Fin (S.h + 1))]]
        simp only [BtoC, MvPolynomial.eval₂Hom_C]
        change AtoC (algebraMap 𝔽 (l5a1e_A S V) a) = _
        rw [halg]
        change Ideal.Quotient.lift (vanishingIdeal 𝔽 V) xEmbed hIV_le'
          (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a)) = _
        rw [Ideal.Quotient.lift_mk]
        change Ideal.Quotient.mk IW
          (MvPolynomial.rename (fun i : Fin S.m => S.ix i)
            (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C]
      -- hbase target is C (algebraMap A a); use hconst via rewrite
      change BtoC (MvPolynomial.C (algebraMap 𝔽 (l5a1e_A S V) a)) = _
      exact hconst
    · intro i
      refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · simp [BtoC, AtoC, xEmbed, l5a1e_baseMap_X_x, embBase, FrobSystem.ix,
          MvPolynomial.rename_X]
      · simp [BtoC, AtoC, xEmbed, tzC, l5a1e_baseMap_X_tz, embBase, FrobSystem.itz,
          MvPolynomial.rename_X]
  have hBtoC_ker : ∀ b : l5bBaseCoord S V, BtoC b = 0 → b = 0 := by
    intro b hb
    obtain ⟨P0, hP0⟩ := l5a1e_baseMap_surjective S V b
    have hmk : Ideal.Quotient.mk IW (MvPolynomial.rename (embBase S) P0) = 0 := by
      have h := RingHom.congr_fun hBtoC_baseMap P0
      simpa [hP0, hb] using h.symm
    have hmem : MvPolynomial.rename (embBase S) P0 ∈ IW :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hP0W : ∀ w0 ∈ W,
        MvPolynomial.aeval (R := 𝔽) (fun i => w0 (Fin.castAdd S.D i)) P0 = 0 := by
      intro w0 hw0
      have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) w0 hw0
      rw [MvPolynomial.aeval_rename] at h0
      simpa [embBase, Function.comp_def] using h0
    have hbaseCyl : P0 ∈ baseCylIdeal S V := by
      intro w hxV
      have hdomP := hdom P0 hP0W (fun i => w (S.ix i)) hxV
        (fun j => w (S.itz j))
      rw [MvPolynomial.aeval_rename]
      have hpt : (w ∘ embBase S) =
          Fin.append (fun i => w (S.ix i)) (fun j => w (S.itz j)) := by
        funext b
        refine Fin.addCases (fun i => ?_) (fun j => ?_) b
        · simp [embBase, FrobSystem.ix, Fin.append_left]
        · simp [embBase, FrobSystem.itz, Fin.append_right]
      rw [hpt]
      exact hdomP
    have hbase0 : l5a1e_baseMap S V P0 = 0 := by
      by_contra hne
      obtain ⟨w, hw, hneval⟩ := l5a1e_exists_point_of_baseMap_ne_zero S hV P0 hne
      exact hneval (by simpa [embBase, Function.comp_def] using hbaseCyl w hw)
    exact hP0.symm.trans hbase0
  have hBtoC_inj : Function.Injective BtoC := by
    intro b1 b2 h
    have hm : BtoC (b1 - b2) = BtoC b1 - BtoC b2 := RingHom.map_sub BtoC b1 b2
    have hsub : BtoC (b1 - b2) = 0 := by rw [hm, h, sub_self]
    exact sub_eq_zero.mp (hBtoC_ker (b1 - b2) hsub)
  let gBC : l5bBaseCoord S V →+* FractionRing C :=
    (algebraMap C (FractionRing C)).comp BtoC
  have hgBC_inj : Function.Injective gBC := by
    intro b1 b2 h
    exact hBtoC_inj ((IsFractionRing.injective C (FractionRing C)) h)
  have hgBC_units : ∀ y : nonZeroDivisors (l5bBaseCoord S V),
      IsUnit (gBC (y : l5bBaseCoord S V)) := by
    intro y
    rw [isUnit_iff_ne_zero]
    intro h0
    have hc : BtoC (y : l5bBaseCoord S V) = 0 := by
      apply IsFractionRing.injective C (FractionRing C)
      simpa [gBC, RingHom.comp_apply] using h0
    exact nonZeroDivisors.ne_zero y.2 (hBtoC_ker _ hc)
  let coeffMap : l5bField S V →+* FractionRing C :=
    IsLocalization.lift (R := l5bBaseCoord S V)
      (M := nonZeroDivisors (l5bBaseCoord S V))
      (S := l5bField S V) (P := FractionRing C) (g := gBC) hgBC_units
  have hcoeffMap_alg : ∀ b : l5bBaseCoord S V,
      coeffMap (algebraMap (l5bBaseCoord S V) (l5bField S V) b) = gBC b :=
    fun b => IsLocalization.lift_eq (R := l5bBaseCoord S V)
      (M := nonZeroDivisors (l5bBaseCoord S V))
      (S := l5bField S V) (P := FractionRing C) (g := gBC) hgBC_units b
  let varMap : Fin S.D → FractionRing C :=
    fun c => algebraMap C (FractionRing C)
      (Ideal.Quotient.mk IW (MvPolynomial.X (S.iY c)))
  let ψ : MvPolynomial (Fin S.D) (l5bField S V) →+* FractionRing C :=
    MvPolynomial.eval₂Hom coeffMap varMap
  have hψ_toK : ∀ P : P,
      ψ (l5bToK S V P) =
        algebraMap C (FractionRing C) (Ideal.Quotient.mk IW P) := by
    intro P
    suffices h : ψ.comp (l5bToK S V).toRingHom =
        (algebraMap C (FractionRing C)).comp (Ideal.Quotient.mk IW) by
      exact RingHom.congr_fun h P
    apply MvPolynomial.ringHom_ext
    · intro a
      have hbase_const : (l5bToK S V) (MvPolynomial.C a) =
          MvPolynomial.C (algebraMap 𝔽 (l5bField S V) a) := by
        change (l5a1e_toK S V) (MvPolynomial.C a) = _
        rw [MvPolynomial.C_eq_algebraMap, MvPolynomial.C_eq_algebraMap]
        exact (l5a1e_toK S V).commutes a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hbase_const]
      simp only [ψ, MvPolynomial.eval₂Hom_C]
      rw [IsScalarTower.algebraMap_apply 𝔽 (l5bBaseCoord S V) (l5bField S V)]
      rw [hcoeffMap_alg]
      simp only [gBC, RingHom.comp_apply]
      change algebraMap C (FractionRing C)
        (BtoC (algebraMap 𝔽 (l5bBaseCoord S V) a)) = _
      have halg : (algebraMap 𝔽 (l5a1e_A S V) a) =
          Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a) := by
        change (algebraMap 𝔽 (l5a1e_A S V) a) =
          Ideal.Quotient.mk (vanishingIdeal 𝔽 V)
            ((algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽)) a)
        rw [Ideal.Quotient.mk_algebraMap]
      have hconst : BtoC (algebraMap 𝔽 (l5bBaseCoord S V) a) =
          Ideal.Quotient.mk IW (MvPolynomial.C a) := by
        rw [show (algebraMap 𝔽 (l5bBaseCoord S V) a) =
            (MvPolynomial.C (algebraMap 𝔽 (l5a1e_A S V) a) :
              MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)) by
          rw [IsScalarTower.algebraMap_apply 𝔽 (l5a1e_A S V)
            (MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V))]
          rw [MvPolynomial.algebraMap_eq (l5a1e_A S V) (Fin (S.h + 1))]]
        simp only [BtoC, MvPolynomial.eval₂Hom_C]
        change AtoC (algebraMap 𝔽 (l5a1e_A S V) a) = _
        rw [halg]
        change Ideal.Quotient.lift (vanishingIdeal 𝔽 V) xEmbed hIV_le'
          (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a)) = _
        rw [Ideal.Quotient.lift_mk]
        change Ideal.Quotient.mk IW
          (MvPolynomial.rename (fun i : Fin S.m => S.ix i)
            (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C]
      rw [hconst]
    · intro i
      refine Fin.addCases (fun b => ?_) (fun c => ?_) i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change ψ ((l5a1e_toK S V) (MvPolynomial.X (Fin.castAdd S.D b))) = _
        rw [l5a1e_toK_X_base]
        simp only [ψ, MvPolynomial.eval₂Hom_C]
        change coeffMap (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
          (l5a1e_baseMap S V (MvPolynomial.X b))) =
          algebraMap C (FractionRing C)
            (Ideal.Quotient.mk IW (MvPolynomial.X (Fin.castAdd S.D b)))
        have hc2 := hcoeffMap_alg (l5a1e_baseMap S V (MvPolynomial.X b))
        rw [show coeffMap (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
              (l5a1e_baseMap S V (MvPolynomial.X b))) =
            gBC (l5a1e_baseMap S V (MvPolynomial.X b)) from hc2]
        change algebraMap C (FractionRing C)
            (BtoC (l5a1e_baseMap S V (MvPolynomial.X b))) = _
        have hbm := RingHom.congr_fun hBtoC_baseMap (MvPolynomial.X b)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hbm
        rw [hbm]
        simp [embBase]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change ψ ((l5a1e_toK S V) (MvPolynomial.X (S.iY c))) = _
        rw [l5a1e_toK_X_Y]
        simp [ψ, varMap, MvPolynomial.eval₂Hom_X]
        rfl
  let PY := MvPolynomial (Fin S.D) (l5bField S V)
  let J : Ideal PY :=
    Ideal.span (Set.range fun i => l5bToK S V (E i))
  have hR_eq : l5bGen S V E = MvPolynomial.zeroLocus (l5bOmega S V) J := by
    ext x
    rw [l5b_gen_mem_iff S V E x]
    dsimp only [J]
    rw [MvPolynomial.zeroLocus_span]
    constructor
    · intro hx f hf
      rcases hf with ⟨i, rfl⟩
      rw [← MvPolynomial.aeval_map_algebraMap (A := l5bOmega S V) x
        (l5bToK S V (E i))]
      rw [MvPolynomial.aeval_eq_eval]
      change MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (E i))) = 0
      rw [l5b_eval_toK S V (E i) x]
      exact hx i
    · intro hx i
      have hi := hx (l5bToK S V (E i)) ⟨i, rfl⟩
      rw [← MvPolynomial.aeval_map_algebraMap (A := l5bOmega S V) x
        (l5bToK S V (E i))] at hi
      rw [MvPolynomial.aeval_eq_eval] at hi
      change MvPolynomial.eval x (l5bToOmega S V (l5bToK S V (E i))) = 0 at hi
      rwa [l5b_eval_toK S V (E i) x] at hi
  have hdimR : Var.dim (l5bGen S V E) = ringKrullDim (PY ⧸ J) := by
    rw [hR_eq]
    exact l5b_dim_zeroLocus_eq_ringKrullDim (F := l5bField S V)
      (K := l5bOmega S V) (m := S.D) J
  have hJ_le_ker : J ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ψ (l5bToK S V (E i)) = 0
    rw [hψ_toK (E i)]
    rw [show Ideal.Quotient.mk IW (E i) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (hEvan i), map_zero]
  have hker_le_rad : RingHom.ker ψ ≤ J.radical := by
    intro q hq
    rw [RingHom.mem_ker] at hq
    let T : Finset (l5bField S V) := q.support.image (fun ν => q.coeff ν)
    obtain ⟨bden, hbden⟩ :=
      IsLocalization.exist_integer_multiples_of_finset
        (M := nonZeroDivisors (l5bBaseCoord S V))
        (S := l5bField S V) T
    have hbden_ne : (bden : l5bBaseCoord S V) ≠ 0 := by
      intro h0
      have hmem := bden.2
      rw [mem_nonZeroDivisors_iff] at hmem
      exact one_ne_zero (hmem.2 1 (by simp [h0]))
    let num (ν : Fin S.D →₀ ℕ) (hν : ν ∈ q.support) : l5bBaseCoord S V :=
      Classical.choose (hbden (q.coeff ν)
        (Finset.mem_image.mpr ⟨ν, hν, rfl⟩))
    have hnum_spec : ∀ ν (hν : ν ∈ q.support),
        algebraMap (l5bBaseCoord S V) (l5bField S V) (num ν hν) =
          (bden : l5bBaseCoord S V) • q.coeff ν :=
      fun ν hν => Classical.choose_spec (hbden (q.coeff ν)
        (Finset.mem_image.mpr ⟨ν, hν, rfl⟩))
    let q0 : MvPolynomial (Fin S.D) (l5bBaseCoord S V) :=
      ∑ t ∈ q.support.attach, MvPolynomial.monomial t.1 (num t.1 t.2)
    have hq0_map : MvPolynomial.map
          (algebraMap (l5bBaseCoord S V) (l5bField S V)) q0 =
        MvPolynomial.C (algebraMap (l5bBaseCoord S V) (l5bField S V)
          (bden : l5bBaseCoord S V)) * q := by
      apply MvPolynomial.ext
      intro ν
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      by_cases hν : ν ∈ q.support
      · have hcoeff_q0 : q0.coeff ν = num ν hν := by
          dsimp [q0]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single ⟨ν, hν⟩]
          · simp
          · intro b _ hne
            have hbn : b.1 ≠ ν := fun h => hne (Subtype.ext h)
            simp [hbn]
          · intro hnot; exact absurd (Finset.mem_attach _ ⟨ν, hν⟩) hnot
        rw [hcoeff_q0, hnum_spec ν hν]
        simp [Algebra.smul_def]
      · have hν0 : q.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp hν
        have hcoeff_q0 : q0.coeff ν = 0 := by
          dsimp [q0]
          rw [MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbn : b.1 ≠ ν := fun h => hν (h ▸ b.2)
          simp [hbn]
        simp [hcoeff_q0, hν0]
    obtain ⟨P0, hP0⟩ := l5a1e_toB_surjective S V q0
    have hP0_toK : l5bToK S V P0 =
        MvPolynomial.C (algebraMap (l5bBaseCoord S V) (l5bField S V)
          (bden : l5bBaseCoord S V)) * q := by
      change l5a1e_toK S V P0 = _
      rw [l5a1e_toK_eq_map_toB S V P0, hP0]
      exact hq0_map
    have hψP : ψ (l5bToK S V P0) = 0 := by
      rw [hP0_toK, map_mul, hq, mul_zero]
    have hψP' : algebraMap C (FractionRing C) (Ideal.Quotient.mk IW P0) = 0 := by
      rw [← hψ_toK P0, hψP]
    have hP0IW : P0 ∈ IW := by
      have : Ideal.Quotient.mk IW P0 = 0 :=
        (IsFractionRing.injective C (FractionRing C))
          (by simpa using hψP')
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hP0rad : P0 ∈ Q.radical := by
      rw [hIWrad] at hP0IW
      exact hP0IW
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hP0rad
    have hQmap_le : Q.map (l5bToK S V).toRingHom ≤ J := by
      rw [show Q = Ideal.span (Set.range E) from rfl, Ideal.map_span]
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    have hpow_mem : l5bToK S V (P0 ^ n) ∈ J := by
      have hmap := hQmap_le (Ideal.mem_map_of_mem (l5bToK S V).toRingHom hn)
      simpa using hmap
    have hpow_eq : l5bToK S V (P0 ^ n) =
        (MvPolynomial.C (algebraMap (l5bBaseCoord S V) (l5bField S V)
          (bden : l5bBaseCoord S V)) ^ n) * q ^ n := by
      rw [map_pow, hP0_toK, mul_pow]
    rw [hpow_eq] at hpow_mem
    have hbK_ne : algebraMap (l5bBaseCoord S V) (l5bField S V)
        (bden : l5bBaseCoord S V) ≠ 0 := by
      intro h0
      apply hbden_ne
      exact (IsFractionRing.injective (l5bBaseCoord S V) (l5bField S V))
        (h0.trans (map_zero (algebraMap (l5bBaseCoord S V)
          (l5bField S V))).symm)
    have hcancel : q ^ n =
        (MvPolynomial.C ((algebraMap (l5bBaseCoord S V) (l5bField S V)
          (bden : l5bBaseCoord S V))⁻¹) ^ n) *
        ((MvPolynomial.C (algebraMap (l5bBaseCoord S V) (l5bField S V)
          (bden : l5bBaseCoord S V)) ^ n) * q ^ n) := by
      rw [← mul_assoc, ← mul_pow, ← map_mul, inv_mul_cancel₀ hbK_ne, map_one,
        one_pow, one_mul]
    apply Ideal.mem_radical_iff.mpr
    refine ⟨n, ?_⟩
    rw [hcancel]
    exact J.mul_mem_left _ hpow_mem
  have hker_eq : RingHom.ker ψ = J.radical := by
    apply le_antisymm hker_le_rad
    exact (RingHom.ker_isPrime ψ).radical_le_iff.mpr hJ_le_ker
  have hquot_rad : ringKrullDim (PY ⧸ J.radical) = ringKrullDim (PY ⧸ J) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
  have hquot_ker : ringKrullDim (PY ⧸ RingHom.ker ψ) = ringKrullDim ψ.range := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange ψ)]
  have hdim_eq_range : ringKrullDim (PY ⧸ J) = ringKrullDim ψ.range := by
    rw [← hquot_rad, ← hker_eq, hquot_ker]
  let coeffRange : l5bField S V →+* ψ.range :=
    coeffMap.codRestrict ψ.range (fun a =>
      ⟨MvPolynomial.C a, by
        simp [ψ, MvPolynomial.eval₂Hom_C]⟩)
  letI : Algebra (l5bField S V) ψ.range := coeffRange.toAlgebra
  haveI : IsDomain ψ.range :=
    Function.Injective.isDomain (Subring.subtype ψ.range)
      (fun a b h => Subtype.ext h)
  let ψrAlg : PY →ₐ[l5bField S V] ψ.range :=
    { toRingHom := ψ.rangeRestrict
      commutes' := by
        intro a
        apply Subtype.ext
        change ψ (algebraMap (l5bField S V) PY a) = coeffMap a
        rw [show algebraMap (l5bField S V) PY a = MvPolynomial.C a from rfl]
        simp [ψ, MvPolynomial.eval₂Hom_C] }
  have hψr_surj : Function.Surjective ψrAlg := by
    intro y
    obtain ⟨p, hp⟩ := y.2
    exact ⟨p, Subtype.ext hp⟩
  haveI hFinT : Algebra.FiniteType (l5bField S V) ψ.range :=
    Algebra.FiniteType.of_surjective ψrAlg hψr_surj
  letI : Algebra ψ.range (FractionRing C) :=
    (Subring.subtype ψ.range).toAlgebra
  have hC_in_range : ∀ c : C, ∃ t : ψ.range,
      (t : FractionRing C) = algebraMap C (FractionRing C) c := by
    intro c
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨⟨ψ (l5bToK S V P), ⟨l5bToK S V P, rfl⟩⟩, ?_⟩
    simpa using hψ_toK P
  haveI : IsFractionRing ψ.range (FractionRing C) := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · intro y
      rw [isUnit_iff_ne_zero]
      change (y : FractionRing C) ≠ 0
      intro h0
      have hy0 : (y : ψ.range) = 0 := by
        apply Subtype.ext
        simpa using h0
      exact nonZeroDivisors.ne_zero y.2 hy0
    · intro z
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective C z
      obtain ⟨a', ha'⟩ := hC_in_range a
      obtain ⟨b', hb'⟩ := hC_in_range b
      have hbK_ne : algebraMap C (FractionRing C) b ≠ 0 := by
        intro h0
        exact nonZeroDivisors.ne_zero hb
          ((IsFractionRing.injective C (FractionRing C))
            (h0.trans (map_zero (algebraMap C (FractionRing C))).symm))
      have hb'_ne : (b' : FractionRing C) ≠ 0 := by
        rw [hb']
        exact hbK_ne
      have hb'_mem : b' ∈ nonZeroDivisors ψ.range := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        apply hb'_ne
        rw [h0]
        rfl
      refine ⟨(a', ⟨b', hb'_mem⟩), ?_⟩
      change z * (b' : FractionRing C) = (a' : FractionRing C)
      rw [hb', ha', ← hab, div_mul_cancel₀ _ hbK_ne]
    · intro x y hxy
      have hval : (x : FractionRing C) = (y : FractionRing C) := hxy
      have hxy' : x = y := Subtype.ext hval
      exact ⟨1, by simp [hxy']⟩
  letI : Algebra (l5bField S V) (FractionRing C) := coeffMap.toAlgebra
  have hcoeffMap_algF : ∀ a : 𝔽,
      coeffMap (algebraMap 𝔽 (l5bField S V) a) =
        algebraMap 𝔽 (FractionRing C) a := by
    intro a
    rw [IsScalarTower.algebraMap_apply 𝔽 (l5bBaseCoord S V) (l5bField S V)]
    rw [hcoeffMap_alg]
    simp only [gBC, RingHom.comp_apply]
    change algebraMap C (FractionRing C)
      (BtoC (algebraMap 𝔽 (l5bBaseCoord S V) a)) =
        algebraMap 𝔽 (FractionRing C) a
    have halg : (algebraMap 𝔽 (l5a1e_A S V) a) =
        Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a) := by
      change (algebraMap 𝔽 (l5a1e_A S V) a) =
        Ideal.Quotient.mk (vanishingIdeal 𝔽 V)
          ((algebraMap 𝔽 (MvPolynomial (Fin S.m) 𝔽)) a)
      rw [Ideal.Quotient.mk_algebraMap]
    have hconst : BtoC (algebraMap 𝔽 (l5bBaseCoord S V) a) =
        Ideal.Quotient.mk IW (MvPolynomial.C a) := by
      rw [show (algebraMap 𝔽 (l5bBaseCoord S V) a) =
          (MvPolynomial.C (algebraMap 𝔽 (l5a1e_A S V) a) :
            MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)) by
        rw [IsScalarTower.algebraMap_apply 𝔽 (l5a1e_A S V)
          (MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V))]
        rw [MvPolynomial.algebraMap_eq (l5a1e_A S V) (Fin (S.h + 1))]]
      simp only [BtoC, MvPolynomial.eval₂Hom_C]
      change AtoC (algebraMap 𝔽 (l5a1e_A S V) a) = _
      rw [halg]
      change Ideal.Quotient.lift (vanishingIdeal 𝔽 V) xEmbed hIV_le'
        (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C a)) = _
      rw [Ideal.Quotient.lift_mk]
      change Ideal.Quotient.mk IW
        (MvPolynomial.rename (fun i : Fin S.m => S.ix i)
          (MvPolynomial.C a)) = _
      rw [MvPolynomial.rename_C]
    rw [hconst]
    rw [show Ideal.Quotient.mk IW (MvPolynomial.C a) = algebraMap 𝔽 C a by
      rw [MvPolynomial.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap]]
    rw [← IsScalarTower.algebraMap_apply 𝔽 C (FractionRing C) a]
  have hscKT : IsScalarTower (l5bField S V) ψ.range (FractionRing C) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change coeffMap a = (coeffRange a : FractionRing C)
    rfl
  have hdim_range_trdeg : ringKrullDim ψ.range =
      ((Algebra.trdeg (l5bField S V) (FractionRing C)).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing (l5bField S V)
      ψ.range (FractionRing C)
  have hscFK : IsScalarTower 𝔽 (l5bField S V) (FractionRing C) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap 𝔽 (FractionRing C) a =
      coeffMap (algebraMap 𝔽 (l5bField S V) a)
    exact (hcoeffMap_algF a).symm
  have hzeroV : MvPolynomial.zeroLocus M (vanishingIdeal 𝔽 V) = V := by
    obtain ⟨J0, hJ0⟩ := hV.1
    have hJ0le : J0 ≤ vanishingIdeal 𝔽 V := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [hJ0] at hx
      exact (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
    apply Set.Subset.antisymm
    · intro x hx
      rw [hJ0]
      exact MvPolynomial.zeroLocus_anti_mono hJ0le hx
    · intro x hx
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hx
  have hzeroW : MvPolynomial.zeroLocus M IW = W := by
    obtain ⟨J0, hJ0⟩ := hW.1
    have hJ0le : J0 ≤ IW := by
      intro f hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      rw [hJ0] at hw
      exact (MvPolynomial.mem_zeroLocus_iff.mp hw) f hf
    apply Set.Subset.antisymm
    · intro w hw
      rw [hJ0]
      exact MvPolynomial.zeroLocus_anti_mono hJ0le hw
    · intro w hw
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) w hw
  have hdimA : ringKrullDim (l5a1e_A S V) = Var.dim V := by
    have h := l5b_dim_zeroLocus_eq_ringKrullDim (F := 𝔽) (K := M) (m := S.m)
      (I := vanishingIdeal 𝔽 V)
    rw [hzeroV] at h
    exact h.symm
  haveI : IsNoetherianRing (l5a1e_A S V) := inferInstance
  have hdimB : ringKrullDim (l5bBaseCoord S V) =
      Var.dim V + ((S.h + 1 : ℕ) : WithBot ℕ∞) := by
    have hBkw := MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
      (R := l5a1e_A S V) (ι := Fin (S.h + 1))
    change ringKrullDim (MvPolynomial (Fin (S.h + 1)) (l5a1e_A S V)) = _
    rw [hBkw, hdimA, Nat.card_fin]
  have hdimC : ringKrullDim C = Var.dim W := by
    have h := l5b_dim_zeroLocus_eq_ringKrullDim (F := 𝔽) (K := M) (m := S.NN)
      (I := IW)
    rw [hzeroW] at h
    exact h.symm
  haveI : Algebra.FiniteType 𝔽 C := inferInstance
  have hdimC_trdeg : ringKrullDim C =
      ((Algebra.trdeg 𝔽 (FractionRing C)).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing 𝔽 C (FractionRing C)
  haveI : Algebra.FiniteType 𝔽 (l5bBaseCoord S V) := inferInstance
  have hdimB_trdeg : ringKrullDim (l5bBaseCoord S V) =
      ((Algebra.trdeg 𝔽 (l5bField S V)).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing 𝔽
      (l5bBaseCoord S V) (l5bField S V)
  haveI hFinTrdegC : FinTrdeg 𝔽 (FractionRing C) := inferInstance
  have hc_lt : Algebra.trdeg 𝔽 (FractionRing C) < Cardinal.aleph0 :=
    trdeg_lt_aleph0 𝔽 (FractionRing C)
  have htower := trdeg_add_eq 𝔽 (l5bField S V) (A := FractionRing C)
  have hsum_lt : Algebra.trdeg 𝔽 (l5bField S V) +
      Algebra.trdeg (l5bField S V) (FractionRing C) < Cardinal.aleph0 := by
    rw [htower]
    exact hc_lt
  obtain ⟨hbk_lt, hd_lt⟩ := Cardinal.add_lt_aleph0_iff.mp hsum_lt
  have htoNat_add := Cardinal.toNat_add hbk_lt hd_lt
  have hcoeh : ((S.h + 1 + μ : ℕ) : WithBot ℕ∞) =
      ((S.h + 1 : ℕ) : WithBot ℕ∞) + (μ : WithBot ℕ∞) := by
    rw [Nat.cast_add]
  have hWd : Var.dim W =
      (Var.dim V + ((S.h + 1 : ℕ) : WithBot ℕ∞)) + (μ : WithBot ℕ∞) := by
    rw [hdim, hcoeh, add_assoc]
  have h_eq_with :
      ((Algebra.trdeg 𝔽 (FractionRing C)).toNat : WithBot ℕ∞) =
        ((Algebra.trdeg 𝔽 (l5bField S V)).toNat : WithBot ℕ∞) + (μ : WithBot ℕ∞) := by
    calc ((Algebra.trdeg 𝔽 (FractionRing C)).toNat : WithBot ℕ∞)
        = ringKrullDim C := hdimC_trdeg.symm
      _ = Var.dim W := hdimC
      _ = (Var.dim V + ((S.h + 1 : ℕ) : WithBot ℕ∞)) + (μ : WithBot ℕ∞) := hWd
      _ = ringKrullDim (l5bBaseCoord S V) + (μ : WithBot ℕ∞) := by rw [hdimB]
      _ = ((Algebra.trdeg 𝔽 (l5bField S V)).toNat : WithBot ℕ∞) +
            (μ : WithBot ℕ∞) := by rw [hdimB_trdeg]
  have h_eq_with' :
      ((Algebra.trdeg 𝔽 (FractionRing C)).toNat : WithBot ℕ∞) =
        ((((Algebra.trdeg 𝔽 (l5bField S V)).toNat + μ) : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add] using h_eq_with
  have hc_nat : (Algebra.trdeg 𝔽 (FractionRing C)).toNat =
      (Algebra.trdeg 𝔽 (l5bField S V)).toNat + μ := by
    exact_mod_cast h_eq_with'
  have hc_add : (Algebra.trdeg 𝔽 (FractionRing C)).toNat =
      (Algebra.trdeg 𝔽 (l5bField S V)).toNat +
        (Algebra.trdeg (l5bField S V) (FractionRing C)).toNat := by
    calc (Algebra.trdeg 𝔽 (FractionRing C)).toNat
        = (Algebra.trdeg 𝔽 (l5bField S V) +
            Algebra.trdeg (l5bField S V) (FractionRing C)).toNat := by rw [htower]
      _ = _ := htoNat_add
  have hd_nat : (Algebra.trdeg (l5bField S V) (FractionRing C)).toNat = μ := by
    omega
  calc Var.dim (l5bGen S V E) = ringKrullDim ψ.range := hdimR.trans hdim_eq_range
    _ = ((Algebra.trdeg (l5bField S V) (FractionRing C)).toNat : WithBot ℕ∞) :=
      hdim_range_trdeg
    _ = (μ : WithBot ℕ∞) := by rw [hd_nat]

section l5a3gExt

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- L5-b1a helper (generic localisation step): for a domain `R` and a field of fractions `K`
(`IsFractionRing R K`), a prime `Q ⊆ R[σ]` disjoint from the nonzero constants of `R` extends to a
prime of `K[σ]`. Proof: `MvPolynomial.isLocalization` identifies `K[σ]` as the localisation of
`R[σ]` at the image of `nonZeroDivisors R`, and `IsLocalization.isPrime_of_isPrime_disjoint`
applies. -/
private lemma l5a3g_ext_prime {R σ K : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [Algebra R K] [IsFractionRing R K]
    (Q : Ideal (MvPolynomial σ R)) (hQp : Q.IsPrime)
    (hd : ∀ r : R, r ≠ 0 → MvPolynomial.C r ∉ Q) :
    (Ideal.map (algebraMap (MvPolynomial σ R) (MvPolynomial σ K)) Q).IsPrime := by
  have : IsLocalization ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ K) :=
    MvPolynomial.isLocalization (σ := σ) (nonZeroDivisors R) K
  refine IsLocalization.isPrime_of_isPrime_disjoint
    ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
    (MvPolynomial σ K) Q hQp ?_
  rw [Set.disjoint_left]
  rintro x hx hxQ
  obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hx
  exact hd r (mem_nonZeroDivisors_iff_ne_zero.mp hr) hxQ

/-- L5-b1a helper: the generic form of `l5a3_loc_prime` for an arbitrary domain `B` (no instance
on `l5bBaseCoord` is involved, which avoids the duplicate `Ring` path `l5a3RingB`). A prime
`Q ⊆ B[σ]` disjoint from the nonzero constants of `B` extends to a prime of `(Frac B)[σ]`. -/
lemma l5a3_loc_prime_gen {B σ : Type*} [CommRing B] [IsDomain B]
    (Q : Ideal (MvPolynomial σ B)) (hQ : Q.IsPrime)
    (hd : Disjoint (((nonZeroDivisors B).map (MvPolynomial.C (σ := σ)) : Submonoid _) :
        Set (MvPolynomial σ B)) (Q : Set (MvPolynomial σ B))) :
    (Ideal.map (algebraMap (MvPolynomial σ B) (MvPolynomial σ (FractionRing B))) Q).IsPrime := by
  refine l5a3g_ext_prime Q hQ ?_
  intro r hr hrQ
  exact Set.disjoint_left.mp hd
    (Submonoid.mem_map.mpr ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr, rfl⟩) hrQ

/-- L5-b1a helper: `l5a3_loc_prime` at the concrete base ring `l5bBaseCoord S V`. It is stated
before the local `Ring` instance `l5a3RingB` is declared, so its instance paths are the `CommRing`
ones used by the generic lemma `l5a3_loc_prime_gen`. -/
lemma l5a3_loc_prime_conc (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (Q : Ideal (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))
    (hQ : Q.IsPrime)
    (hd : Disjoint (((nonZeroDivisors (l5bBaseCoord S V)).map
        (MvPolynomial.C (σ := Fin S.D)) : Submonoid _) : Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))
      (Q : Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))) :
    (Ideal.map (algebraMap (MvPolynomial (Fin S.D) (l5bBaseCoord S V))
      (MvPolynomial (Fin S.D) (l5bField S V))) Q).IsPrime :=
  l5a3_loc_prime_gen (B := l5bBaseCoord S V) (σ := Fin S.D) Q hQ hd

end l5a3gExt

section l5a3Section

/-- Ring structure on the base coordinate ring (a global instance, `VerticalL6` uses it): the
nested polynomial ring `B[Y]` needs it for instance search (`l5b1a_generic_prime`). -/
noncomputable instance l5a3RingB (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Ring (l5bBaseCoord S V) := inferInstance

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Base-valued specialisation `F[x,t,z] → B₀[Y]` (local helper for `l5b1a_generic_prime`):
the `x, t` variables go to the base coordinates and the `z` variables to the `Y`-variables. -/
noncomputable def l5a3Phi0 (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.D) (l5bBaseCoord S V) :=
  MvPolynomial.aeval fun k : Fin S.NN =>
    if h : (k : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X ⟨k, h⟩))
    else
      (MvPolynomial.X ⟨k - (S.m + (S.h + 1)), by
        have hk : (k : ℕ) < S.m + (S.h + 1) + S.D := k.isLt
        omega⟩)

/-- `Φ₀` as a ring homomorphism (local helper). -/
noncomputable def l5a3Phi (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.D) (l5bBaseCoord S V) :=
  (l5a3Phi0 S V).toRingHom

/-- Evaluation of the base coordinate ring `𝔽[x]/I(V)` at a point `x ∈ V` (local helper). -/
private noncomputable def l5a3Ev (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (x : Fin S.m → M)
    (hx : x ∈ V) : l5a1e_A S V →+* M :=
  (Ideal.Quotient.liftₐ (vanishingIdeal 𝔽 V) (MvPolynomial.aeval x)
    (fun a ha => MvPolynomial.mem_vanishingIdeal_iff.1 ha x hx)).toRingHom

/-- Evaluation of the base coefficients and the `Y`-variables (local helper). -/
private noncomputable def l5a3Psi (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (x : Fin S.m → M) (hx : x ∈ V) (tz : Fin (S.h + 1) → M) (zY : Fin S.D → M) :
    MvPolynomial (Fin S.D) (l5bBaseCoord S V) →+* M :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.eval tz).comp (MvPolynomial.map (l5a3Ev S V x hx))) zY

/-- In any `𝔽`-algebra `K`, the constant `algebraMap 𝔽 K[σ] a` is the constant polynomial. -/
private lemma l5a3_alg_C {K : Type*} [CommRing K] [Algebra 𝔽 K] (σ : Type*) (a : 𝔽) :
    algebraMap 𝔽 (MvPolynomial σ K) a = MvPolynomial.C (algebraMap 𝔽 K a) := rfl

private lemma l5a3Ev_algebraMap (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (x : Fin S.m → M)
    (hx : x ∈ V) (a : 𝔽) :
    l5a3Ev S V x hx (algebraMap 𝔽 (l5a1e_A S V) a) = algebraMap 𝔽 M a :=
  (Ideal.Quotient.liftₐ (vanishingIdeal 𝔽 V) (MvPolynomial.aeval x)
    (fun a ha => MvPolynomial.mem_vanishingIdeal_iff.1 ha x hx)).commutes a

private lemma l5a3Phi0_lo (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (k : Fin (S.m + (S.h + 1))) :
    l5a3Phi0 S V (MvPolynomial.X (Fin.castAdd S.D k)) =
      MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X k)) := by
  simp [l5a3Phi0]

private lemma l5a3Phi0_iY (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (j : Fin S.D) :
    l5a3Phi0 S V (MvPolynomial.X (S.iY j)) = MvPolynomial.X j := by
  have hnot : ¬ ((S.iY j : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp [FrobSystem.iY]
  simp only [l5a3Phi0, MvPolynomial.aeval_X]
  rw [dif_neg hnot]
  congr 1
  apply Fin.ext
  simp [FrobSystem.iY]

/-- Base-coordinate specialisation of the `x,t`-part: `baseMap ∘ castAdd`-compatibility. -/
private lemma l5a3_phi0_rename (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    l5a3Phi0 S V (MvPolynomial.rename (Fin.castAdd S.D) p) =
      MvPolynomial.C (l5a1e_baseMap S V p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [l5a3Phi0, l5a3_alg_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, l5a3Phi0_lo, MvPolynomial.C_mul]

/-- The base map on `𝔽[x]` pushed into `B₀` (local helper). -/
private lemma l5a3_base_lo (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (q : MvPolynomial (Fin S.m) 𝔽) :
    l5a1e_baseMap S V (MvPolynomial.rename (Fin.castAdd (S.h + 1)) q) =
      MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [l5a1e_baseMap, l5a3_alg_C] <;> rfl
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.rename_X, hp]
    simp [l5a1e_baseMap, MvPolynomial.C_mul]

/-- L5-b1a helper: the base map `F[x,t] → B₀` is surjective (`B₀ = 𝔽[V][t]` is generated by the
classes of the `x` variables and the `t` variables). -/
private lemma l5a3_baseMap_surj (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Function.Surjective (l5a1e_baseMap S V) := by
  intro y
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨MvPolynomial.rename (Fin.castAdd (S.h + 1)) q, l5a3_base_lo S V q⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, rfl⟩ := hg
    exact ⟨a + c, map_add _ _ _⟩
  | mul_X f j hf =>
    obtain ⟨a, rfl⟩ := hf
    refine ⟨a * MvPolynomial.X (Fin.natAdd S.m j), ?_⟩
    simp [map_mul, l5a1e_baseMap]

private lemma l5a3Ev_mk (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (x : Fin S.m → M)
    (hx : x ∈ V) (f : MvPolynomial (Fin S.m) 𝔽) :
    l5a3Ev S V x hx (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) f) = MvPolynomial.aeval x f :=
  rfl

/-- Evaluation identity: for `x ∈ V`, evaluating the base image of `p` at `tz` gives
`p(x, tz)` (local helper). -/
private lemma l5a3_eval_aux (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) (x : Fin S.m → M)
    (hx : x ∈ V) (tz : Fin (S.h + 1) → M) (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.eval tz (MvPolynomial.map (l5a3Ev S V x hx) (l5a1e_baseMap S V p)) =
      aeval (Fin.append x tz) p := by
  have hX : ∀ i : Fin (S.m + (S.h + 1)),
      MvPolynomial.eval tz (MvPolynomial.map (l5a3Ev S V x hx)
          (l5a1e_baseMap S V (MvPolynomial.X i : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)))
        = aeval (Fin.append x tz) (MvPolynomial.X i : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) := by
    intro i
    induction i using Fin.addCases with
    | left k => simp [l5a1e_baseMap, l5a3Ev_mk, Fin.append_left]
    | right j => simp [l5a1e_baseMap, Fin.append_right]
  induction p using MvPolynomial.induction_on with
  | C a => simp [l5a3_alg_C, l5a3Ev_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, hX]

/-- L5-b1a helper: a polynomial in `x, t` vanishing on `V × M^{h+1}` maps to zero in `B₀`. -/
private lemma l5a3_base_zero (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (hp : ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) p = 0) :
    l5a1e_baseMap S V p = 0 := by
  refine MvPolynomial.ext _ _ fun n => ?_
  suffices hcn : (l5a1e_baseMap S V p).coeff n = 0 by simpa using hcn
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((l5a1e_baseMap S V p).coeff n)
  rw [← hf, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  have hmap : MvPolynomial.map (l5a3Ev S V x hx) (l5a1e_baseMap S V p) = 0 := by
    apply MvPolynomial.funext
    intro tz
    rw [l5a3_eval_aux S V x hx tz p, hp x hx tz]
    simp
  have hc : (MvPolynomial.map (l5a3Ev S V x hx) (l5a1e_baseMap S V p)).coeff n = 0 := by
    rw [hmap]; simp
  rw [MvPolynomial.coeff_map, ← hf] at hc
  simpa [l5a3Ev_mk] using hc

/-- L5-b1a helper: `Φ₀` is surjective. -/
private lemma l5a3_phi0_surj (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Function.Surjective (l5a3Phi0 S V) := by
  intro y
  induction y using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨p, rfl⟩ := l5a3_baseMap_surj S V b
    exact ⟨MvPolynomial.rename (Fin.castAdd S.D) p, l5a3_phi0_rename S V p⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, rfl⟩ := hg
    exact ⟨a + c, map_add _ _ _⟩
  | mul_X f j hf =>
    obtain ⟨a, rfl⟩ := hf
    refine ⟨a * MvPolynomial.X (S.iY j), ?_⟩
    rw [map_mul, l5a3Phi0_iY]

/-- L5-b1a helper: if `Φ₀ g = 0` then `g` vanishes on `W` (evaluate the base coordinates at
`x(w) ∈ V`, `t(w)` and the `Y`-variables at `z(w)`; this uses `hsub`). -/
private lemma l5a3_phi0_ker (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (g : MvPolynomial (Fin S.NN) 𝔽) (hg : l5a3Phi0 S V g = 0) (w : Fin S.NN → M) (hw : w ∈ W) :
    aeval w g = 0 := by
  have hx : (fun i => w (S.ix i)) ∈ V := hsub w hw
  set x : Fin S.m → M := fun i => w (S.ix i) with hxd
  set tz : Fin (S.h + 1) → M := fun k => w (Fin.castAdd S.D (Fin.natAdd S.m k)) with htzd
  set zY : Fin S.D → M := fun j => w (S.iY j) with hzd
  have happ : ∀ k' : Fin (S.m + (S.h + 1)), Fin.append x tz k' = w (Fin.castAdd S.D k') := by
    intro k'
    induction k' using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right j => rw [Fin.append_right]
  have hkey : ∀ k : Fin S.NN, l5a3Psi S V x hx tz zY (l5a3Phi0 S V (MvPolynomial.X k)) = w k := by
    intro k
    induction k using Fin.addCases with
    | left k' =>
      rw [l5a3Phi0_lo]
      have h1 := l5a3_eval_aux S V x hx tz (MvPolynomial.X k')
      rw [MvPolynomial.aeval_X, happ] at h1
      simp only [l5a3Psi, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact h1
    | right j =>
      show l5a3Psi S V x hx tz zY (l5a3Phi0 S V (MvPolynomial.X (S.iY j))) = w (S.iY j)
      rw [l5a3Phi0_iY]
      simp [l5a3Psi, zY]
  have hall : ∀ q : MvPolynomial (Fin S.NN) 𝔽,
      l5a3Psi S V x hx tz zY (l5a3Phi0 S V q) = aeval w q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have hPhi : l5a3Phi0 S V (MvPolynomial.C a) =
          MvPolynomial.C (algebraMap 𝔽 (l5bBaseCoord S V) a) := by
        simp [l5a3Phi0, l5a3_alg_C]
      rw [MvPolynomial.aeval_C, hPhi, l5a3Psi, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        l5a3_alg_C, MvPolynomial.map_C, MvPolynomial.eval_C, l5a3Ev_algebraMap]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, hp, hkey k, MvPolynomial.aeval_X]
  have := hall g
  rw [hg, map_zero] at this
  exact this.symm

private lemma l5a3_ker_le (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)} {W : Set (Fin S.NN → M)}
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) :
    RingHom.ker (l5a3Phi S V) ≤ vanishingIdeal 𝔽 W := by
  intro g hg
  rw [RingHom.mem_ker] at hg
  exact MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => l5a3_phi0_ker S hsub g hg w hw

private lemma l5a3_phi_surj (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) :
    Function.Surjective (l5a3Phi S V) :=
  l5a3_phi0_surj S V

/-- `Φ₀ (I(W))` is prime (local helper). -/
lemma l5a3_Q_prime (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) :
    (Ideal.map (l5a3Phi S V) (vanishingIdeal 𝔽 W)).IsPrime := by
  haveI : (vanishingIdeal 𝔽 W).IsPrime := hW.2.2
  have hk : RingHom.ker (l5a3Phi S V) ≤ vanishingIdeal 𝔽 W := l5a3_ker_le S hsub
  exact Ideal.map_isPrime_of_surjective (l5a3_phi_surj S V) hk

/-- The image of `I(W)` misses the nonzero constants of `B₀` (local helper). -/
lemma l5a3_disj (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0) :
    Disjoint
      (((nonZeroDivisors (l5bBaseCoord S V)).map (MvPolynomial.C (σ := Fin S.D)) :
        Submonoid (MvPolynomial (Fin S.D) (l5bBaseCoord S V))) :
        Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))
      ((Ideal.map (l5a3Phi S V) (vanishingIdeal 𝔽 W) :
        Ideal (MvPolynomial (Fin S.D) (l5bBaseCoord S V))) :
        Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V))) := by
  rw [Set.disjoint_left]
  intro x hx hxQ
  obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.1 hx
  obtain ⟨g, hg, hgb⟩ := (Ideal.mem_map_iff_of_surjective _ (l5a3_phi_surj S V)).1 hxQ
  have hb0 : b = 0 := by
    obtain ⟨p, hp⟩ := l5a3_baseMap_surj S V b
    rw [← hp]
    have hbt : l5a3Phi S V (MvPolynomial.rename (Fin.castAdd S.D) p) =
        MvPolynomial.C (l5a1e_baseMap S V p) := l5a3_phi0_rename S V p
    have hdiff : l5a3Phi S V (g - MvPolynomial.rename (Fin.castAdd S.D) p) = 0 := by
      rw [map_sub, hgb, hbt, hp, sub_self]
    have hmemQ : g - MvPolynomial.rename (Fin.castAdd S.D) p ∈ vanishingIdeal 𝔽 W :=
      l5a3_ker_le S hsub (RingHom.mem_ker.2 hdiff)
    have hrename : MvPolynomial.rename (Fin.castAdd S.D) p ∈ vanishingIdeal 𝔽 W := by
      have := Ideal.sub_mem _ hg hmemQ
      rwa [sub_sub_cancel] at this
    have hvan := hdom p fun w hw => by
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hrename) w hw
      rwa [MvPolynomial.aeval_rename] at this
    exact l5a3_base_zero S V p hvan
  exact nonZeroDivisors.ne_zero hb hb0

/-- The coefficientwise map `B₀[Y] → F[Y]` agrees with `l5bToK` (local helper). -/
private lemma l5a3_toK_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (f : MvPolynomial (Fin S.NN) 𝔽) :
    l5bToK S V f = MvPolynomial.map (algebraMap (l5bBaseCoord S V) (l5bField S V))
      (l5a3Phi S V f) := by
  have hX : ∀ k : Fin S.NN, l5bToK S V (MvPolynomial.X k) =
      MvPolynomial.map (algebraMap (l5bBaseCoord S V) (l5bField S V))
        (l5a3Phi S V (MvPolynomial.X k)) := by
    intro k
    induction k using Fin.addCases with
    | left k' =>
      rw [show l5a3Phi S V (MvPolynomial.X (Fin.castAdd S.D k')) =
          MvPolynomial.C (l5a1e_baseMap S V (MvPolynomial.X k')) from l5a3Phi0_lo S V k',
        MvPolynomial.map_C]
      exact l5a1e_toK_X_base S V k'
    | right j =>
      show l5bToK S V (MvPolynomial.X (S.iY j)) = MvPolynomial.map _
        (l5a3Phi S V (MvPolynomial.X (S.iY j)))
      rw [show l5bToK S V (MvPolynomial.X (S.iY j)) = MvPolynomial.X j from
          l5a1e_toK_X_Y S V j, show l5a3Phi S V (MvPolynomial.X (S.iY j)) = MvPolynomial.X j from
          l5a3Phi0_iY S V j, MvPolynomial.map_X]
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [l5bToK, l5a1e_toK, l5a3Phi, l5a3Phi0, l5a3_alg_C]
    exact IsScalarTower.algebraMap_apply 𝔽 (l5bBaseCoord S V) (l5bField S V) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, hX k]

section l5a3Alg

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- L5-b1a helper: a prime `Q ⊆ B[Y]` disjoint from the nonzero constants of `B` extends to a
prime of `F[Y] = (Frac B)[Y]` under the algebra map. Proof: `l5a3_loc_prime_conc`, which is stated
before the `Ring` instance `l5a3RingB` exists, avoiding the duplicate ring path. -/
lemma l5a3_loc_prime (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] (Q : Ideal (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))
    (hQ : Q.IsPrime)
    (hd : Disjoint (((nonZeroDivisors (l5bBaseCoord S V)).map
        (MvPolynomial.C (σ := Fin S.D)) : Submonoid _) : Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))
      (Q : Set (MvPolynomial (Fin S.D) (l5bBaseCoord S V)))) :
    (Ideal.map (algebraMap (MvPolynomial (Fin S.D) (l5bBaseCoord S V))
      (MvPolynomial (Fin S.D) (l5bField S V))) Q).IsPrime := by
  exact l5a3_loc_prime_conc S V Q hQ hd

/-- The algebra map `B₀[Y] → F[Y]` agrees with coefficientwise `map`. -/
private lemma l5a3_algebraMap_eq (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)] :
    algebraMap (MvPolynomial (Fin S.D) (l5bBaseCoord S V))
        (MvPolynomial (Fin S.D) (l5bField S V)) =
      MvPolynomial.map (algebraMap (l5bBaseCoord S V) (l5bField S V)) := by
  ext p <;> simp

/-- L5-b1a helper (generic prime). The ideal `J ⊆ F[Y]` generated by the images of `E` has a
prime `P` with `J ≤ P ≤ √J`, where `F = 𝔽(V)(t,z)` is the generic base field. Proof: the
image `Q̄` of `I(W)` under `Φ₀ : 𝔽[x,t,z] ↠ B₀[Y]` is prime (`l5a3_Q_prime`), disjoint from the
nonzero constants of `B₀` (`l5a3_disj`), and `P = Q̄ · F[Y]` is prime by localisation. `J ≤ P`
since `E ∈ I(W)`, and `P ≤ √J` since `I(W) = √(E)` by the Nullstellensatz (`hWzero`). -/
theorem l5b1a_generic_prime (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} [IsDomain (l5bBaseCoord S V)]
    (hV : Var.IsIrredOver 𝔽 M V) (hW : Var.IsIrredOver 𝔽 M W)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0)
    {μ H : ℕ}
    (hdim : Var.dim W = Var.dim V + ((S.h + 1 + μ : ℕ) : WithBot ℕ∞))
    (hH : Var.deg W ≤ H) {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    (hEvan : ∀ i, E i ∈ vanishingIdeal 𝔽 W)
    (hEdeg : ∀ i, (E i).totalDegree ≤ H)
    (hWzero : W = MvPolynomial.zeroLocus M (Ideal.span (Set.range E))) :
    ∃ P : Ideal (MvPolynomial (Fin S.D) (l5bField S V)), P.IsPrime ∧
      Ideal.span (Set.range fun i => l5bToK S V (E i)) ≤ P ∧
      P ≤ (Ideal.span (Set.range fun i => l5bToK S V (E i))).radical := by
  classical
  have hdisj := l5a3_disj S hsub hdom
  have hQ := l5a3_Q_prime S hW hsub
  have hPprime : (Ideal.map (MvPolynomial.map (algebraMap (l5bBaseCoord S V) (l5bField S V)))
      (Ideal.map (l5a3Phi S V) (vanishingIdeal 𝔽 W))).IsPrime := by
    rw [← l5a3_algebraMap_eq S V]
    exact l5a3_loc_prime S V _ hQ hdisj
  have hrad : vanishingIdeal 𝔽 W = (Ideal.span (Set.range E)).radical := by
    rw [hWzero, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  have hφ : ∀ f ∈ Ideal.span (Set.range E),
      l5bToK S V f ∈ Ideal.span (Set.range fun i => l5bToK S V (E i)) := by
    intro f hf
    have hle : Ideal.span (Set.range E) ≤
        (Ideal.span (Set.range fun i => l5bToK S V (E i))).comap
          (l5bToK S V : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.D) (l5bField S V)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    exact hle hf
  refine ⟨_, hPprime, ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show l5bToK S V (E i) ∈ _
    rw [l5a3_toK_eq S V]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hEvan i))
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_comap, ← l5a3_toK_eq S V g]
    rw [hrad] at hg
    obtain ⟨n, hn⟩ := hg
    have h1 := hφ _ hn
    rw [map_pow] at h1
    exact ⟨n, h1⟩

end l5a3Alg

end l5a3Section

section l5a4Section

/-- Coefficientwise extension of scalars `K[σ] → L[σ]`, as an algebra structure (local helper for
`l5a4_tensorEquiv`). -/
noncomputable def l5a4PolyAlg (K L σ : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra (MvPolynomial σ K) (MvPolynomial σ L) :=
  (MvPolynomial.map (algebraMap K L) : MvPolynomial σ K →+* MvPolynomial σ L).toAlgebra

attribute [local instance] l5a4PolyAlg

/-- The `K`-algebra map `K[σ] ⊗ L → L[σ]`, `p ⊗ a ↦ p · a` (local helper). -/
noncomputable def l5a4TensorLift (K L σ : Type*) [Field K] [Field L] [Algebra K L] :
    MvPolynomial σ K ⊗[K] L →ₐ[K] MvPolynomial σ L :=
  Algebra.TensorProduct.lift (MvPolynomial.mapAlgHom (Algebra.ofId K L))
    (IsScalarTower.toAlgHom K L (MvPolynomial σ L)) (fun _ _ => Commute.all _ _)

lemma l5a4TensorLift_tmul (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (p : MvPolynomial σ K) (a : L) :
    l5a4TensorLift K L σ (p ⊗ₜ a) = MvPolynomial.map (algebraMap K L) p * MvPolynomial.C a := by
  simp [l5a4TensorLift, Algebra.TensorProduct.lift_tmul]

/-- `K[σ] ⊗ L → L[σ]` as a linear map over `K[σ]` (local helper). -/
noncomputable def l5a4TensorLinear (K L σ : Type*) [Field K] [Field L] [Algebra K L] :
    MvPolynomial σ K ⊗[K] L →ₗ[MvPolynomial σ K] MvPolynomial σ L where
  toFun := l5a4TensorLift K L σ
  map_add' x y := map_add _ x y
  map_smul' q x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p a =>
      show l5a4TensorLift K L σ (q • (p ⊗ₜ a)) = q • l5a4TensorLift K L σ (p ⊗ₜ a)
      rw [TensorProduct.smul_tmul', l5a4TensorLift_tmul, l5a4TensorLift_tmul, smul_eq_mul, map_mul,
        Algebra.smul_def]
      show _ = MvPolynomial.map (algebraMap K L) q * _
      ring
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

lemma l5a4TensorLinear_eq (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (x : MvPolynomial σ K ⊗[K] L) :
    l5a4TensorLinear K L σ x =
      MvPolynomial.algebraTensorAlgEquiv K L (TensorProduct.comm K _ _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p a =>
    simp [l5a4TensorLinear, l5a4TensorLift_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul,
      smul_eq_C_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `K[σ] ⊗ L ≃ L[σ]` as `K[σ]`-modules (local helper). -/
noncomputable def l5a4TensorEquiv (K L σ : Type*) [Field K] [Field L] [Algebra K L] :
    MvPolynomial σ K ⊗[K] L ≃ₗ[MvPolynomial σ K] MvPolynomial σ L :=
  LinearEquiv.ofBijective (l5a4TensorLinear K L σ) ⟨fun x y h => by
      apply (TensorProduct.comm K _ _).injective
      apply (MvPolynomial.algebraTensorAlgEquiv K L).injective
      rw [← l5a4TensorLinear_eq, ← l5a4TensorLinear_eq]
      exact h, fun y => ⟨(TensorProduct.comm K _ _).symm
        ((MvPolynomial.algebraTensorAlgEquiv K L).symm y), by
          show l5a4TensorLinear K L σ _ = y
          simp [l5a4TensorLinear_eq]⟩⟩

/-- Properness of a proper ideal of `K[σ]` survives extension to `L[σ]` for a field extension
`K ⊆ L`, since `L[σ]` is faithfully flat over `K[σ]` (local helper; the route of
`Ideal.comap_map_eq_self_of_faithfullyFlat`). -/
theorem l5a4_ideal_map_ne_top (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (J : Ideal (MvPolynomial σ K)) (hJ : J ≠ ⊤) :
    J.map (MvPolynomial.map (algebraMap K L)) ≠ ⊤ := by
  letI := l5a4PolyAlg K L σ
  have : Module.FaithfullyFlat (MvPolynomial σ K) (MvPolynomial σ L) :=
    Module.FaithfullyFlat.of_linearEquiv _ _ (l5a4TensorEquiv K L σ).symm
  intro htop
  have h := Ideal.comap_map_eq_self_of_faithfullyFlat (A := MvPolynomial σ K)
    (B := MvPolynomial σ L) J
  have h2 : J.map (algebraMap (MvPolynomial σ K) (MvPolynomial σ L)) = ⊤ := htop
  rw [h2, Ideal.comap_top] at h
  exact hJ h.symm

end l5a4Section

/-- L5-b1a helper (properness descends to the algebraic closure). A proper ideal `J` of `F[Y]`
stays proper after extending scalars to `Ω = AlgebraicClosure F`, since `Ω[Y]` is faithfully flat
over `F[Y]` (proved by `l5a4_ideal_map_ne_top`). -/
theorem l5b1a_map_ne_top (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    [IsDomain (l5bBaseCoord S V)]
    {J : Ideal (MvPolynomial (Fin S.D) (l5bField S V))} (hJ : J ≠ ⊤) :
    J.map (MvPolynomial.map (algebraMap (l5bField S V) (l5bOmega S V))) ≠ ⊤ :=
  l5a4_ideal_map_ne_top (l5bField S V) (l5bOmega S V) (Fin S.D) J hJ

/-- L5-b1a helper (components are minimal primes). For a component `C` of the geometric generic
fibre `Z = l5bGen S V E`, the ideal `I(C) ⊆ Ω[Y]` is prime, contains the equations of `Z`, and is
minimal among primes containing them. Proof: a prime `Q' ⊆ I(C)` over the equations gives the
irreducible closed set `V(Q') ⊆ Z` containing `C`, so `V(Q') = C` by maximality, and `Q' = I(C)`
since both are radical (Nullstellensatz). -/
theorem l5b1a_comp_minimal (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    [IsDomain (l5bBaseCoord S V)] {r : ℕ} {E : Fin r → MvPolynomial (Fin S.NN) 𝔽}
    {C : Set (Fin S.D → l5bOmega S V)} (hC : C ∈ Var.components (l5bGen S V E)) :
    (MvPolynomial.vanishingIdeal (l5bOmega S V) C).IsPrime ∧
      Ideal.span (Set.range (l5bGenEq S V E)) ≤ MvPolynomial.vanishingIdeal (l5bOmega S V) C ∧
      ∀ Q' : Ideal (MvPolynomial (Fin S.D) (l5bOmega S V)), Q'.IsPrime →
        Ideal.span (Set.range (l5bGenEq S V E)) ≤ Q' →
        Q' ≤ MvPolynomial.vanishingIdeal (l5bOmega S V) C →
        Q' = MvPolynomial.vanishingIdeal (l5bOmega S V) C := by
  obtain ⟨hCZ, hirr, hmax⟩ := hC
  have hCZ' : C ⊆ MvPolynomial.zeroLocus (l5bOmega S V)
      (Ideal.span (Set.range (l5bGenEq S V E))) := hCZ
  have hCcl : Var.IsClosedOver (l5bOmega S V) (l5bOmega S V) C := hirr.1
  have hCne : C.Nonempty := hirr.2.1
  have hCprime : (MvPolynomial.vanishingIdeal (l5bOmega S V) C).IsPrime := hirr.2.2
  have hCeq : MvPolynomial.zeroLocus (l5bOmega S V)
      (MvPolynomial.vanishingIdeal (l5bOmega S V) C) = C :=
    zeroLocus_vanishingIdeal_eq_of_isClosed hCcl
  have hspan : Ideal.span (Set.range (l5bGenEq S V E)) ≤
      MvPolynomial.vanishingIdeal (l5bOmega S V) C :=
    (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal).1 hCZ'
  refine ⟨hCprime, hspan, fun Q' hQ'prime hQ'span hQ'le => ?_⟩
  have hC'Z : MvPolynomial.zeroLocus (l5bOmega S V) Q' ⊆
      MvPolynomial.zeroLocus (l5bOmega S V) (Ideal.span (Set.range (l5bGenEq S V E))) :=
    MvPolynomial.zeroLocus_anti_mono hQ'span
  have hCC' : C ⊆ MvPolynomial.zeroLocus (l5bOmega S V) Q' := by
    intro x hx
    have hx' : x ∈ MvPolynomial.zeroLocus (l5bOmega S V)
        (MvPolynomial.vanishingIdeal (l5bOmega S V) C) := by
      rw [hCeq]
      exact hx
    exact fun p hp => (MvPolynomial.mem_zeroLocus_iff.1 hx') p (hQ'le hp)
  have hC'irr : Var.IsIrredOver (l5bOmega S V) (l5bOmega S V)
      (MvPolynomial.zeroLocus (l5bOmega S V) Q') := by
    refine ⟨⟨Q', rfl⟩, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hCne
      exact ⟨x, hCC' hx⟩
    · rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := l5bOmega S V) Q']
      exact hQ'prime
  have hCeqC' : MvPolynomial.zeroLocus (l5bOmega S V) Q' = C :=
    hmax _ hCC' hC'Z hC'irr
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := l5bOmega S V) Q', hCeqC']

end DenisAxSchanuel
