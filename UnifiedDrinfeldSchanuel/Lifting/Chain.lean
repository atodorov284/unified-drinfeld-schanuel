module

public import UnifiedDrinfeldSchanuel.Lifting.Defs
public import UnifiedDrinfeldSchanuel.Approx.ApproxLoci
public import UnifiedDrinfeldSchanuel.Varieties.DegreeFacts
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.Subring.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.PowerSeries.Restricted
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# The lifting chain: polynomial maps, orbit identities, dimension estimate, near point
(owner task S1; worker tasks L0–L4, L8)

Preprint `body.tex`, §`sec:lifting`: Lemma `lem:orbit`, Proposition `prop:dimension`,
Lemma `lem:near`, inequality `eq:loja`. Lemmas `lem:vertical`, `lem:contract`, `lem:control` and
the final assembly get their Lean statements in `Lifting/Vertical.lean` (owner task S1b, written
when L2–L4 are merged).

Coordinates on `𝔸^{m+d+D}`, `d = h+1`: `Fin.append (Fin.append x tz) Y`, where `tz : Fin d`
has `tz 0 = t` and `tz (j+1) = z_j`. `Phi` is `Φ(x,t,z,Y) = (x^{[Q]}, t, z, A(x,t)Y + b(x,t))`
and `Sect` is `S(x) = (x, δ(x), y(x))`, both as tuples of polynomials over `𝔽`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

namespace FrobSystem

variable (S : FrobSystem 𝔽)

/-- Number of coordinates `m + d + D`. -/
abbrev NN : ℕ := S.m + (S.h + 1) + S.D

/-- Index embeddings of the three blocks. -/
def ix (i : Fin S.m) : Fin S.NN := Fin.castAdd S.D (Fin.castAdd (S.h + 1) i)
def itz (j : Fin (S.h + 1)) : Fin S.NN := Fin.castAdd S.D (Fin.natAdd S.m j)
def iY (k : Fin S.D) : Fin S.NN := Fin.natAdd (S.m + (S.h + 1)) k

/-- `𝔽[x,t] → 𝔽[x,t,z,Y]`. -/
noncomputable def liftXT (a : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    MvPolynomial (Fin S.NN) 𝔽 :=
  Polynomial.eval₂ (rename S.ix).toRingHom (MvPolynomial.X (S.itz 0)) a

/-- Coordinates of `Φ`. -/
noncomputable def PhiPoly : Fin S.NN → MvPolynomial (Fin S.NN) 𝔽 :=
  Fin.append
    (Fin.append (fun i => MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽) (fun j => MvPolynomial.X (S.itz j)))
    (fun k => ∑ l, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l) + S.liftXT (S.b k))

/-- Coordinates of `S(x) = (x, δ(x), y(x))`. -/
noncomputable def SectPoly : Fin S.NN → MvPolynomial (Fin S.m) 𝔽 :=
  Fin.append (Fin.append (fun i => MvPolynomial.X i) (fun j => MvPolynomial.X (S.mark j))) S.y

/-- Coordinates of `Φ^N ∘ S`, as polynomials in `x`. -/
noncomputable def orbitPoly : ℕ → Fin S.NN → MvPolynomial (Fin S.m) 𝔽
  | 0 => S.SectPoly
  | N + 1 => fun i => aeval (orbitPoly N) (S.PhiPoly i)

/-- `Φ` and `S` as maps on points. -/
noncomputable def Phi {R : Type*} [CommRing R] [Algebra 𝔽 R] (w : Fin S.NN → R) :
    Fin S.NN → R := fun i => aeval w (S.PhiPoly i)

noncomputable def Sect {R : Type*} [CommRing R] [Algebra 𝔽 R] (x : Fin S.m → R) :
    Fin S.NN → R := fun i => aeval x (S.SectPoly i)

omit [Fintype 𝔽] in
/-- L0 helper: total degree of a finite sum is bounded by the sup of total degrees. -/
private lemma totalDegree_sum_le {ι τ : Type*} (s : Finset ι) (f : ι → MvPolynomial τ 𝔽) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

omit [Fintype 𝔽] in
/-- L0 helper: total degree of a finite product is bounded by the sum of total degrees. -/
private lemma totalDegree_prod_le {ι τ : Type*} (s : Finset ι) (f : ι → MvPolynomial τ 𝔽) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add le_rfl ih)

omit [Fintype 𝔽] in
/-- L0 helper: degree bound for polynomial substitution `aeval g P` when `g` has degree `≤ B`
on every variable appearing in `P`. -/
private lemma totalDegree_aeval_le_of_vars {σ τ : Type*} [Fintype σ]
    (g : σ → MvPolynomial τ 𝔽) (B : ℕ)
    (P : MvPolynomial σ 𝔽) (hg : ∀ i ∈ P.vars, (g i).totalDegree ≤ B) :
    (aeval g P).totalDegree ≤ B * P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (totalDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hc0 : (algebraMap 𝔽 (MvPolynomial τ 𝔽) (P.coeff d)).totalDegree = 0 := by
    change (MvPolynomial.C _).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hc0, zero_add]
  have hprod_eq : (∏ i : σ, g i ^ d i) = ∏ i ∈ d.support, g i ^ d i :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp [Finsupp.notMem_support_iff.mp hi]).symm
  rw [hprod_eq]
  have hprod : (∏ i ∈ d.support, g i ^ d i).totalDegree ≤ B * ∑ i ∈ d.support, d i := by
    refine (totalDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ d.support, d i * B := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hg i ?_)
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨d, MvPolynomial.mem_support_iff.mp hd, hi⟩
      _ = B * ∑ i ∈ d.support, d i := by rw [← Finset.sum_mul, mul_comm]
  exact hprod.trans (Nat.mul_le_mul_left B (Finset.le_sup (f := fun s => s.sum fun _ e => e) hd))

omit [Fintype 𝔽] in
/-- L0 helper: `aeval g (S.liftXT a)` only depends on `g (S.ix i)` and `g (S.itz 0)`. -/
private lemma totalDegree_aeval_liftXT_le (g : Fin S.NN → MvPolynomial (Fin S.m) 𝔽) (B : ℕ)
    (hgx : ∀ i, (g (S.ix i)).totalDegree ≤ B) (hgt : (g (S.itz 0)).totalDegree ≤ B)
    (a : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    (aeval g (S.liftXT a)).totalDegree ≤ B * (S.liftXT a).totalDegree := by
  refine totalDegree_aeval_le_of_vars g B (S.liftXT a) (fun v hv => ?_)
  have hmem : v ∈ Set.range S.ix ∪ {S.itz 0} := by
    unfold liftXT at hv
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add] at hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with h | h
      · exact hp h
      · exact hq h
    | monomial n p =>
      rw [Polynomial.eval₂_monomial] at hv
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h | h
      · have h1 := MvPolynomial.vars_rename S.ix p h
        rw [Finset.mem_image] at h1
        obtain ⟨i, _, rfl⟩ := h1
        exact Or.inl ⟨i, rfl⟩
      · have h2 := MvPolynomial.vars_pow (MvPolynomial.X (S.itz 0) : MvPolynomial (Fin S.NN) 𝔽) n h
        rw [MvPolynomial.vars_X, Finset.mem_singleton] at h2
        exact Or.inr h2
  rcases hmem with ⟨i, rfl⟩ | h
  · exact hgx i
  · rw [Set.mem_singleton_iff.mp h]; exact hgt

/-- L0 helper: coordinatewise degree bounds for `orbitPoly N`. -/
private lemma totalDegree_orbitPoly_coords_le (c : ℕ) (hc : 1 ≤ c)
    (hA : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ c) (hb : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ c)
    (hy : ∀ i, (S.y i).totalDegree ≤ c) (N : ℕ) :
    (∀ i, (S.orbitPoly N (S.ix i)).totalDegree ≤ Fintype.card 𝔽 ^ N) ∧
    (∀ j, (S.orbitPoly N (S.itz j)).totalDegree ≤ 1) ∧
    (∀ k, (S.orbitPoly N (S.iY k)).totalDegree ≤ 2 * c * Fintype.card 𝔽 ^ N) := by
  have hQ : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [orbitPoly, SectPoly, ix, Fin.append_left, pow_zero]
      rw [MvPolynomial.totalDegree_X]
    · intro j
      simp only [orbitPoly, SectPoly, itz, Fin.append_left, Fin.append_right]
      rw [MvPolynomial.totalDegree_X]
    · intro k
      simp only [orbitPoly, SectPoly, iY, Fin.append_right, pow_zero, mul_one]
      exact (hy k).trans (by omega)
  | succ N ih =>
    obtain ⟨ihx, ihtz, ihY⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hphi : S.PhiPoly (S.ix i) = MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽 := by
        simp [PhiPoly, ix]
      simp only [orbitPoly, hphi, map_pow, MvPolynomial.aeval_X]
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (ihx i)
    · intro j
      have hphi : S.PhiPoly (S.itz j) = MvPolynomial.X (S.itz j) := by
        simp [PhiPoly, itz]
      simp only [orbitPoly, hphi, MvPolynomial.aeval_X]
      exact ihtz j
    · intro k
      have hphi : S.PhiPoly (S.iY k) =
          ∑ l, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l) + S.liftXT (S.b k) := by
        simp [PhiPoly, iY]
      simp only [orbitPoly, hphi, map_add, map_sum, map_mul, MvPolynomial.aeval_X]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      have h1Q : 1 ≤ Fintype.card 𝔽 ^ N := Nat.one_le_pow N _ (by omega)
      have hsum_le : (∑ l : Fin S.D,
          aeval (S.orbitPoly N) (S.liftXT (S.A k l)) * S.orbitPoly N (S.iY l)).totalDegree ≤
          Fintype.card 𝔽 ^ N * c + 2 * c * Fintype.card 𝔽 ^ N := by
        refine (totalDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun l _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hAl := (S.totalDegree_aeval_liftXT_le (S.orbitPoly N) (Fintype.card 𝔽 ^ N) ihx
          ((ihtz 0).trans h1Q) (S.A k l)).trans (Nat.mul_le_mul_left _ (hA k l))
        exact Nat.add_le_add hAl (ihY l)
      have hbl := (S.totalDegree_aeval_liftXT_le (S.orbitPoly N) (Fintype.card 𝔽 ^ N) ihx
        ((ihtz 0).trans h1Q) (S.b k)).trans (Nat.mul_le_mul_left _ (hb k))
      rw [pow_succ]
      have h3 : Fintype.card 𝔽 ^ N * c + 2 * c * Fintype.card 𝔽 ^ N ≤
          2 * c * (Fintype.card 𝔽 ^ N * Fintype.card 𝔽) := by
        have hmul : 3 ≤ 2 * Fintype.card 𝔽 := by omega
        calc Fintype.card 𝔽 ^ N * c + 2 * c * Fintype.card 𝔽 ^ N
            = 3 * (c * Fintype.card 𝔽 ^ N) := by ring
          _ ≤ 2 * Fintype.card 𝔽 * (c * Fintype.card 𝔽 ^ N) :=
              Nat.mul_le_mul_right _ hmul
          _ = 2 * c * (Fintype.card 𝔽 ^ N * Fintype.card 𝔽) := by ring
      have hb_le : Fintype.card 𝔽 ^ N * c ≤
          2 * c * (Fintype.card 𝔽 ^ N * Fintype.card 𝔽) := by
        have : 1 ≤ 2 * Fintype.card 𝔽 := by omega
        calc Fintype.card 𝔽 ^ N * c
            = 1 * (c * Fintype.card 𝔽 ^ N) := by ring
          _ ≤ 2 * Fintype.card 𝔽 * (c * Fintype.card 𝔽 ^ N) :=
              Nat.mul_le_mul_right _ this
          _ = 2 * c * (Fintype.card 𝔽 ^ N * Fintype.card 𝔽) := by ring
      exact max_le (hsum_le.trans h3) (hbl.trans hb_le)

/-- L0a (degree bounds after `def:system`). If `c ≥ 1` bounds the degrees of `A, b, y` then
`deg (P ∘ Φ^N ∘ S) ≤ 4 c² Q^N deg P`. -/
theorem totalDegree_aeval_orbitPoly_le (c : ℕ) (hc : 1 ≤ c)
    (hA : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ c) (hb : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ c)
    (hy : ∀ i, (S.y i).totalDegree ≤ c) (N : ℕ) (P : MvPolynomial (Fin S.NN) 𝔽) :
    (aeval (S.orbitPoly N) P).totalDegree ≤ 4 * c ^ 2 * Fintype.card 𝔽 ^ N * P.totalDegree := by
  obtain ⟨hx, htz, hY⟩ := S.totalDegree_orbitPoly_coords_le c hc hA hb hy N
  refine totalDegree_aeval_le_of_vars (S.orbitPoly N) (4 * c ^ 2 * Fintype.card 𝔽 ^ N) P (fun v _ => ?_)
  have h1Q : 1 ≤ Fintype.card 𝔽 ^ N := Nat.one_le_pow N _ (by have := Fintype.one_lt_card (α := 𝔽); omega)
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have h1c : 1 ≤ c ^ 2 := by nlinarith
  refine Fin.addCases (fun v' => ?_) (fun k => ?_) v
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) v'
    · exact (hx i).trans (by nlinarith)
    · exact (htz j).trans (by nlinarith)
  · exact (hY k).trans (by nlinarith)

end FrobSystem

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]


/-- Helper for L1: `coeffPow B` is `coeffFrob p k` when `B = p^k`. -/
private lemma coeffPow_eq_coeffFrob_aux {p k B : ℕ} [ExpChar M p] (hk : B = p ^ k)
    (f : PowerSeries M) : coeffPow B f = coeffFrob p k f := by
  ext b
  simp [coeffPow, hk, coeff_coeffFrob]

private lemma coeffPow_mul_aux {p k B : ℕ} [ExpChar M p] (hk : B = p ^ k)
    (f g : PowerSeries M) : coeffPow B (f * g) = coeffPow B f * coeffPow B g := by
  rw [coeffPow_eq_coeffFrob_aux hk, coeffPow_eq_coeffFrob_aux hk,
    coeffPow_eq_coeffFrob_aux hk, map_mul]

private lemma coeffPow_add_aux {p k B : ℕ} [ExpChar M p] (hk : B = p ^ k)
    (f g : PowerSeries M) : coeffPow B (f + g) = coeffPow B f + coeffPow B g := by
  rw [coeffPow_eq_coeffFrob_aux hk, coeffPow_eq_coeffFrob_aux hk,
    coeffPow_eq_coeffFrob_aux hk, map_add]

private lemma coeffPow_C_aux {p k B : ℕ} [ExpChar M p] [Fact (Nat.Prime p)] (hk : B = p ^ k)
    (a : M) : coeffPow B (PowerSeries.C a) = PowerSeries.C (a ^ B) := by
  have hBne : B ≠ 0 := by
    rw [hk]
    exact pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
  ext b
  simp only [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · subst hb
    simp
  · simp [hb, hBne]

private lemma coeffPow_comp_aux (Q N : ℕ) (f : PowerSeries M) :
    coeffPow Q (coeffPow (Q ^ N) f) = coeffPow (Q ^ (N + 1)) f := by
  ext b
  simp only [coeffPow, PowerSeries.coeff_mk]
  rw [← pow_mul, pow_succ]

private lemma coeffPow_one_aux (f : PowerSeries M) : coeffPow 1 f = f := by
  ext b
  simp [coeffPow]

private lemma coeffPow_finset_sum_aux {p k B : ℕ} [ExpChar M p] (hk : B = p ^ k)
    {ι : Type*} (s : Finset ι) (f : ι → PowerSeries M) :
    coeffPow B (∑ i ∈ s, f i) = ∑ i ∈ s, coeffPow B (f i) := by
  rw [coeffPow_eq_coeffFrob_aux (M := M) hk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (coeffPow_eq_coeffFrob_aux (M := M) hk (f i)).symm

/-- Helper for L1: Frobenius of an `𝔽`-polynomial evaluation. -/
private lemma aeval_pow_char_mv {p k : ℕ} [CharP M p] [Fact p.Prime] {m : ℕ}
    (P : MvPolynomial (Fin m) 𝔽) (x : Fin m → M)
    (hfix : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ k) = algebraMap 𝔽 M c) :
    (MvPolynomial.aeval x P) ^ (p ^ k) =
      MvPolynomial.aeval (fun i => (x i) ^ (p ^ k)) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hfix a
  | add P Q ihP ihQ =>
      rw [map_add, map_add, add_pow_char_pow, ihP, ihQ]
  | mul_X P i ih =>
      rw [map_mul, map_mul, mul_pow, ih]
      simp only [MvPolynomial.aeval_X]

/-- Helper for L1: polynomial coefficient Frobenius commutes with `atPt`. -/
private lemma coeffPow_atPt_poly {p k B : ℕ} [CharP M p] [Fact p.Prime] (hk : B = p ^ k)
    (hfix : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ B = algebraMap 𝔽 M c) (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    coeffPow B (((S.atPt x P : Polynomial M) : PowerSeries M)) =
      (((S.atPt (fun i => (x i) ^ B) P : Polynomial M) : PowerSeries M)) := by
  classical
  have hpow : coeffPow B (((S.atPt x P : Polynomial M) : PowerSeries M)) =
      (((S.atPt x P).map (iterateFrobenius M p k) : Polynomial M) : PowerSeries M) := by
    rw [coeffPow_eq_coeffFrob_aux (M := M) hk]
    simp only [coeffFrob]
    rw [← Polynomial.polynomial_map_coe]
  rw [hpow]
  ext n
  simp only [Polynomial.coeff_coe, Polynomial.coeff_map, FrobSystem.atPt,
    Polynomial.coe_mapRingHom, iterateFrobenius_def]
  have hfix' : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ k) = algebraMap 𝔽 M c := by
    simpa [hk] using hfix
  rw [hk]
  exact aeval_pow_char_mv (P.coeff n) x hfix' 

/-- Helper for L1: finite sums commute with the prime-power Frobenius. -/
private lemma finset_sum_pow_char_aux {p k : ℕ} [CharP M p] [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → M) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
      simp [zero_pow (pow_pos hp0 k).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- Helper for L1: Frobenius commutes with `tsum` in a complete ultrametric field. -/
private lemma tsum_pow_char_pow_aux {p k : ℕ} [CharP M p] [Fact p.Prime] {f : ℕ → M}
    (hf : Summable f) (hg : Summable (fun n => (f n) ^ (p ^ k))) :
    (∑' n, f n) ^ (p ^ k) = ∑' n, (f n) ^ (p ^ k) := by
  have hcont : Continuous fun x : M => x ^ (p ^ k) := continuous_id.pow _
  have h1 : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ (p ^ k))
      Filter.atTop (nhds ((∑' n, f n) ^ (p ^ k))) :=
    (hcont.tendsto (∑' n, f n)).comp hf.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ (p ^ k))
      Filter.atTop (nhds (∑' n, (f n) ^ (p ^ k))) := hg.hasSum.tendsto_sum_nat
  have hfun : (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ (p ^ k)) =
      fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ (p ^ k) := by
    funext N
    exact finset_sum_pow_char_aux (Finset.range N) f
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

/-- Helper for L1: the `x`-coordinates of the orbit polynomial. -/
private lemma orbitPoly_ix (S : FrobSystem 𝔽) (N : ℕ) (i : Fin S.m) :
    S.orbitPoly N (S.ix i) = MvPolynomial.X i ^ (Fintype.card 𝔽 ^ N) := by
  induction N with
  | zero =>
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.ix]
  | succ N ih =>
      change MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.ix i)) = _
      have hphi : S.PhiPoly (S.ix i) = MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽 := by
        simp [FrobSystem.PhiPoly, FrobSystem.ix]
      rw [hphi, map_pow, MvPolynomial.aeval_X, ih, ← pow_mul, pow_succ]

/-- Helper for L1: the `tz`-coordinates of the orbit polynomial. -/
private lemma orbitPoly_itz (S : FrobSystem 𝔽) (N : ℕ) (j : Fin (S.h + 1)) :
    S.orbitPoly N (S.itz j) = MvPolynomial.X (S.mark j) := by
  induction N with
  | zero =>
      simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.itz]
  | succ N ih =>
      change MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.itz j)) = _
      have hphi : S.PhiPoly (S.itz j) = MvPolynomial.X (S.itz j) := by
        simp [FrobSystem.PhiPoly, FrobSystem.itz]
      rw [hphi, MvPolynomial.aeval_X, ih]

/-- Helper for L1: substituting the `N`-th orbit polynomial into `liftXT`. -/
private lemma aeval_orbitPoly_liftXT (S : FrobSystem 𝔽) (N : ℕ)
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P) =
      Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
          (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^ (Fintype.card 𝔽 ^ N))).toRingHom
        (MvPolynomial.X (S.mark 0)) P := by
  classical
  have hhom := Polynomial.hom_eval₂ (p := P)
    (f := (MvPolynomial.rename S.ix).toRingHom)
    (x := (MvPolynomial.X (S.itz 0) : MvPolynomial (Fin S.NN) 𝔽))
    (g := (MvPolynomial.aeval (S.orbitPoly N)).toRingHom)
  have hlift : S.liftXT P = Polynomial.eval₂ (MvPolynomial.rename S.ix).toRingHom
      (MvPolynomial.X (S.itz 0)) P := rfl
  change (MvPolynomial.aeval (S.orbitPoly N)).toRingHom (S.liftXT P) = _
  rw [hlift, hhom]
  refine Polynomial.eval₂_congr ?_ ?_ rfl
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      change MvPolynomial.aeval (S.orbitPoly N) (MvPolynomial.rename S.ix (MvPolynomial.X j)) =
        MvPolynomial.aeval (fun i : Fin S.m =>
          (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^ (Fintype.card 𝔽 ^ N))
          (MvPolynomial.X j)
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      exact orbitPoly_ix S N j
  · change MvPolynomial.aeval (S.orbitPoly N) (MvPolynomial.X (S.itz 0)) =
      MvPolynomial.X (S.mark 0)
    rw [MvPolynomial.aeval_X]
    exact orbitPoly_itz S N 0


/-- Helper for L1: evaluating `liftXT` through the `N`-th orbit and then through `ι`. -/
private lemma amb_aeval_orbitPoly_liftXT (S : FrobSystem 𝔽)
    (amb : AmbientData 𝔽 L M) (η : Fin S.m → L) (N : ℕ)
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    amb.ι (MvPolynomial.aeval η (MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P))) =
      Polynomial.eval (amb.ι (η (S.mark 0)))
        (S.atPt (fun i => (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N)) P) := by
  classical
  have h1 := aeval_orbitPoly_liftXT S N P
  have hη : MvPolynomial.aeval η (MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P)) =
      Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
          (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom (η (S.mark 0)) P := by
    calc MvPolynomial.aeval η (MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P))
        = MvPolynomial.aeval η (Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
            (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^ (Fintype.card 𝔽 ^ N))).toRingHom
            (MvPolynomial.X (S.mark 0)) P) := by rw [h1]
      _ = Polynomial.eval₂ ((MvPolynomial.aeval η).toRingHom.comp
            (MvPolynomial.aeval (fun i : Fin S.m =>
              (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^
                (Fintype.card 𝔽 ^ N))).toRingHom) (η (S.mark 0)) P := by
          simpa [MvPolynomial.aeval_X] using
            (Polynomial.hom_eval₂ (p := P)
              (f := (MvPolynomial.aeval (fun i : Fin S.m =>
                (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^
                  (Fintype.card 𝔽 ^ N))).toRingHom)
              (g := (MvPolynomial.aeval η).toRingHom)
              (x := (MvPolynomial.X (S.mark 0) : MvPolynomial (Fin S.m) 𝔽)))
      _ = Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
            (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom (η (S.mark 0)) P := by
          have hcomp :
              ((MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m) η).toRingHom).comp
                ((MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m) (fun i : Fin S.m =>
                  (MvPolynomial.X i : MvPolynomial (Fin S.m) 𝔽) ^
                    (Fintype.card 𝔽 ^ N))).toRingHom) =
              ((MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m) (fun i : Fin S.m =>
                (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom) := by
            apply MvPolynomial.ringHom_ext
            · intro a
              simp
            · intro i
              simp [MvPolynomial.aeval_X]
          rw [hcomp]
  have hamb : amb.ι (Polynomial.eval₂ (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
        (fun i : Fin S.m => (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom (η (S.mark 0)) P) =
      Polynomial.eval₂ ((amb.ι.toRingHom).comp
        (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
          (fun i : Fin S.m => (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom)
        (amb.ι (η (S.mark 0))) P := by
    simpa using
      (Polynomial.hom_eval₂ (p := P)
        (f := (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
          (fun i : Fin S.m => (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom)
        (g := amb.ι.toRingHom)
        (x := η (S.mark 0)))
  have hcomp2 : (amb.ι.toRingHom).comp
        (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
          (fun i : Fin S.m => (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
        (fun i : Fin S.m => (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp [MvPolynomial.aeval_X, map_pow]
  have hfinal : Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
        (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N))).toRingHom (amb.ι (η (S.mark 0))) P =
      Polynomial.eval (amb.ι (η (S.mark 0)))
        (S.atPt (fun i => (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N)) P) := by
    rw [FrobSystem.atPt]
    exact (Polynomial.eval₂_eq_eval_map
      (p := P)
      (f := (MvPolynomial.aeval (fun i : Fin S.m =>
        (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N))).toRingHom)
      (x := amb.ι (η (S.mark 0))))
  calc amb.ι (MvPolynomial.aeval η (MvPolynomial.aeval (S.orbitPoly N) (S.liftXT P)))
      = amb.ι (Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
          (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom (η (S.mark 0)) P) := by rw [hη]
    _ = Polynomial.eval₂ ((amb.ι.toRingHom).comp (MvPolynomial.aeval (fun i : Fin S.m =>
          (η i) ^ (Fintype.card 𝔽 ^ N))).toRingHom) (amb.ι (η (S.mark 0))) P := hamb
    _ = Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin S.m =>
          (amb.ι (η i)) ^ (Fintype.card 𝔽 ^ N))).toRingHom (amb.ι (η (S.mark 0))) P := by
        rw [hcomp2]
    _ = _ := hfinal

/-- Helper for L1: polynomials are restricted on every disc `ρ > 0`. -/
private lemma isDisc_poly (P : Polynomial M) {ρ : ℝ} (hρ : 0 < ρ) :
    IsDisc ρ (P : PowerSeries M) := by
  rw [IsDisc, PowerSeries.isRestricted_iff']
  have hev : (fun n : ℕ => ‖PowerSeries.coeff n (P : PowerSeries M)‖ * ρ ^ n) =ᶠ[Filter.atTop]
      fun _ => (0 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop P.natDegree] with n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero, zero_mul]
  exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds

/-- Helper for L1: evaluation at a point of the disc is additive. -/
private lemma psEval_add_aux (f g : PowerSeries M) (τ : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsDisc ρ f) (hg : IsDisc ρ g) (hτ : ‖τ‖ ≤ ρ) :
    psEval (f + g) τ = psEval f τ + psEval g τ := by
  have hsf := (summable_eval_of_isDisc hρ hf hτ).1
  have hsg := (summable_eval_of_isDisc hρ hg hτ).1
  unfold psEval
  rw [← hsf.tsum_add hsg]
  refine tsum_congr fun n => ?_
  rw [show PowerSeries.coeff n (f + g) = PowerSeries.coeff n f + PowerSeries.coeff n g from
    map_add (PowerSeries.coeff n) f g, add_mul]

/-- Helper for L1: evaluation of a constant multiple. -/
private lemma psEval_C_mul_aux (a : M) (f : PowerSeries M) (τ : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsDisc ρ f) (hτ : ‖τ‖ ≤ ρ) :
    psEval (PowerSeries.C a * f) τ = a * psEval f τ := by
  have hsf := (summable_eval_of_isDisc hρ hf hτ).1
  unfold psEval
  simp_rw [PowerSeries.coeff_C_mul]
  rw [show (∑' i : ℕ, a * PowerSeries.coeff i f * τ ^ i) =
      ∑' i : ℕ, a * (PowerSeries.coeff i f * τ ^ i) by
        refine tsum_congr fun i => by ring]
  rw [tsum_mul_left]

/-- Helper for L1: `X` is restricted on every positive disc. -/
private lemma isDisc_X {ρ : ℝ} (hρ : 0 < ρ) : IsDisc ρ (PowerSeries.X : PowerSeries M) := by
  have h := isDisc_poly (Polynomial.X : Polynomial M) hρ
  simpa using h

private lemma coeff_X_mul_zero (f : PowerSeries M) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [show (PowerSeries.X : PowerSeries M) = PowerSeries.X ^ 1 from (pow_one _).symm,
    PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_X_mul_succ (f : PowerSeries M) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [show (PowerSeries.X : PowerSeries M) = PowerSeries.X ^ 1 from (pow_one _).symm,
    PowerSeries.coeff_X_pow_mul']
  simp

/-- Helper for L1: evaluation of `X * f`. -/
private lemma psEval_X_mul_aux (f : PowerSeries M) (τ : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsDisc ρ f) (hτ : ‖τ‖ ≤ ρ) :
    psEval (PowerSeries.X * f) τ = τ * psEval f τ := by
  have hsf := (summable_eval_of_isDisc hρ hf hτ).1
  have hXf : IsDisc ρ (PowerSeries.X * f) := (isDisc_X (M := M) hρ).mul hf
  have hsfX := (summable_eval_of_isDisc hρ hXf hτ).1
  let g : ℕ → M := fun n => PowerSeries.coeff n (PowerSeries.X * f) * τ ^ n
  have hg0 : g 0 = 0 := by
    simp only [g, coeff_X_mul_zero, zero_mul]
  have hshift : ∀ k : ℕ, g (k + 1) = τ * (PowerSeries.coeff k f * τ ^ k) := by
    intro k
    simp only [g, coeff_X_mul_succ, pow_succ]
    ring
  have hsum_shift : Summable (fun k : ℕ => g (k + 1)) := by
    have hfun : (fun k : ℕ => g (k + 1)) =
        fun k => τ * (PowerSeries.coeff k f * τ ^ k) := funext hshift
    rw [hfun]
    exact hsf.mul_left τ
  have hsum_g : Summable g := (summable_nat_add_iff 1).mp hsum_shift
  have hfun : (fun k : ℕ => g (k + 1)) =
      fun k => τ * (PowerSeries.coeff k f * τ ^ k) := funext hshift
  unfold psEval
  change (∑' n, g n) = τ * ∑' i, PowerSeries.coeff i f * τ ^ i
  rw [hsum_g.tsum_eq_zero_add, hg0, zero_add, hfun, tsum_mul_left]

private lemma isDisc_X_pow_mul (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) : IsDisc ρ ((PowerSeries.X ^ n : PowerSeries M) * f) := by
  induction n with
  | zero => simpa using hf
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (isDisc_X (M := M) hρ).mul ih

private lemma psEval_X_pow_mul_aux (n : ℕ) (f : PowerSeries M) (τ : M) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IsDisc ρ f) (hτ : ‖τ‖ ≤ ρ) :
    psEval ((PowerSeries.X ^ n : PowerSeries M) * f) τ = τ ^ n * psEval f τ := by
  induction n with
  | zero => simp [psEval]
  | succ k ih =>
      rw [pow_succ']
      rw [mul_assoc]
      rw [psEval_X_mul_aux _ τ hρ (isDisc_X_pow_mul k hρ hf) hτ, ih]
      rw [pow_succ']
      ring

/-- Helper for L1: evaluation of a polynomial (coerced to a power series). -/
private lemma psEval_poly_coe_aux (P : Polynomial M) (τ : M) :
    psEval (P : PowerSeries M) τ = P.eval τ := by
  classical
  unfold psEval
  have hzero : ∀ b ∉ Finset.range (P.natDegree + 1),
      PowerSeries.coeff b (P : PowerSeries M) * τ ^ b = 0 := by
    intro b hb
    rw [Finset.mem_range, not_lt] at hb
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [tsum_eq_sum hzero, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_coe]

/-- Helper for L1: evaluation of a product with a polynomial. -/
private lemma psEval_mul_poly_aux (P : Polynomial M) (f : PowerSeries M) (τ : M)
    {ρ : ℝ} (hρ : 0 < ρ) (hf : IsDisc ρ f) (hτ : ‖τ‖ ≤ ρ) :
    psEval ((P : PowerSeries M) * f) τ = P.eval τ * psEval f τ := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      rw [Polynomial.coe_add, add_mul,
        psEval_add_aux _ _ τ hρ ((isDisc_poly P hρ).mul hf) ((isDisc_poly Q hρ).mul hf) hτ,
        ihP, ihQ, Polynomial.eval_add, add_mul]
  | monomial n a =>
      have hmon : ((Polynomial.monomial n a : Polynomial M) : PowerSeries M) =
          PowerSeries.C a * PowerSeries.X ^ n := by
        rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
      rw [hmon, mul_assoc, psEval_C_mul_aux a _ τ hρ (isDisc_X_pow_mul n hρ hf) hτ,
        psEval_X_pow_mul_aux n f τ hρ hf hτ, Polynomial.eval_monomial]
      ring


private lemma isDisc_zero_aux {ρ : ℝ} : IsDisc ρ (0 : PowerSeries M) := by
  rw [IsDisc, PowerSeries.isRestricted_iff']
  simp

private lemma isDisc_add_aux {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M}
    (hf : IsDisc ρ f) (hg : IsDisc ρ g) : IsDisc ρ (f + g) := by
  exact hf.add hg

private lemma isDisc_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → PowerSeries M)
    {ρ : ℝ} (hρ : 0 < ρ) (hf : ∀ i ∈ s, IsDisc ρ (f i)) :
    IsDisc ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isDisc_zero_aux (M := M) (ρ := ρ))
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isDisc_add_aux hρ (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma psEval_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → PowerSeries M)
    (τ : M) {ρ : ℝ} (hρ : 0 < ρ) (hf : ∀ i ∈ s, IsDisc ρ (f i)) (hτ : ‖τ‖ ≤ ρ) :
    psEval (∑ i ∈ s, f i) τ = ∑ i ∈ s, psEval (f i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psEval]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [psEval_add_aux _ _ τ hρ (hf a (Finset.mem_insert_self a s))
        (isDisc_finset_sum_aux s f hρ fun i hi => hf i (Finset.mem_insert_of_mem hi)) hτ]
      rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma isDisc_coeffPow_aux {p k B : ℕ} [CharP M p] [Fact p.Prime] (hk : B = p ^ k)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {f : PowerSeries M} (hf : IsDisc ρ f) :
    IsDisc ρ (coeffPow B f) := by
  haveI : ExpChar M p := inferInstance
  rw [coeffPow_eq_coeffFrob_aux (M := M) hk]
  exact isDisc_coeffFrob p k hρ hf

/-- Helper for L1: evaluation of a Frobenius power at a `B`-th root. -/
private lemma psEval_coeffPow_root {p k B : ℕ} [CharP M p] [Fact p.Prime] (hk : B = p ^ k)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 ≤ ρ) {f : PowerSeries M} (hf : IsDisc ρ f)
    {τ τN : M} (hτ : ‖τ‖ = ρ) (hτN_le : ‖τN‖ ≤ ρ) (hroot : τN ^ B = τ) :
    psEval (coeffPow B f) τ = (psEval f τN) ^ B := by
  rw [hk] at hroot ⊢
  have hfrob : IsDisc ρ (coeffPow (p ^ k) f) := isDisc_coeffPow_aux (B := p ^ k) rfl hρ1 hf
  have hsum_fN : Summable (fun i => PowerSeries.coeff i f * τN ^ i) :=
    (summable_eval_of_isDisc hρ hf hτN_le).1
  have hsum_frob : Summable (fun i => PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i) :=
    (summable_eval_of_isDisc hρ hfrob (by rw [hτ])).1
  have hterm : ∀ i : ℕ, (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) =
      PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i := by
    intro i
    rw [mul_pow]
    congr 1
    · simp [coeffPow]
    · rw [← pow_mul, mul_comm i (p ^ k), pow_mul, hroot]
  have hsum_fB : Summable (fun i => (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k)) :=
    hsum_frob.congr fun i => (hterm i).symm
  have hpow := tsum_pow_char_pow_aux (p := p) (k := k) hsum_fN hsum_fB
  unfold psEval
  calc (∑' i, PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i)
      = ∑' i, (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) := by
          refine tsum_congr fun i => (hterm i).symm
    _ = (∑' i, PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) := hpow.symm

/-- L1 (`lem:orbit`, second identity). For every `N`, with `B = Q^N` and `θ_N ∈ M` a `B`-th root
of `θ`, the `Y`-coordinates of `Φ^N(S(η))` are `G(θ_N)^{B}`; the `x`-coordinates are `η^{[B]}`
and the `tz`-coordinates are the marking. -/
theorem orbit_identity (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (G : Fin S.D → PowerSeries M) (hpt : IsFrobPoint S Gf amb η G)
    (N : ℕ) (θN : M) (hθN : θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ) :
    (∀ i, amb.ι (aeval η (S.orbitPoly N (S.ix i))) = amb.ι (η i) ^ (Fintype.card 𝔽 ^ N)) ∧
    (∀ j, amb.ι (aeval η (S.orbitPoly N (S.itz j))) = amb.ι (Gf.marking j)) ∧
    (∀ k, amb.ι (aeval η (S.orbitPoly N (S.iY k))) =
      psEval (G k) θN ^ (Fintype.card 𝔽 ^ N)) := by
  classical
  let Q : ℕ := Fintype.card 𝔽
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Q = p ^ s := by simpa [Q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  have hfixQ : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ Q = algebraMap 𝔽 M c := by
    intro c
    rw [← map_pow]
    exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card c)
  have hfixQN : ∀ N : ℕ, ∀ c : 𝔽,
      (algebraMap 𝔽 M c) ^ (Q ^ N) = algebraMap 𝔽 M c := by
    intro N c
    rw [← map_pow]
    exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card_pow N c)
  have hQpow_eq : ∀ N : ℕ, Q ^ N = p ^ (s * N) := by
    intro N
    rw [hqcard', ← pow_mul]
  let ηM : Fin S.m → M := fun i => amb.ι (η i)
  let ηN : ℕ → Fin S.m → M := fun N i => (ηM i) ^ (Q ^ N)
  let θM : M := amb.ι Gf.θ
  have hmark0 : ηM (S.mark 0) = θM := by
    have h := congrArg amb.ι (hpt.marking 0)
    simpa [ηM, θM, GaussField.marking] using h
  have hθM_norm : ‖θM‖ = ‖Gf.θ‖ := amb.isometry Gf.θ
  have hρ : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one Gf.one_lt_norm_theta
  have hρ1 : 1 ≤ ‖Gf.θ‖ := le_of_lt Gf.one_lt_norm_theta
  have hθN_le : ‖θN‖ ≤ ‖Gf.θ‖ := by
    have hQpos : 0 < Q := by
      have := Fintype.card_pos (α := 𝔽)
      omega
    have hB1 : 1 ≤ Q ^ N := Nat.one_le_pow N Q hQpos
    have hnorm : ‖θN‖ ^ (Q ^ N) = ‖Gf.θ‖ := by
      rw [← norm_pow, hθN]
      exact amb.isometry Gf.θ
    by_cases h1 : ‖θN‖ ≤ 1
    · exact h1.trans (le_of_lt Gf.one_lt_norm_theta)
    · push_neg at h1
      have hlepow : ‖θN‖ ≤ ‖θN‖ ^ (Q ^ N) := by
        calc ‖θN‖ = ‖θN‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖θN‖ ^ (Q ^ N) := pow_le_pow_right₀ (le_of_lt h1) hB1
      rw [hnorm] at hlepow
      exact hlepow
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [orbitPoly_ix S N i]
    simp [MvPolynomial.aeval_X, map_pow]
  · intro j
    rw [orbitPoly_itz S N j, MvPolynomial.aeval_X, hpt.marking j]
  · let GN : ℕ → Fin S.D → PowerSeries M := fun N k => coeffPow (Q ^ N) (G k)
    have hGN_succ : ∀ N l, coeffPow Q (GN N l) = GN (N + 1) l := by
      intro N l
      dsimp only [GN]
      exact coeffPow_comp_aux Q N (G l)
    have hηN_succ : ∀ N i, (ηN N i) ^ Q = ηN (N + 1) i := by
      intro N i
      dsimp only [ηN]
      rw [pow_succ, pow_mul]
    have hrecGN : ∀ N k, GN (N + 1) k =
        ∑ l, ((S.atPt (ηN N) (S.A k l) : Polynomial M) : PowerSeries M) * GN N l +
          ((S.atPt (ηN N) (S.b k) : Polynomial M) : PowerSeries M) := by
      intro N
      induction N with
      | zero =>
        intro k
        have hη0 : ηN 0 = ηM := by
          funext i
          simp [ηN]
        have hGN0 : ∀ l, GN 0 l = G l := by
          intro l
          dsimp only [GN]
          simp [coeffPow_one_aux]
        simpa [GN, hη0, ηM, hGN0, Q] using hpt.diff k
      | succ N ih =>
        intro k
        have hcomp : GN (N + 1 + 1) k = coeffPow Q (GN (N + 1) k) := by
          dsimp only [GN]
          simpa only [add_assoc] using (coeffPow_comp_aux Q (N + 1) (G k)).symm
        rw [hcomp, ih k, coeffPow_add_aux (p := p) (k := s) (B := Q) hqcard']
        congr 1
        · rw [coeffPow_finset_sum_aux (p := p) (k := s) (B := Q) hqcard']
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [coeffPow_mul_aux (p := p) (k := s) (B := Q) hqcard',
            coeffPow_atPt_poly (p := p) (k := s) (B := Q) hqcard' hfixQ S (ηN N) (S.A k l),
            ← hGN_succ N l]
          simp only [hηN_succ N]
        · rw [coeffPow_atPt_poly (p := p) (k := s) (B := Q) hqcard' hfixQ S (ηN N) (S.b k)]
          simp only [hηN_succ N]
    let V : ℕ → Fin S.D → M := fun N k =>
      amb.ι (MvPolynomial.aeval η (S.orbitPoly N (S.iY k)))
    have hV : ∀ N k, V N k = psEval (GN N k) θM := by
      intro N
      induction N with
      | zero =>
        intro k
        have horb0 : S.orbitPoly 0 (S.iY k) = S.y k := by
          simp [FrobSystem.orbitPoly, FrobSystem.SectPoly, FrobSystem.iY]
        have hGN0 : GN 0 k = G k := by
          dsimp only [GN]
          simp [coeffPow_one_aux]
        dsimp only [V]
        rw [horb0, hGN0]
        exact (hpt.init k).symm
      | succ N ih =>
        intro k
        have hPhiY : S.PhiPoly (S.iY k) =
            ∑ l, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l) + S.liftXT (S.b k) := by
          simp [FrobSystem.PhiPoly, FrobSystem.iY]
        have hVsucc : V (N + 1) k =
            ∑ l, (Polynomial.eval θM (S.atPt (ηN N) (S.A k l))) * V N l +
              Polynomial.eval θM (S.atPt (ηN N) (S.b k)) := by
          dsimp only [V]
          change amb.ι (MvPolynomial.aeval η
            (MvPolynomial.aeval (S.orbitPoly N) (S.PhiPoly (S.iY k)))) = _
          rw [hPhiY]
          simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [amb_aeval_orbitPoly_liftXT S amb η N (S.A k l)]
            simp only [ηN, ηM, hmark0, Q]
          · rw [amb_aeval_orbitPoly_liftXT S amb η N (S.b k)]
            simp only [ηN, ηM, hmark0, Q]
        have hτ : ‖θM‖ ≤ ‖Gf.θ‖ := le_of_eq hθM_norm
        have hps : psEval (GN (N + 1) k) θM =
            ∑ l, (Polynomial.eval θM (S.atPt (ηN N) (S.A k l))) * psEval (GN N l) θM +
              Polynomial.eval θM (S.atPt (ηN N) (S.b k)) := by
          rw [hrecGN N k]
          have hA_disc : ∀ l,
              IsDisc ‖Gf.θ‖
                (((S.atPt (ηN N) (S.A k l) : Polynomial M) : PowerSeries M) * GN N l) := by
            intro l
            exact (isDisc_poly (S.atPt (ηN N) (S.A k l)) hρ).mul
              (isDisc_coeffPow_aux (p := p) (k := s * N) (B := Q ^ N) (hQpow_eq N)
                hρ1 (hpt.disc l))
          have hsum_disc : IsDisc ‖Gf.θ‖
              (∑ l, ((S.atPt (ηN N) (S.A k l) : Polynomial M) : PowerSeries M) * GN N l) :=
            isDisc_finset_sum_aux _ _ hρ fun l _ => hA_disc l
          rw [psEval_add_aux _ _ θM hρ hsum_disc
              (isDisc_poly (S.atPt (ηN N) (S.b k)) hρ) hτ,
            psEval_finset_sum_aux _ _ θM hρ (fun l _ => hA_disc l) hτ]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            exact psEval_mul_poly_aux (S.atPt (ηN N) (S.A k l)) (GN N l) θM hρ
              (isDisc_coeffPow_aux (p := p) (k := s * N) (B := Q ^ N) (hQpow_eq N)
                hρ1 (hpt.disc l)) hτ
          · exact psEval_poly_coe_aux (S.atPt (ηN N) (S.b k)) θM
        rw [hVsucc, hps]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ih l]
    intro k
    have hrootEval : psEval (GN N k) θM = (psEval (G k) θN) ^ (Q ^ N) := by
      dsimp only [GN]
      exact psEval_coeffPow_root (p := p) (k := s * N) (B := Q ^ N) (hQpow_eq N)
        hρ hρ1 (hpt.disc k) hθM_norm hθN_le (by simpa [θM] using hθN)
    have hL : V N k = psEval (GN N k) θM := hV N k
    change V N k = _
    exact hL.trans hrootEval

/-- The point `𝔞 = (η, t, z, G) ∈ 𝒦^{m+d+D}` given an embedding `κ` of power series into
`𝒦 = GaussCompletion M (h+1)` (from `exists_psToGauss`). -/
noncomputable def frobPointK (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M) (η : Fin S.m → L)
    (Gk : Fin S.D → GaussCompletion M (S.h + 1)) : Fin S.NN → GaussCompletion M (S.h + 1) :=
  Fin.append (Fin.append (fun i => gaussC M (S.h + 1) (amb.ι (η i))) (gaussVar M (S.h + 1))) Gk

/-- Hypotheses shared by the chain lemmas: an admissible point, a free ultrafilter, the
embedded columns `Gk` (images of `G` in `𝒦`, isometric on polynomial expressions), and
approximate loci `V` for `η` (in `M^m`, inside `X`) and `W` for `𝔞` (in `M^{m+d+D}`, inside
`X × 𝔸^{d+D}`). Base of negligibility: `b = q = ‖θ‖`. -/
structure LiftChainHyp (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (G : Fin S.D → PowerSeries M) (𝒰 : Ultrafilter ℕ)
    (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (V : ℕ → Set (Fin S.m → M)) (W : ℕ → Set (Fin S.NN → M)) : Prop where
  pt : IsFrobPoint S Gf amb η G
  adm : IsAdmissible S Gf amb η G
  free : (𝒰 : Filter ℕ) ≤ cofinite
  /-- `Gk = κ(G)` for an isometric ring embedding `κ : M⟨t⟩ → 𝒦` with `t ↦ t_0` (F3b-4). -/
  Gk_spec : ∃ κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1),
    (∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ = gaussC M (S.h + 1) a) ∧
    κ ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ =
      gaussVar M (S.h + 1) 0 ∧
    (∀ f, ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1) ∧
    ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩
  V_loci : IsApproxLoci (𝔽 := 𝔽) (Ω := M) (K := M) 𝒰 ‖Gf.θ‖ (fun j => amb.ι (η j))
    (S.X amb η) V
  W_loci : IsApproxLoci (𝔽 := 𝔽) (Ω := M) (K := GaussCompletion M (S.h + 1)) 𝒰 ‖Gf.θ‖
    (frobPointK S amb η Gk) {w | (fun i => w (S.ix i)) ∈ S.X amb η} W

variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-- Helper for L1b: evaluating `liftXT` at the Gauss point. -/
private lemma aeval_frobPointK_liftXT (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    MvPolynomial.aeval (frobPointK S amb η Gk) (S.liftXT P) =
      gaussPoly M (S.h + 1)
        (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (S.h + 1)) M)
          (MvPolynomial.X (0 : Fin (S.h + 1)))
          (S.atPt (fun i => amb.ι (η i)) P)) := by
  classical
  rw [show S.liftXT P = Polynomial.eval₂ (MvPolynomial.rename S.ix).toRingHom
      (MvPolynomial.X (S.itz 0)) P from rfl]
  change (MvPolynomial.aeval (frobPointK S amb η Gk)).toRingHom
    (Polynomial.eval₂ (MvPolynomial.rename S.ix).toRingHom
      (MvPolynomial.X (S.itz 0)) P) = _
  rw [Polynomial.hom_eval₂]
  have hcomp : ((MvPolynomial.aeval (frobPointK S amb η Gk)).toRingHom).comp
      (MvPolynomial.rename S.ix).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
        (fun i => gaussC M (S.h + 1) (amb.ι (η i)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
        MvPolynomial.aeval_X]
      simp [frobPointK, FrobSystem.ix]
  rw [hcomp]
  have hxpoint : (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.NN)
      (frobPointK S amb η Gk)).toRingHom
      (MvPolynomial.X (S.itz 0)) = gaussVar M (S.h + 1) 0 := by
    change MvPolynomial.aeval (R := 𝔽) (σ := Fin S.NN) (frobPointK S amb η Gk)
      (MvPolynomial.X (S.itz 0)) = gaussVar M (S.h + 1) 0
    rw [MvPolynomial.aeval_X]
    simp [frobPointK, FrobSystem.itz]
  rw [hxpoint]
  have hRHS : gaussPoly M (S.h + 1)
      (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (S.h + 1)) M)
        (MvPolynomial.X (0 : Fin (S.h + 1)))
        (S.atPt (fun i => amb.ι (η i)) P)) =
      Polynomial.eval₂ (gaussC M (S.h + 1)) (gaussVar M (S.h + 1) 0)
        (S.atPt (fun i => amb.ι (η i)) P) := by
    rw [Polynomial.hom_eval₂]
    rfl
  rw [hRHS]
  have hmap : S.atPt (fun i => amb.ι (η i)) P =
      Polynomial.map (MvPolynomial.aeval (fun i => amb.ι (η i))).toRingHom P := by
    rw [FrobSystem.atPt, Polynomial.coe_mapRingHom]
  rw [hmap, Polynomial.eval₂_map]
  have hcompC : (gaussC M (S.h + 1)).comp
      (MvPolynomial.aeval (fun i => amb.ι (η i))).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (σ := Fin S.m)
        (fun i => gaussC M (S.h + 1) (amb.ι (η i)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change gaussC M (S.h + 1)
          (MvPolynomial.aeval (fun i => amb.ι (η i)) (MvPolynomial.C a)) =
        MvPolynomial.aeval (fun i => gaussC M (S.h + 1) (amb.ι (η i)))
          (MvPolynomial.C a)
      simp only [MvPolynomial.aeval_C]
      rfl
    · intro i
      simp [MvPolynomial.aeval_X]
  rw [hcompC]

/-- Helper for L1b: `κ` sends polynomials in `t` to the corresponding Gauss polynomials. -/
private lemma kappa_poly_aux {h : ℕ}
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (h + 1) 0)
    (P : Polynomial M) :
    κ ⟨(P : PowerSeries M), isDisc_poly P zero_lt_one⟩ =
      gaussPoly M (h + 1)
        (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
          (MvPolynomial.X (0 : Fin (h + 1))) P) := by
  classical
  let f : Polynomial M →+* GaussCompletion M (h + 1) :=
    κ.comp (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))).toRingHom
  let g : Polynomial M →+* GaussCompletion M (h + 1) :=
    (gaussPoly M (h + 1)).comp
      (Polynomial.eval₂RingHom (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1))))
  have hfg : f = g := by
    apply Polynomial.ringHom_ext
    · intro a
      have hpolyC : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
          (Polynomial.C a) : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
          ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ := by
        apply Subtype.ext
        exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ))
          (Polynomial.C a)).trans (Polynomial.coe_C a)
      simp [f, g, hpolyC, hκC a, gaussC]
    · have hpolyX : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
          Polynomial.X : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
          ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ := by
        apply Subtype.ext
        rw [TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ))
          Polynomial.X, Polynomial.coe_X]
        ext b
        rw [PowerSeries.coeff_X, PowerSeries.coeff_monomial]
      simp [f, g, hpolyX, hκt, gaussVar]
  have hP := congrArg (fun φ : Polynomial M →+* GaussCompletion M (h + 1) => φ P) hfg
  have hsub : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
      ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
      ⟨(P : PowerSeries M), isDisc_poly P zero_lt_one⟩ := by
    apply Subtype.ext
    exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) P
  rw [← hsub]
  exact hP

/-- Helper for L1b: coefficient Frobenius of a polynomial series. -/
private lemma coeffFrob_coe_poly (p s : ℕ) [ExpChar M p] (P : Polynomial M) :
    coeffFrob p s (P : PowerSeries M) =
      ((P.map (iterateFrobenius M p s) : Polynomial M) : PowerSeries M) := by
  ext b
  simp [coeff_coeffFrob, Polynomial.coeff_map, iterateFrobenius_def]

/-- Helper for L1b: `MvPolynomial.map` of a univariate polynomial embedded in `(t,z)`. -/
private lemma map_iterateFrob_eval₂_C_X {h : ℕ} (p s : ℕ) [ExpChar M p]
    (P : Polynomial M) :
    MvPolynomial.map (iterateFrobenius M p s)
      (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1))) P) =
      Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1)))
        (P.map (iterateFrobenius M p s)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      rw [Polynomial.eval₂_add, map_add, Polynomial.map_add, ihP, ihQ, Polynomial.eval₂_add]
  | monomial n a =>
      simp [Polynomial.eval₂_monomial]

/-- Helper for L1b: `κ` intertwines coefficient Frobenius with the Gauss Frobenius `σ`. -/
private lemma kappa_coeffFrob_eq_sigma (h p s : ℕ) [ExpChar M p] [PerfectRing M p]
    (σ : GaussCompletion M (h + 1) →+* GaussCompletion M (h + 1))
    (hσ_poly : ∀ P : MvPolynomial (Fin (h + 1)) M,
      σ (gaussPoly M (h + 1) P) =
        gaussPoly M (h + 1) (MvPolynomial.map (iterateFrobenius M p s) P))
    (hσ_norm : ∀ x, ‖σ x‖ = ‖x‖ ^ (p ^ s))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (h + 1) 0)
    (hκnorm : ∀ f, ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1) :
    ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      σ (κ f) = κ ⟨coeffFrob p s (f : PowerSeries M),
        isDisc_coeffFrob p s le_rfl f.2⟩ := by
  classical
  haveI h1pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let fr : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →
      ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun f => ⟨coeffFrob p s (f : PowerSeries M), isDisc_coeffFrob p s le_rfl f.2⟩
  have hB1 : 1 ≤ p ^ s := Nat.one_le_pow s p (expChar_pos M p)
  have hσ_cont : Continuous σ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun y hy => ?_⟩
    have hy' : ‖y - x‖ < min 1 ε := by simpa [dist_eq_norm] using hy
    have hsub : σ (y - x) = σ y - σ x := by
      apply eq_sub_of_add_eq
      have h := σ.map_add' (y - x) x
      rw [sub_add_cancel] at h
      exact h.symm
    rw [dist_eq_norm, ← hsub, hσ_norm]
    have hpow : ‖y - x‖ ^ (p ^ s) ≤ ‖y - x‖ :=
      pow_le_of_le_one (norm_nonneg _)
        (le_of_lt (lt_of_lt_of_le hy' (min_le_left _ _)))
        (pow_pos (expChar_pos M p) s).ne'
    exact lt_of_le_of_lt hpow (lt_of_lt_of_le hy' (min_le_right _ _))
  have hκ_norm_eq : ∀ f, ‖κ f‖ = ‖f‖ := by
    intro f
    exact (hκnorm f).trans
      (TauCeti.PowerSeries.norm_eq_gaussNorm (R := M) (c := (1 : ℝ)) f).symm
  have hκ_cont : Continuous κ := by
    have hiso : Isometry κ := by
      apply Isometry.of_dist_eq
      intro f g
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : κ f - κ g = κ (f - g) := by
        symm
        apply eq_sub_of_add_eq
        have h := κ.map_add' (f - g) g
        rw [sub_add_cancel] at h
        exact h.symm
      rw [hsub, hκ_norm_eq]
    exact hiso.continuous
  have hnorm_sub : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖f‖ = discNorm 1 (f : PowerSeries M) := by
    intro f
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm (R := M) (c := (1 : ℝ)) f]
    rfl
  have hfr_norm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖fr f‖ = ‖f‖ ^ (p ^ s) := by
    intro f
    have h1 : ‖fr f‖ = discNorm 1 (coeffFrob p s (f : PowerSeries M)) := by
      rw [hnorm_sub (fr f)]
    rw [h1, discNorm_one_coeffFrob p s f.2, ← hnorm_sub f]
  have hfr_cont : Continuous fr := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun g hg => ?_⟩
    have hg' : ‖g - f‖ < min 1 ε := by simpa [dist_eq_norm] using hg
    have hsub : fr g - fr f = fr (g - f) := by
      apply Subtype.ext
      change coeffFrob p s (g : PowerSeries M) - coeffFrob p s (f : PowerSeries M) =
        coeffFrob p s ((↑(g - f) : PowerSeries M))
      rw [show (↑(g - f) : PowerSeries M) =
        (g : PowerSeries M) - (f : PowerSeries M) from rfl]
      have hmap : coeffFrob p s ((g : PowerSeries M) - (f : PowerSeries M)) =
          coeffFrob p s (g : PowerSeries M) - coeffFrob p s (f : PowerSeries M) := by
        apply eq_sub_of_add_eq
        have h := (coeffFrob p s).map_add' ((g : PowerSeries M) - (f : PowerSeries M))
          (f : PowerSeries M)
        rw [sub_add_cancel] at h
        exact h.symm
      exact hmap.symm
    rw [dist_eq_norm, hsub, hfr_norm]
    have hg1 : ‖g - f‖ < 1 := lt_of_lt_of_le hg' (min_le_left _ _)
    have hpow : ‖g - f‖ ^ (p ^ s) ≤ ‖g - f‖ :=
      pow_le_of_le_one (norm_nonneg _) (le_of_lt hg1)
        (pow_pos (expChar_pos M p) s).ne'
    exact lt_of_le_of_lt hpow (lt_of_lt_of_le hg' (min_le_right _ _))
  have hpoly : ∀ P : Polynomial M,
      σ (κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P)) =
        κ (fr (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P)) := by
    intro P
    have hsub : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
        ⟨(P : PowerSeries M), isDisc_poly P zero_lt_one⟩ := by
      apply Subtype.ext
      exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) P
    rw [hsub, kappa_poly_aux κ hκC hκt P, hσ_poly]
    rw [map_iterateFrob_eval₂_C_X p s P]
    have hfrP : fr ⟨(P : PowerSeries M), isDisc_poly P zero_lt_one⟩ =
        ⟨((P.map (iterateFrobenius M p s) : Polynomial M) : PowerSeries M),
          isDisc_poly (P.map (iterateFrobenius M p s)) zero_lt_one⟩ := by
      apply Subtype.ext
      exact coeffFrob_coe_poly p s P
    rw [hfrP, kappa_poly_aux κ hκC hκt]
  have hclosed : IsClosed {f : ↥(PowerSeries.IsRestricted.subring (R := M) 1) |
      σ (κ f) = κ (fr f)} :=
    isClosed_eq (hσ_cont.comp hκ_cont) (hκ_cont.comp hfr_cont)
  have hrange : Set.range (fun P : Polynomial M =>
      (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1))) ⊆
      {f | σ (κ f) = κ (fr f)} := by
    rintro _ ⟨P, rfl⟩
    exact hpoly P
  intro f
  have hmem : f ∈ closure (Set.range fun P : Polynomial M =>
      (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1))) := by
    have htend := TauCeti.PowerSeries.tendsto_trunc_atTop (R := M) (c := (1 : ℝ)) f
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    refine ⟨PowerSeries.trunc n (f : PowerSeries M), ?_⟩
    apply Subtype.ext
    exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) _
  exact hclosed.closure_subset_iff.mpr hrange hmem

set_option maxHeartbeats 800000 in
/-- L1b (`lem:orbit`, first identity, in norm form). For `P` over `𝔽`,
`‖(P ∘ Φ)(𝔞)‖ = ‖P(𝔞)‖^Q` (since `Φ(𝔞) = σ(𝔞)`, using `exists_gaussFrob`). -/
theorem norm_aeval_Phi (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (P : MvPolynomial (Fin S.NN) 𝔽) :
    ‖aeval (frobPointK S amb η Gk) (aeval S.PhiPoly P)‖ =
      ‖aeval (frobPointK S amb η Gk) P‖ ^ Fintype.card 𝔽 := by
  classical
  let Q : ℕ := Fintype.card 𝔽
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Q = p ^ s := by simpa [Q, s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  haveI : PerfectRing M p := by
    haveI : PerfectField M := IsAlgClosed.perfectField M
    infer_instance
  obtain ⟨σ, hσ_poly, hσ_norm_raw, -⟩ := exists_gaussFrob (K := M) p (S.h + 1) s
  have hσ_norm : ∀ x, ‖σ x‖ = ‖x‖ ^ (p ^ s) := fun x => hσ_norm_raw x
  obtain ⟨κ, hκC, hκt, hκnorm, hκG⟩ := H.Gk_spec
  have hσgC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ (p ^ s)) := by
    intro a
    have h := hσ_poly (MvPolynomial.C a)
    simpa [gaussC, iterateFrobenius_def] using h
  have hfix_coeff : ∀ c : 𝔽, σ (algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c) =
      algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c := by
    intro c
    have hfixM : (algebraMap 𝔽 M c) ^ (p ^ s) = algebraMap 𝔽 M c := by
      rw [← hqcard', ← map_pow]
      exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card c)
    have h1 : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1, hσgC, hfixM]
  have hσ_gVar : ∀ j, σ (gaussVar M (S.h + 1) j) = gaussVar M (S.h + 1) j := by
    intro j
    have h := hσ_poly (MvPolynomial.X j)
    simpa [gaussVar] using h
  have hcoords : ∀ i : Fin S.NN,
      MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly i) =
        σ (frobPointK S amb η Gk i) := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly (S.ix j)) =
          σ (frobPointK S amb η Gk (S.ix j))
        have hphi : S.PhiPoly (S.ix j) = MvPolynomial.X (S.ix j) ^ Q := by
          simp [FrobSystem.PhiPoly, FrobSystem.ix, Q]
        have hpoint : frobPointK S amb η Gk (S.ix j) =
            gaussC M (S.h + 1) (amb.ι (η j)) := by
          simp [frobPointK, FrobSystem.ix]
        rw [hphi, map_pow, MvPolynomial.aeval_X, hpoint, hσgC, map_pow, hqcard']
      · change MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly (S.itz t)) =
          σ (frobPointK S amb η Gk (S.itz t))
        have hphi : S.PhiPoly (S.itz t) = MvPolynomial.X (S.itz t) := by
          simp [FrobSystem.PhiPoly, FrobSystem.itz]
        have hpoint : frobPointK S amb η Gk (S.itz t) =
            gaussVar M (S.h + 1) t := by
          simp [frobPointK, FrobSystem.itz]
        rw [hphi, MvPolynomial.aeval_X, hpoint, hσ_gVar t]
    · change MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly (S.iY k)) =
        σ (frobPointK S amb η Gk (S.iY k))
      have hpointY : frobPointK S amb η Gk (S.iY k) = Gk k := by
        simp [frobPointK, FrobSystem.iY]
      rw [hpointY]
      have hphi : S.PhiPoly (S.iY k) =
          ∑ l, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l) + S.liftXT (S.b k) := by
        simp [FrobSystem.PhiPoly, FrobSystem.iY]
      let gElem : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
        fun l => ⟨G l, Classical.choose (hκG l)⟩
      have hGk_eq : ∀ l, Gk l = κ (gElem l) := fun l => Classical.choose_spec (hκG l)
      let PA : Fin S.D → Polynomial M :=
        fun l => S.atPt (fun i => amb.ι (η i)) (S.A k l)
      let Pb : Polynomial M := S.atPt (fun i => amb.ι (η i)) (S.b k)
      let elemA : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
        fun l => ⟨(PA l : PowerSeries M), isDisc_poly (PA l) zero_lt_one⟩
      let elemB : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
        ⟨(Pb : PowerSeries M), isDisc_poly Pb zero_lt_one⟩
      let elemFrob : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
        ⟨coeffFrob p s (G k), isDisc_coeffFrob p s le_rfl (gElem k).2⟩
      have hκ_elemA : ∀ l, κ (elemA l) =
          MvPolynomial.aeval (frobPointK S amb η Gk) (S.liftXT (S.A k l)) := by
        intro l
        rw [aeval_frobPointK_liftXT S amb η Gk (S.A k l)]
        exact kappa_poly_aux κ hκC hκt (PA l)
      have hκ_elemB : κ elemB =
          MvPolynomial.aeval (frobPointK S amb η Gk) (S.liftXT (S.b k)) := by
        rw [aeval_frobPointK_liftXT S amb η Gk (S.b k)]
        exact kappa_poly_aux κ hκC hκt Pb
      have hdiff : coeffFrob p s (G k) =
          ∑ l, ((S.atPt (fun i => amb.ι (η i)) (S.A k l) : Polynomial M) : PowerSeries M) * G l +
            ((S.atPt (fun i => amb.ι (η i)) (S.b k) : Polynomial M) : PowerSeries M) := by
        rw [← coeffPow_eq_coeffFrob_aux (M := M) (p := p) (k := s) (B := Q) hqcard']
        exact H.pt.diff k
      have helem_eq : elemFrob = (∑ l, elemA l * gElem l) + elemB := by
        apply Subtype.ext
        change coeffFrob p s (G k) =
          (((∑ l, elemA l * gElem l) + elemB :
            ↥(PowerSeries.IsRestricted.subring (R := M) 1)) : PowerSeries M)
        rw [hdiff]
        simp [elemA, elemB, gElem, PA, Pb]
      have hsum_map : ∀ s' : Finset (Fin S.D),
          κ (∑ l ∈ s', elemA l * gElem l) =
            ∑ l ∈ s', κ (elemA l) * κ (gElem l) := by
        intro s'
        induction s' using Finset.induction_on with
        | empty =>
            exact κ.map_zero'
        | insert a s' ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have h := κ.map_add' (elemA a * gElem a) (∑ l ∈ s', elemA l * gElem l)
            calc κ (elemA a * gElem a + ∑ l ∈ s', elemA l * gElem l)
                = κ (elemA a * gElem a) + κ (∑ l ∈ s', elemA l * gElem l) := h
              _ = κ (elemA a) * κ (gElem a) +
                    ∑ l ∈ s', κ (elemA l) * κ (gElem l) := by
                    rw [show κ (elemA a * gElem a) = κ (elemA a) * κ (gElem a) from
                      κ.map_mul' (elemA a) (gElem a), ih]
      calc MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly (S.iY k))
          = ∑ l, MvPolynomial.aeval (frobPointK S amb η Gk) (S.liftXT (S.A k l)) * Gk l +
              MvPolynomial.aeval (frobPointK S amb η Gk) (S.liftXT (S.b k)) := by
            rw [hphi]
            simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X]
            simp [frobPointK, FrobSystem.iY]
        _ = ∑ l, κ (elemA l) * κ (gElem l) + κ elemB := by
            simp only [← hGk_eq, ← hκ_elemA, ← hκ_elemB]
        _ = κ ((∑ l, elemA l * gElem l) + elemB) := by
            rw [show κ ((∑ l, elemA l * gElem l) + elemB) =
                κ (∑ l, elemA l * gElem l) + κ elemB from
              κ.map_add' (∑ l, elemA l * gElem l) elemB]
            rw [hsum_map Finset.univ]
        _ = κ elemFrob := by rw [helem_eq]
        _ = σ (κ (gElem k)) := by
            have hk := kappa_coeffFrob_eq_sigma (M := M) (h := S.h) (p := p) (s := s)
              (σ := σ) (κ := κ) hσ_poly hσ_norm hκC hκt hκnorm (gElem k)
            simpa only [elemFrob] using hk.symm
        _ = σ (Gk k) := congrArg σ (hGk_eq k).symm
  have haeval_eq : ∀ (P : MvPolynomial (Fin S.NN) 𝔽),
      MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly P) =
        σ (MvPolynomial.aeval (frobPointK S amb η Gk) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
        simp [MvPolynomial.aeval_C, hfix_coeff a]
    | add P Q' ihP ihQ =>
        have h1 : MvPolynomial.aeval S.PhiPoly (P + Q') =
            MvPolynomial.aeval S.PhiPoly P + MvPolynomial.aeval S.PhiPoly Q' :=
          (MvPolynomial.aeval S.PhiPoly).map_add' P Q'
        have h2 := (MvPolynomial.aeval (frobPointK S amb η Gk)).map_add'
          (MvPolynomial.aeval S.PhiPoly P) (MvPolynomial.aeval S.PhiPoly Q')
        have h3 := (MvPolynomial.aeval (frobPointK S amb η Gk)).map_add' P Q'
        have h4 := σ.map_add' (MvPolynomial.aeval (frobPointK S amb η Gk) P)
          (MvPolynomial.aeval (frobPointK S amb η Gk) Q')
        calc MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly (P + Q'))
            = MvPolynomial.aeval (frobPointK S amb η Gk)
                (MvPolynomial.aeval S.PhiPoly P + MvPolynomial.aeval S.PhiPoly Q') := by
                rw [h1]
          _ = MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly P) +
                MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly Q') := h2
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) P) +
                σ (MvPolynomial.aeval (frobPointK S amb η Gk) Q') := by rw [ihP, ihQ]
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) P +
                MvPolynomial.aeval (frobPointK S amb η Gk) Q') := h4.symm
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) (P + Q')) :=
                congrArg σ h3.symm
    | mul_X P i ih =>
        let Xi : MvPolynomial (Fin S.NN) 𝔽 := MvPolynomial.X i
        have hXi : MvPolynomial.aeval S.PhiPoly Xi = S.PhiPoly i := MvPolynomial.aeval_X _ i
        have hXi' : MvPolynomial.aeval (frobPointK S amb η Gk) Xi =
            frobPointK S amb η Gk i := MvPolynomial.aeval_X _ i
        have h1 : MvPolynomial.aeval S.PhiPoly (P * Xi) =
            MvPolynomial.aeval S.PhiPoly P * MvPolynomial.aeval S.PhiPoly Xi :=
          (MvPolynomial.aeval S.PhiPoly).map_mul' P Xi
        have h2 : MvPolynomial.aeval (frobPointK S amb η Gk)
              (MvPolynomial.aeval S.PhiPoly P * MvPolynomial.aeval S.PhiPoly Xi) =
            MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly P) *
              MvPolynomial.aeval (frobPointK S amb η Gk)
                (MvPolynomial.aeval S.PhiPoly Xi) :=
          (MvPolynomial.aeval (frobPointK S amb η Gk)).map_mul'
            (MvPolynomial.aeval S.PhiPoly P) (MvPolynomial.aeval S.PhiPoly Xi)
        have h3 : MvPolynomial.aeval (frobPointK S amb η Gk) (P * Xi) =
            MvPolynomial.aeval (frobPointK S amb η Gk) P *
              MvPolynomial.aeval (frobPointK S amb η Gk) Xi :=
          (MvPolynomial.aeval (frobPointK S amb η Gk)).map_mul' P Xi
        have h4 : σ (MvPolynomial.aeval (frobPointK S amb η Gk) P *
              MvPolynomial.aeval (frobPointK S amb η Gk) Xi) =
            σ (MvPolynomial.aeval (frobPointK S amb η Gk) P) *
              σ (MvPolynomial.aeval (frobPointK S amb η Gk) Xi) :=
          σ.map_mul' (MvPolynomial.aeval (frobPointK S amb η Gk) P)
            (MvPolynomial.aeval (frobPointK S amb η Gk) Xi)
        have h4b : σ (MvPolynomial.aeval (frobPointK S amb η Gk) P *
              frobPointK S amb η Gk i) =
            σ (MvPolynomial.aeval (frobPointK S amb η Gk) P) *
              σ (frobPointK S amb η Gk i) :=
          σ.map_mul' (MvPolynomial.aeval (frobPointK S amb η Gk) P)
            (frobPointK S amb η Gk i)
        have h3' : MvPolynomial.aeval (frobPointK S amb η Gk) (P * Xi) =
            MvPolynomial.aeval (frobPointK S amb η Gk) P *
              frobPointK S amb η Gk i := by
          rw [h3, hXi']
        change MvPolynomial.aeval (frobPointK S amb η Gk)
              (MvPolynomial.aeval S.PhiPoly (P * Xi)) =
            σ (MvPolynomial.aeval (frobPointK S amb η Gk) (P * Xi))
        calc MvPolynomial.aeval (frobPointK S amb η Gk)
              (MvPolynomial.aeval S.PhiPoly (P * Xi))
            = MvPolynomial.aeval (frobPointK S amb η Gk)
                (MvPolynomial.aeval S.PhiPoly P * MvPolynomial.aeval S.PhiPoly Xi) := by
                rw [h1]
          _ = MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly P) *
                MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly Xi) := h2
          _ = MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.aeval S.PhiPoly P) *
                MvPolynomial.aeval (frobPointK S amb η Gk) (S.PhiPoly i) := by
                rw [hXi]
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) P) *
                σ (frobPointK S amb η Gk i) := by rw [ih, hcoords i]
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) P *
                frobPointK S amb η Gk i) := h4b.symm
          _ = σ (MvPolynomial.aeval (frobPointK S amb η Gk) (P * Xi)) :=
                congrArg σ h3'.symm
  rw [haeval_eq P, hσ_norm]
  change ‖MvPolynomial.aeval (frobPointK S amb η Gk) P‖ ^ (p ^ s) =
    ‖MvPolynomial.aeval (frobPointK S amb η Gk) P‖ ^ Q
  rw [← hqcard']

/-- Helper for L2: evaluating the `x`-block renamed into the full variable set. -/
private lemma aeval_frobPointK_rename_ix (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (f : MvPolynomial (Fin S.m) 𝔽) :
    MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.rename S.ix f) =
      gaussC M (S.h + 1) (MvPolynomial.aeval (fun i => amb.ι (η i)) f) := by
  classical
  let Lmap : MvPolynomial (Fin S.m) 𝔽 →+* GaussCompletion M (S.h + 1) :=
    (MvPolynomial.aeval (frobPointK S amb η Gk)).toRingHom.comp
      (MvPolynomial.rename S.ix).toRingHom
  let Rmap : MvPolynomial (Fin S.m) 𝔽 →+* GaussCompletion M (S.h + 1) :=
    (gaussC M (S.h + 1)).comp
      (MvPolynomial.aeval (fun i => amb.ι (η i))).toRingHom
  have hLR : Lmap = Rmap := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval (frobPointK S amb η Gk)
          (MvPolynomial.rename S.ix (MvPolynomial.C a)) =
        gaussC M (S.h + 1) (MvPolynomial.aeval (fun i => amb.ι (η i))
          (MvPolynomial.C a))
      simp only [MvPolynomial.rename_C, MvPolynomial.aeval_C, gaussC]
      rfl
    · intro i
      change MvPolynomial.aeval (frobPointK S amb η Gk)
          (MvPolynomial.rename S.ix (MvPolynomial.X i)) =
        gaussC M (S.h + 1) (MvPolynomial.aeval (fun i => amb.ι (η i))
          (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp [frobPointK, FrobSystem.ix]
  exact RingHom.congr_fun hLR f

private lemma norm_aeval_frobPointK_rename_ix (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (f : MvPolynomial (Fin S.m) 𝔽) :
    ‖MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.rename S.ix f)‖ =
      ‖MvPolynomial.aeval (fun i => amb.ι (η i)) f‖ := by
  rw [aeval_frobPointK_rename_ix, norm_gaussC]

private lemma totalDegree_rename_ix_le (S : FrobSystem 𝔽) (f : MvPolynomial (Fin S.m) 𝔽) :
    (MvPolynomial.rename S.ix f).totalDegree ≤ f.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ _

/-- Evaluate the `(x,t,z)` block of a polynomial at the Gauss point by first substituting `η` in
the `x` variables and retaining the `t,z` variables as a Gauss polynomial. -/
private lemma aeval_frobPointK_rename_castAdd (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.aeval (frobPointK S amb η Gk) (MvPolynomial.rename (Fin.castAdd S.D) P) =
      gaussPoly M (S.h + 1)
        (MvPolynomial.aeval
          (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P) := by
  classical
  let r : Fin (S.m + (S.h + 1)) → MvPolynomial (Fin (S.h + 1)) M :=
    Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X
  let Lmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      GaussCompletion M (S.h + 1) :=
    (MvPolynomial.aeval (frobPointK S amb η Gk)).toRingHom.comp
      (MvPolynomial.rename (Fin.castAdd S.D)).toRingHom
  let Rmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      GaussCompletion M (S.h + 1) :=
    (gaussPoly M (S.h + 1)).comp (MvPolynomial.aeval (R := 𝔽) r).toRingHom
  have hLR : Lmap = Rmap := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.aeval (frobPointK S amb η Gk)
          (MvPolynomial.rename (Fin.castAdd S.D) (MvPolynomial.C a)) =
        gaussPoly M (S.h + 1) (MvPolynomial.aeval (R := 𝔽) r (MvPolynomial.C a))
      simp only [MvPolynomial.rename_C, MvPolynomial.aeval_C]
      rw [MvPolynomial.algebraMap_apply]
      rw [IsScalarTower.algebraMap_apply 𝔽 M (GaussCompletion M (S.h + 1)) a]
      rfl
    · intro i
      change MvPolynomial.aeval (frobPointK S amb η Gk)
          (MvPolynomial.rename (Fin.castAdd S.D) (MvPolynomial.X i)) =
        gaussPoly M (S.h + 1) (MvPolynomial.aeval (R := 𝔽) r (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [frobPointK, FrobSystem.ix, FrobSystem.itz, r, gaussC]
      · simp [frobPointK, FrobSystem.ix, FrobSystem.itz, r, gaussVar]
  exact RingHom.congr_fun hLR P

/-- Every coefficient of the substituted `t,z` polynomial is bounded by the full evaluation at
the Gauss point. -/
private lemma norm_coeff_aeval_xt_le (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (Gk : Fin S.D → GaussCompletion M (S.h + 1))
    (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) (μ : Fin (S.h + 1) →₀ ℕ) :
    ‖(MvPolynomial.aeval
        (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P).coeff μ‖ ≤
      ‖MvPolynomial.aeval (frobPointK S amb η Gk)
        (MvPolynomial.rename (Fin.castAdd S.D) P)‖ := by
  rw [aeval_frobPointK_rename_castAdd]
  calc _ ≤ gaussNormMv
        (MvPolynomial.aeval
          (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P) :=
        norm_coeff_le_gaussNormMv _ _
    _ = ‖gaussPoly M (S.h + 1)
        (MvPolynomial.aeval
          (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P)‖ :=
        (norm_gaussPoly _).symm

/-- Reorganize a polynomial in `(x,t,z)` as a polynomial in `x` whose coefficients are
polynomials in `(t,z)`. -/
private noncomputable def splitXTPoly (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽) :=
  MvPolynomial.sumAlgEquiv 𝔽 (Fin S.m) (Fin (S.h + 1))
    (MvPolynomial.rename (finSumFinEquiv (m := S.m) (n := S.h + 1)).symm P)

set_option maxHeartbeats 800000 in
/-- Evaluating the split polynomial at `η` in `x` gives the same polynomial as the inner block
substitution used in the Gauss bridge. -/
private lemma eval_splitXTPoly (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (amb.ι (η i))) (splitXTPoly S P) =
    MvPolynomial.aeval
      (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P := by
  classical
  let ψ : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽) →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (amb.ι (η i)))
  let left : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    ψ.comp ((MvPolynomial.sumAlgEquiv 𝔽 (Fin S.m) (Fin (S.h + 1))).toRingHom.comp
      (MvPolynomial.rename (finSumFinEquiv (m := S.m) (n := S.h + 1)).symm).toRingHom)
  let right : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    (MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i)))
      MvPolynomial.X)).toRingHom
  have hlr : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [left, right, ψ, splitXTPoly, MvPolynomial.sumAlgEquiv_C_inl,
        MvPolynomial.rename_C, MvPolynomial.algebraMap_apply]
    · intro i
      change ψ (MvPolynomial.sumAlgEquiv 𝔽 (Fin S.m) (Fin (S.h + 1))
        (MvPolynomial.rename (finSumFinEquiv (m := S.m) (n := S.h + 1)).symm (MvPolynomial.X i))) = _
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [ψ, right, MvPolynomial.sumAlgEquiv_X_inl,
          finSumFinEquiv_symm_apply_castAdd, Fin.addCases_left]
      · simp [ψ, right, MvPolynomial.sumAlgEquiv_X_inr,
          finSumFinEquiv_symm_apply_natAdd, Fin.addCases_right]
  exact RingHom.congr_fun hlr P


set_option maxHeartbeats 800000 in
/-- Evaluating the split polynomial at an `x` point equals substituting that point in the original polynomial. -/
private lemma eval_splitXTPoly_at (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (x i)) (splitXTPoly S P) =
    MvPolynomial.aeval
      (Fin.addCases (fun i => MvPolynomial.C (x i)) MvPolynomial.X) P := by
  classical
  let ψ : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽) →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (x i))
  let left : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    ψ.comp ((MvPolynomial.sumAlgEquiv 𝔽 (Fin S.m) (Fin (S.h + 1))).toRingHom.comp
      (MvPolynomial.rename (finSumFinEquiv (m := S.m) (n := S.h + 1)).symm).toRingHom)
  let right : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) M :=
    (MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.C (x i))
      MvPolynomial.X)).toRingHom
  have hlr : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [left, right, ψ, splitXTPoly, MvPolynomial.sumAlgEquiv_C_inl,
        MvPolynomial.rename_C, MvPolynomial.algebraMap_apply]
    · intro i
      change ψ (MvPolynomial.sumAlgEquiv 𝔽 (Fin S.m) (Fin (S.h + 1))
        (MvPolynomial.rename (finSumFinEquiv (m := S.m) (n := S.h + 1)).symm (MvPolynomial.X i))) = _
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · simp [ψ, right, MvPolynomial.sumAlgEquiv_X_inl,
          finSumFinEquiv_symm_apply_castAdd, Fin.addCases_left]
      · simp [ψ, right, MvPolynomial.sumAlgEquiv_X_inr,
          finSumFinEquiv_symm_apply_natAdd, Fin.addCases_right]
  exact RingHom.congr_fun hlr P


/-- The `x`-block polynomial obtained by extracting a fixed `(t,z)` coefficient from the split
polynomial. -/
private noncomputable def splitXTcoeff (S : FrobSystem 𝔽)
    (p : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽))
    (μ : Fin (S.h + 1) →₀ ℕ) : MvPolynomial (Fin S.m) 𝔽 :=
  ∑ α ∈ p.support, MvPolynomial.monomial α ((p.coeff α).coeff μ)

private lemma coeff_eval₂_splitXT_at (S : FrobSystem 𝔽)
    (x : Fin S.m → M)
    (p : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽))
    (μ : Fin (S.h + 1) →₀ ℕ) :
    (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (x i)) p).coeff μ =
      MvPolynomial.aeval x (splitXTcoeff S p μ) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.coeff_sum]
  unfold splitXTcoeff
  rw [MvPolynomial.aeval_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.aeval_monomial]
  have hprod : α.prod (fun a e => MvPolynomial.C (σ := Fin (S.h + 1))
        (x a) ^ e) =
      MvPolynomial.C (σ := Fin (S.h + 1))
        (α.prod (fun a e => x a ^ e)) := by
    change (α.support.prod fun a => MvPolynomial.C (σ := Fin (S.h + 1))
        (x a) ^ α a) =
      MvPolynomial.C (σ := Fin (S.h + 1))
        (α.support.prod fun a => x a ^ α a)
    calc ∏ a ∈ α.support, MvPolynomial.C (σ := Fin (S.h + 1)) (x a) ^ α a
        = ∏ a ∈ α.support, MvPolynomial.C (σ := Fin (S.h + 1)) ((x a) ^ α a) := by simp
      _ = MvPolynomial.C (σ := Fin (S.h + 1))
            (∏ a ∈ α.support, (x a) ^ α a) := by rw [map_prod]
  rw [hprod, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  ring

private lemma coeff_eval₂_splitXT (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L)
    (p : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽))
    (μ : Fin (S.h + 1) →₀ ℕ) :
    (MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M))
      (fun i => MvPolynomial.C (amb.ι (η i))) p).coeff μ =
      MvPolynomial.aeval (fun i => amb.ι (η i)) (splitXTcoeff S p μ) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.coeff_sum]
  unfold splitXTcoeff
  rw [MvPolynomial.aeval_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.aeval_monomial]
  have hprod : α.prod (fun a e => MvPolynomial.C (σ := Fin (S.h + 1))
        (amb.ι (η a)) ^ e) =
      MvPolynomial.C (σ := Fin (S.h + 1))
        (α.prod (fun a e => amb.ι (η a) ^ e)) := by
    change (α.support.prod fun a => MvPolynomial.C (σ := Fin (S.h + 1))
        (amb.ι (η a)) ^ α a) =
      MvPolynomial.C (σ := Fin (S.h + 1))
        (α.support.prod fun a => amb.ι (η a) ^ α a)
    calc ∏ a ∈ α.support, MvPolynomial.C (σ := Fin (S.h + 1))
            (amb.ι (η a)) ^ α a
        = ∏ a ∈ α.support, MvPolynomial.C (σ := Fin (S.h + 1))
            ((amb.ι (η a)) ^ α a) := by simp
      _ = MvPolynomial.C (σ := Fin (S.h + 1))
            (∏ a ∈ α.support, (amb.ι (η a)) ^ α a) := by rw [map_prod]
  rw [hprod, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  ring



private lemma sumAlgEquiv_monomial_split {σ τ : Type*} (d : σ ⊕ τ →₀ ℕ) (a : 𝔽) :
    MvPolynomial.sumAlgEquiv 𝔽 σ τ (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn)
        (MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) a) := by
  classical
  let dl := d.comapDomain Sum.inl Sum.inl_injective.injOn
  let dr := d.comapDomain Sum.inr Sum.inr_injective.injOn
  have hd : d = dl.sumElim dr := (Finsupp.comapDomain_sumElim_comapDomain d).symm
  rw [hd, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  simp only [map_mul, MvPolynomial.sumAlgEquiv_C_inl, Finsupp.prod_sumElim,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
  simp [dl, dr, MvPolynomial.monomial_eq, Finsupp.prod]
  ring

private lemma sumAlgEquiv_coeff_coeff {σ τ : Type*}
    (P : MvPolynomial (σ ⊕ τ) 𝔽) (α : σ →₀ ℕ) (μ : τ →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv 𝔽 σ τ P).coeff α).coeff μ = P.coeff (α.sumElim μ) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [sumAlgEquiv_monomial_split]
      have hdeq : d = α.sumElim μ ↔
          d.comapDomain Sum.inl Sum.inl_injective.injOn = α ∧
          d.comapDomain Sum.inr Sum.inr_injective.injOn = μ := by
        constructor
        · intro hd
          subst d
          constructor <;> ext i <;> simp
        · rintro ⟨hl, hr⟩
          have hd := Finsupp.comapDomain_sumElim_comapDomain d
          rw [hl, hr] at hd
          exact hd.symm
      simp [MvPolynomial.coeff_monomial, hdeq]
      split_ifs <;> simp_all
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.coeff_add, hp, hq]

private lemma totalDegree_sumAlgEquiv_le {σ τ : Type*}
    (P : MvPolynomial (σ ⊕ τ) 𝔽) :
    (MvPolynomial.sumAlgEquiv 𝔽 σ τ P).totalDegree ≤ P.totalDegree := by
  classical
  let p := MvPolynomial.sumAlgEquiv 𝔽 σ τ P
  apply Finset.sup_le
  intro α hα
  have hcoeff : p.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hcoeff
  have hPcoeff : P.coeff (α.sumElim μ) ≠ 0 := by
    rw [← sumAlgEquiv_coeff_coeff]
    exact MvPolynomial.mem_support_iff.mp hμ
  have hPmem : α.sumElim μ ∈ P.support := MvPolynomial.mem_support_iff.mpr hPcoeff
  have hsum : α.sum (fun _ e => e) + μ.sum (fun _ e => e) =
      (α.sumElim μ).sum (fun _ e => e) := by
    classical
    simp [Finsupp.sum, Finsupp.sumElim]
  have hαle : α.sum (fun _ e => e) ≤ (α.sumElim μ).sum (fun _ e => e) := by
    rw [← hsum]
    exact Nat.le_add_right _ _
  exact hαle.trans (MvPolynomial.le_totalDegree hPmem)

/-- Extracting a fixed `(t,z)` coefficient from the split polynomial cannot increase its
`x`-degree. -/
private lemma totalDegree_splitXTcoeff_le (S : FrobSystem 𝔽)
    (p : MvPolynomial (Fin S.m) (MvPolynomial (Fin (S.h + 1)) 𝔽))
    (μ : Fin (S.h + 1) →₀ ℕ) :
    (splitXTcoeff S p μ).totalDegree ≤ p.totalDegree := by
  classical
  unfold splitXTcoeff
  have hsum (s : Finset (Fin S.m →₀ ℕ))
      (f : (Fin S.m →₀ ℕ) → MvPolynomial (Fin S.m) 𝔽) :
      (∑ α ∈ s, f α).totalDegree ≤ s.sup fun α => (f α).totalDegree := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
  refine (hsum p.support _).trans ?_
  refine Finset.sup_le fun α hα => ?_
  calc (MvPolynomial.monomial α ((p.coeff α).coeff μ)).totalDegree
      ≤ α.sum (fun _ e => e) := MvPolynomial.totalDegree_monomial_le _ _
    _ ≤ p.totalDegree := by
      exact Finset.le_sup (f := fun d => d.sum fun _ e => e) hα

private lemma totalDegree_splitXTPoly_le (S : FrobSystem 𝔽)
    (Q : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    (splitXTPoly S Q).totalDegree ≤ Q.totalDegree := by
  unfold splitXTPoly
  exact (totalDegree_sumAlgEquiv_le _).trans (MvPolynomial.totalDegree_rename_le _ Q)

/-- Coefficients of the Gauss-substituted polynomial are evaluations at `η` of the corresponding
`x`-block coefficient polynomials. -/
private lemma coeff_aeval_xt_eq (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (μ : Fin (S.h + 1) →₀ ℕ) :
    (MvPolynomial.aeval
      (Fin.addCases (fun i => MvPolynomial.C (amb.ι (η i))) MvPolynomial.X) P).coeff μ =
      MvPolynomial.aeval (fun i => amb.ι (η i))
        (splitXTcoeff S (splitXTPoly S P) μ) := by
  rw [← eval_splitXTPoly, coeff_eval₂_splitXT]


/-- Helper for L2: a uniform degree bound for the coordinates of `Φ`. -/
private lemma exists_totalDegree_PhiPoly_le (S : FrobSystem 𝔽) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ i : Fin S.NN, (S.PhiPoly i).totalDegree ≤ C := by
  classical
  let C : ℕ := max 1 ((Finset.univ : Finset (Fin S.NN)).sup fun i => (S.PhiPoly i).totalDegree)
  refine ⟨C, le_max_left _ _, fun i => ?_⟩
  exact (Finset.le_sup (f := fun i => (S.PhiPoly i).totalDegree)
    (Finset.mem_univ i)).trans (le_max_right _ _)

private lemma negligible_of_nonneg_le {b : ℝ} {𝒰 : Ultrafilter ℕ} {c d : ℕ → ℝ}
    (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hcd : ∀ ℓ, c ℓ ≤ d ℓ) (hd : Negligible 𝒰 b d) :
    Negligible 𝒰 b c := by
  intro C
  exact (hd C).mono fun ℓ hℓ => (hcd ℓ).trans hℓ

private lemma negligible_pow {b : ℝ} (hb : 1 < b) {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ}
    (hc0 : ∀ ℓ, 0 ≤ c ℓ) (k : ℕ) (hk : 1 ≤ k) (hc : Negligible 𝒰 b c) :
    Negligible 𝒰 b (fun ℓ => (c ℓ) ^ k) := by
  intro C
  filter_upwards [hc C] with ℓ hℓ
  have hle1 : b ^ (-((ℓ : ℝ) ^ C)) ≤ 1 := by
    rw [← Real.rpow_zero]
    exact Real.rpow_le_rpow_of_exponent_le hb.le
      (neg_nonpos.mpr (pow_nonneg (Nat.cast_nonneg ℓ) C))
  have hc_le1 : c ℓ ≤ 1 := hℓ.trans hle1
  exact (pow_le_of_le_one (hc0 ℓ) hc_le1 (by omega : k ≠ 0)).trans hℓ

/-- Helper for L2: an `𝔽`-closed set of degree at most `C` is cut out by `𝔽`-polynomials
of degree at most `C`. -/
private lemma exists_vanishing_poly_of_not_mem [PerfectField 𝔽] {V : Set (Fin S.m → M)}
    (hV : Var.IsClosedOver 𝔽 M V) {C : ℕ}
    (hdeg : Var.deg V ≤ ((C : ℕ) : ℕ∞)) {x : Fin S.m → M} (hx : x ∉ V) :
    ∃ f : MvPolynomial (Fin S.m) 𝔽,
      f ∈ vanishingIdeal 𝔽 V ∧ f.totalDegree ≤ C ∧ MvPolynomial.aeval x f ≠ 0 := by
  have hfin : Var.deg V ≠ ⊤ := by
    intro htop
    rw [htop] at hdeg
    exact not_le_of_gt (WithTop.coe_lt_top C) hdeg
  have hVeq := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) hV hfin
  rw [hVeq] at hx
  rw [MvPolynomial.zeroLocus_span] at hx
  change ¬ (∀ f ∈ {f ∈ (vanishingIdeal 𝔽 V : Set (MvPolynomial (Fin S.m) 𝔽)) |
      (f.totalDegree : ℕ∞) ≤ Var.deg V}, MvPolynomial.aeval x f = 0) at hx
  push_neg at hx
  obtain ⟨f, hf, hfx⟩ := hx
  refine ⟨f, hf.1, ?_, hfx⟩
  have hle : (f.totalDegree : ℕ∞) ≤ ((C : ℕ) : ℕ∞) := hf.2.trans hdeg
  exact WithTop.coe_le_coe.mp hle

set_option maxHeartbeats 800000 in
/-- Helper for L2: even using the local `PerfectField` argument directly. -/
private lemma eventually_W_x_mem_V [PerfectField 𝔽]
    (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ := by
  classical
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  obtain ⟨Cv, hdegV⟩ := H.V_loci.deg
  obtain ⟨ε, hεneg, hsmall⟩ := H.V_loci.small Cv
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  have hnot' : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∃ w : Fin S.NN → M, w ∈ W ℓ ∧ ¬ ((fun i => w (S.ix i)) ∈ V ℓ) := by
    filter_upwards [hnot] with ℓ hℓ
    push_neg at hℓ
    exact hℓ
  have hgoodV : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) := by
    filter_upwards [H.V_loci.irred, hdegV] with ℓ hirr hdeg
    exact ⟨hirr, hdeg⟩
  have hcomb : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞)) ∧
        (∃ w : Fin S.NN → M, w ∈ W ℓ ∧ ¬ ((fun i => w (S.ix i)) ∈ V ℓ)) := by
    filter_upwards [hgoodV, hnot'] with ℓ h1 h2
    exact ⟨h1, h2⟩
  let witness : ℕ → Fin S.NN → M := fun ℓ =>
    if h : (Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞)) ∧
        (∃ w : Fin S.NN → M, w ∈ W ℓ ∧ ¬ ((fun i => w (S.ix i)) ∈ V ℓ)) then
      Classical.choose h.2
    else fun _ => 0
  have hwit : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ((Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞)) ∧
        witness ℓ ∈ W ℓ ∧ ¬ ((fun i => witness ℓ (S.ix i)) ∈ V ℓ)) := by
    filter_upwards [hcomb] with ℓ hℓ
    have hspec := Classical.choose_spec hℓ.2
    have hdef : witness ℓ = Classical.choose hℓ.2 := by
      dsimp only [witness]
      exact dif_pos hℓ
    rw [hdef]
    exact ⟨hℓ.1, hspec.1, hspec.2⟩
  let f : ℕ → MvPolynomial (Fin S.m) 𝔽 := fun ℓ =>
    if h : (Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞)) ∧
        witness ℓ ∈ W ℓ ∧ ¬ ((fun i => witness ℓ (S.ix i)) ∈ V ℓ) then
      Classical.choose (exists_vanishing_poly_of_not_mem (S := S)
        h.1.1.1 h.1.2 h.2.2)
    else 0
  have hf : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      f ℓ ∈ vanishingIdeal 𝔽 (V ℓ) ∧ (f ℓ).totalDegree ≤ ℓ ^ Cv ∧
        MvPolynomial.aeval (fun i => witness ℓ (S.ix i)) (f ℓ) ≠ 0 := by
    filter_upwards [hwit] with ℓ hℓ
    have hspec := Classical.choose_spec (exists_vanishing_poly_of_not_mem (S := S)
      hℓ.1.1.1 hℓ.1.2 hℓ.2.2)
    have hdef : f ℓ = Classical.choose (exists_vanishing_poly_of_not_mem (S := S)
      hℓ.1.1.1 hℓ.1.2 hℓ.2.2) := by
      dsimp only [f]
      exact dif_pos hℓ
    rw [hdef]
    exact hspec
  let P : ℕ → MvPolynomial (Fin S.NN) 𝔽 := fun ℓ => MvPolynomial.rename S.ix (f ℓ)
  have hPdeg : PolyBounded 𝒰 (fun ℓ => (P ℓ).totalDegree) := by
    refine ⟨Cv, ?_⟩
    filter_upwards [hf] with ℓ hℓ
    exact (totalDegree_rename_ix_le S (f ℓ)).trans hℓ.2.1
  have hPneg : Negligible 𝒰 ‖Gf.θ‖ (fun ℓ => ‖MvPolynomial.aeval (frobPointK S amb η Gk) (P ℓ)‖) := by
    intro C
    filter_upwards [hf, hsmall, hεneg C] with ℓ hfℓ hsℓ hbℓ
    rw [norm_aeval_frobPointK_rename_ix]
    exact (hsℓ (f ℓ) hfℓ.1 hfℓ.2.1).trans hbℓ
  have hmem := IsApproxLoci.eventually_mem (𝔽 := 𝔽)
    (Ω := M) (K := GaussCompletion M (S.h + 1))
    (h𝒰 := H.free) (hb := hb) (hV := H.W_loci) P hPdeg hPneg
  have hcontra : ∀ᶠ ℓ in (𝒰 : Filter ℕ), False := by
    filter_upwards [hwit, hf, hmem] with ℓ hwℓ hfℓ hmemℓ
    have hv := (MvPolynomial.mem_vanishingIdeal_iff.mp hmemℓ) (witness ℓ) hwℓ.2.1
    rw [show MvPolynomial.aeval (witness ℓ) (MvPolynomial.rename S.ix (f ℓ)) =
        MvPolynomial.aeval (fun i => witness ℓ (S.ix i)) (f ℓ) by
      rw [MvPolynomial.aeval_rename]; rfl] at hv
    exact hfℓ.2.2 hv
  obtain ⟨ℓ, hfalse⟩ := Filter.Eventually.exists hcontra
  exact hfalse

/-- L2a-1 (first clause of L2a). Eventually `W ℓ ⊆ V ℓ × 𝔸^{d+D}`. Route: equations of `V ℓ` of
degree `≤ deg V ℓ` (V5b) renamed along `S.ix` are small at the `W`-point (`V_loci.small`), hence lie
in `I(W ℓ)` (`W_loci.large`; see the uniform-membership pattern in owner msg to pyxis on L2). -/
theorem dimension_a_sub (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ :=
  eventually_W_x_mem_V H

/-- Projection from the full lifted coordinate tuple onto its `(x,t,z)` block. -/
def projectXT (S : FrobSystem 𝔽) :
    (Fin S.NN → M) →ᵃ[M] (Fin (S.m + (S.h + 1)) → M) :=
  (LinearMap.pi fun i => LinearMap.proj (Fin.castAdd S.D i)).toAffineMap

@[simp] private lemma projectXT_apply (S : FrobSystem 𝔽) (w : Fin S.NN → M)
    (i : Fin (S.m + (S.h + 1))) : (projectXT S).toFun w i = w (Fin.castAdd S.D i) := rfl

private lemma aeval_aut_fixed {n : ℕ} (τ : M ≃ₐ[𝔽] M) (x : Fin n → M)
    (P : MvPolynomial (Fin n) 𝔽) :
    MvPolynomial.aeval (fun i => τ (x i)) P = τ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]

/-- The closure of the `(x,t,z)` projection of an `𝔽`-closed set is `𝔽`-closed. -/
lemma projectXT_closure_isClosedOver [PerfectField 𝔽]
    {Z : Set (Fin S.NN → M)} (hZ : Var.IsClosedOver 𝔽 M Z) :
    Var.IsClosedOver 𝔽 M
      (zeroLocus M (vanishingIdeal M ((projectXT S).toFun '' Z))) := by
  apply Var.isClosedOver_closure_of_aut_stable
  intro τ y hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨I, hI⟩ := hZ
  have hwτ : (fun i => τ (w i)) ∈ Z := by
    rw [hI] at hw ⊢
    rw [MvPolynomial.mem_zeroLocus_iff] at hw ⊢
    intro P hP
    rw [aeval_aut_fixed τ w P]
    rw [hw P hP, map_zero]
  refine ⟨fun i => τ (w i), hwτ, ?_⟩
  change (projectXT S).toFun (fun i => τ (w i)) =
    (fun i : Fin (S.m + (S.h + 1)) => τ ((projectXT S).toFun w i))
  funext i
  simp [projectXT_apply]

private lemma l2a2_isClosedOver_baseChange {k : ℕ} {Z : Set (Fin k → M)}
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

private lemma l2a2_aeval_fin_append (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (tz : Fin (S.h + 1) → M) (Q : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.aeval (Fin.append x tz) Q =
      MvPolynomial.aeval (R := M) tz
        (MvPolynomial.aeval (R := 𝔽)
          (Fin.addCases (fun i => MvPolynomial.C (x i)) MvPolynomial.X) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
      rw [map_mul, map_mul, hP]
      congr 1
      induction i using Fin.addCases with
      | left j => simp
      | right k => simp

/-- L2a-2 (second clause of L2a). Eventually the projection of `W ℓ` to `V ℓ × 𝔸^d` is dominant.
Route: the elimination ideal is the ideal of the closure of the projection, of degree `≤ deg W ℓ`
(V4), so it is generated in polynomially bounded degree (V5b). Such a generator is small at the
`W`-point; the `t, z` coordinates are Gauss variables, so each coefficient polynomial in `x` is small
at `η` (A2b) and lies in `I(V ℓ)` (`V_loci.large`). -/
theorem dimension_a_dominant (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W ℓ, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V ℓ, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0 := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  obtain ⟨Cw, hdegW⟩ := H.W_loci.deg
  obtain ⟨C', hlargeV⟩ := H.V_loci.large Cw
  obtain ⟨ε, hεneg, hsmallW⟩ := H.W_loci.small Cw
  have hεdec : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ε ℓ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 1))) := hεneg (C' + 1)
  have hℓ2 : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply H.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  filter_upwards [H.W_loci.irred, hdegW, hsmallW, hlargeV, hεdec, hℓ2]
    with ℓ hirrW hdegWℓ hsmallℓ hlargeℓ hεℓ hℓ2
  intro P hPvan x hx tz
  let Z : Set (Fin (S.m + (S.h + 1)) → M) :=
    zeroLocus M (vanishingIdeal M ((projectXT S).toFun '' W ℓ))
  have hZcl : Var.IsClosedOver 𝔽 M Z :=
    projectXT_closure_isClosedOver hirrW.1
  have hZdeg : Var.deg Z ≤ ((ℓ ^ Cw : ℕ) : ℕ∞) :=
    (Var.deg_closure_image_le (l2a2_isClosedOver_baseChange hirrW.1) (projectXT S)).trans hdegWℓ
  have hZfin : Var.deg Z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (ℓ ^ Cw)) hZdeg
  have hmap_eval : ∀ (y : Fin (S.m + (S.h + 1)) → M)
      (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽),
      MvPolynomial.aeval (R := M) y (MvPolynomial.map (algebraMap 𝔽 M) p) =
        MvPolynomial.aeval (R := 𝔽) y p := by
    intro y p
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  have hPmap_mem : MvPolynomial.map (algebraMap 𝔽 M) P ∈
      MvPolynomial.vanishingIdeal M ((projectXT S).toFun '' W ℓ) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro z ⟨w, hw, rfl⟩
    rw [hmap_eval]
    have hfun : (projectXT S).toFun w = fun i => w (Fin.castAdd S.D i) := by
      funext i
      simp [projectXT]
    rw [hfun]
    exact hPvan w hw
  have hP_z : ∀ y ∈ Z, MvPolynomial.aeval (R := 𝔽) y P = 0 := by
    intro y hy
    have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hy) _ hPmap_mem
    rwa [hmap_eval] at h0
  have hyZ : Fin.append x tz ∈ Z := by
    have hZcut := Var.eq_zeroLocus_deg_le_over hZcl hZfin
    rw [hZcut, MvPolynomial.zeroLocus_span]
    intro Q hQ
    obtain ⟨hQZ, hQdegZ⟩ := hQ
    have hQdegℓ : Q.totalDegree ≤ ℓ ^ Cw := by
      have h1 : (Q.totalDegree : ℕ∞) ≤ ((ℓ ^ Cw : ℕ) : ℕ∞) := hQdegZ.trans hZdeg
      exact_mod_cast h1
    have hQlift_mem : MvPolynomial.rename (Fin.castAdd S.D) Q ∈
        MvPolynomial.vanishingIdeal 𝔽 (W ℓ) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      have hz : (projectXT S).toFun w ∈ Z := by
        rw [MvPolynomial.mem_zeroLocus_iff]
        intro R hR
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hR) _ ⟨w, hw, rfl⟩
      have hQz := (MvPolynomial.mem_vanishingIdeal_iff.mp hQZ) _ hz
      rw [MvPolynomial.aeval_rename]
      have hfun : (w ∘ Fin.castAdd S.D) = (projectXT S).toFun w := by
        funext i
        simp [projectXT]
      rw [hfun]
      exact hQz
    have hQlift_deg : (MvPolynomial.rename (Fin.castAdd S.D) Q).totalDegree ≤ ℓ ^ Cw :=
      (MvPolynomial.totalDegree_rename_le _ _).trans hQdegℓ
    have hQsmall := hsmallℓ _ hQlift_mem hQlift_deg
    have hcoeff_small : ∀ μ : Fin (S.h + 1) →₀ ℕ,
        ‖MvPolynomial.aeval (fun i => amb.ι (η i))
          (splitXTcoeff S (splitXTPoly S Q) μ)‖ ≤ ε ℓ := by
      intro μ
      have h1 := norm_coeff_aeval_xt_le S amb η Gk Q μ
      rw [coeff_aeval_xt_eq S amb η Q μ] at h1
      exact h1.trans hQsmall
    have hstrict : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 1))) <
        ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) := by
      have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
      have hlt : -((ℓ : ℝ) ^ (C' + 1)) < -((ℓ : ℝ) ^ C') := by
        have hpos : 0 < (ℓ : ℝ) ^ C' := pow_pos (by linarith) _
        rw [pow_succ]
        nlinarith
      exact Real.rpow_lt_rpow_of_exponent_lt hb hlt
    have hcoeff_mem : ∀ μ : Fin (S.h + 1) →₀ ℕ,
        splitXTcoeff S (splitXTPoly S Q) μ ∈ MvPolynomial.vanishingIdeal 𝔽 (V ℓ) := by
      intro μ
      by_contra hmem
      have hdegcoeff : (splitXTcoeff S (splitXTPoly S Q) μ).totalDegree ≤ ℓ ^ Cw :=
        (totalDegree_splitXTcoeff_le S _ μ).trans
          ((totalDegree_splitXTPoly_le S Q).trans hQdegℓ)
      have hlow := hlargeℓ _ hdegcoeff hmem
      have hup := hcoeff_small μ
      linarith
    have hnest_zero : MvPolynomial.eval₂ (MvPolynomial.map (algebraMap 𝔽 M))
        (fun i => MvPolynomial.C (x i)) (splitXTPoly S Q) = 0 := by
      ext μ
      rw [coeff_eval₂_splitXT_at S x (splitXTPoly S Q) μ]
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp (hcoeff_mem μ)) x hx
    have hpolyzero : MvPolynomial.aeval
        (Fin.addCases (fun i => MvPolynomial.C (x i)) MvPolynomial.X) Q = 0 := by
      rw [← eval_splitXTPoly_at S x Q]
      exact hnest_zero
    rw [l2a2_aeval_fin_append S x tz Q, hpolyzero, map_zero]
  exact hP_z _ hyZ

/-- Projection of `M^m` onto the marking coordinates `x ↦ (x (S.mark i))_i`. -/
private def markProj (S : FrobSystem 𝔽) : (Fin S.m → M) →ᵃ[M] (Fin (S.h + 1) → M) :=
  (LinearMap.funLeft M M S.mark).toAffineMap

@[simp] private lemma markProj_apply (S : FrobSystem 𝔽) (x : Fin S.m → M) (i : Fin (S.h + 1)) :
    (markProj S).toFun x i = x (S.mark i) := rfl

/-- Helper for L2a-3: an `𝔽`-closed set is closed over the extension `M` (copy of the private
`V5b` helper `isClosedOver_baseChange`). -/
private lemma markBaseChange {k : ℕ} {Z : Set (Fin k → M)} (hZ : Var.IsClosedOver 𝔽 M Z) :
    Var.IsClosedOver M M Z := by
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

/-- Helper for L2a-3: the Zariski closure of the marking projection of an `𝔽`-closed set is
`𝔽`-closed (same Galois-stability argument as `projectXT_closure_isClosedOver`). -/
private lemma markProj_closure_isClosedOver [PerfectField 𝔽]
    {V' : Set (Fin S.m → M)} (hV : Var.IsClosedOver 𝔽 M V') :
    Var.IsClosedOver 𝔽 M
      (zeroLocus M (vanishingIdeal M ((markProj S).toFun '' V'))) := by
  apply Var.isClosedOver_closure_of_aut_stable
  intro τ y hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨I, hI⟩ := hV
  have hwτ : (fun i => τ (w i)) ∈ V' := by
    rw [hI] at hw ⊢
    rw [MvPolynomial.mem_zeroLocus_iff] at hw ⊢
    intro P hP
    rw [aeval_aut_fixed τ w P]
    rw [hw P hP, map_zero]
  refine ⟨fun i => τ (w i), hwτ, ?_⟩
  funext i
  simp [markProj_apply]

/-- L2a-3 (third clause of L2a). Eventually `δ(V ℓ)` is dominant. Route: a nonzero `P` with
`P ∘ δ ∈ I(V ℓ)` of bounded degree has `‖P(δ₀)‖ ≥ 1` (A2b, `δ₀` the marking), which is not
negligible, contradicting `V_loci.small`; for unbounded degree pass to the closure of `δ(V ℓ)`
(degree `≤ deg V ℓ` by V4, equations by V5b). -/
theorem dimension_a_mark (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), S.MarkDominant (V ℓ) := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  obtain ⟨Cv, hdegV⟩ := H.V_loci.deg
  obtain ⟨ε, hεneg, hsmall⟩ := H.V_loci.small Cv
  filter_upwards [H.V_loci.irred, hdegV, hεneg 0, hsmall] with ℓ hirr hdeg hε0 hsℓ
  intro P hP
  by_contra hPne
  have hVcl : Var.IsClosedOver 𝔽 M (V ℓ) := hirr.1
  -- the closure of the marking projection of `V ℓ`
  let Z : Set (Fin (S.h + 1) → M) :=
    zeroLocus M (vanishingIdeal M ((markProj S).toFun '' V ℓ))
  have hZcl : Var.IsClosedOver 𝔽 M Z := markProj_closure_isClosedOver hVcl
  have hZdeg : Var.deg Z ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) :=
    (Var.deg_closure_image_le (markBaseChange hVcl) (markProj S)).trans hdeg
  -- `Z` is not the whole space, by A2b at the marking point
  have hZne : Z ≠ Set.univ := by
    intro hZu
    have hδmem : (fun i => amb.ι (Gf.marking i)) ∈ Z := by
      rw [hZu]; exact Set.mem_univ _
    have hPmem : P.map (algebraMap 𝔽 M) ∈ vanishingIdeal M ((markProj S).toFun '' V ℓ) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP x hx
    have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hδmem) _ hPmem
    rw [MvPolynomial.aeval_map_algebraMap] at h0
    have hA2b : 1 ≤ ‖MvPolynomial.aeval (fun i => amb.ι (Gf.marking i)) P‖ :=
      GaussField.one_le_norm_aeval_marking Gf amb.ι.toRingHom amb.isometry P hPne
    rw [h0, norm_zero] at hA2b
    exact absurd hA2b (by norm_num)
  -- a nonzero `𝔽`-equation of `Z` of degree `≤ deg Z`
  have hfin : Var.deg Z ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) hZdeg
  have hV5b := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) hZcl hfin
  obtain ⟨Q, hQmem, hQdeg, hQne⟩ : ∃ Q : MvPolynomial (Fin (S.h + 1)) 𝔽,
      Q ∈ vanishingIdeal 𝔽 Z ∧ (Q.totalDegree : ℕ∞) ≤ Var.deg Z ∧ Q ≠ 0 := by
    by_contra hcon
    apply hZne
    rw [hV5b, MvPolynomial.zeroLocus_span]
    refine Set.eq_univ_of_forall fun x => ?_
    rw [Set.mem_setOf_eq]
    intro f hf
    have hf0 : f = 0 := by
      by_contra hf0
      exact hcon ⟨f, hf.1, hf.2, hf0⟩
    rw [hf0, map_zero]
  -- pull back to the `m` variables along the marking
  have hinj : Function.Injective S.mark := Fin.castLE_injective S.hm
  have hQ'mem : MvPolynomial.rename S.mark Q ∈ vanishingIdeal 𝔽 (V ℓ) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.aeval_rename]
    have hxZ : (markProj S).toFun x ∈ Z := by
      rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) _ ⟨x, hx, rfl⟩
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hQmem _ hxZ
  have hQ'ne : MvPolynomial.rename S.mark Q ≠ 0 := by
    intro h
    apply hQne
    apply MvPolynomial.rename_injective S.mark hinj
    rw [h, map_zero]
  have hQ'deg : (MvPolynomial.rename S.mark Q).totalDegree ≤ ℓ ^ Cv :=
    (MvPolynomial.totalDegree_rename_le _ _).trans
      (WithTop.coe_le_coe.mp ((hQdeg.trans hZdeg)))
  -- small at the Gauss point, versus A2b
  have hsb := hsℓ _ hQ'mem hQ'deg
  rw [MvPolynomial.aeval_rename] at hsb
  have hcomp : (fun j => amb.ι (η j)) ∘ S.mark = fun i => amb.ι (Gf.marking i) := by
    funext i
    exact congrArg amb.ι (H.pt.marking i)
  rw [hcomp] at hsb
  have hA2b : 1 ≤ ‖MvPolynomial.aeval (fun i => amb.ι (Gf.marking i)) Q‖ :=
    GaussField.one_le_norm_aeval_marking Gf amb.ι.toRingHom amb.isometry Q hQne
  have hlt : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (0 : ℕ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb (by rw [pow_zero]; norm_num)
  linarith [hA2b, hsb, hε0, hlt]

private lemma totalDegree_aeval_PhiPoly_le (P : MvPolynomial (Fin S.NN) 𝔽) :
    (MvPolynomial.aeval S.PhiPoly P).totalDegree ≤
      (Finset.univ.sup fun i : Fin S.NN => (S.PhiPoly i).totalDegree) * P.totalDegree := by
  refine FrobSystem.totalDegree_aeval_le_of_vars S.PhiPoly _ P fun i _ => ?_
  exact Finset.le_sup (f := fun i : Fin S.NN => (S.PhiPoly i).totalDegree)
    (Finset.mem_univ i)

/-- L2b-1 (first clause of L2b). Eventually `Φ(W ℓ) ⊆ W ℓ`. Route: for generators `P` of `I(W ℓ)`
of bounded degree (V5b), `‖(P ∘ Φ)(𝔞)‖ = ‖P(𝔞)‖^Q` (L1b `norm_aeval_Phi`) is small, so
`P ∘ Φ ∈ I(W ℓ)` by `W_loci.large`. -/
theorem dimension_b_phi (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ w ∈ W ℓ, S.Phi w ∈ W ℓ := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  let dPhi : ℕ := Finset.univ.sup fun i : Fin S.NN => (S.PhiPoly i).totalDegree
  obtain ⟨Cdeg, hdegW⟩ := H.W_loci.deg
  obtain ⟨ε, hεneg, hsmall⟩ := H.W_loci.small Cdeg
  let Cq : ℕ := max 1 dPhi + Cdeg
  obtain ⟨C', hlarge⟩ := H.W_loci.large Cq
  have hbig : ∀ᶠ ℓ in (𝒰 : Filter ℕ), max 2 dPhi ≤ ℓ := by
    apply H.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  have haeval_aeval : ∀ (w : Fin S.NN → M) (P : MvPolynomial (Fin S.NN) 𝔽),
      MvPolynomial.aeval w (MvPolynomial.aeval S.PhiPoly P) =
        MvPolynomial.aeval (S.Phi w) P := by
    intro w P
    have hcomp : (MvPolynomial.aeval (R := 𝔽) w).toRingHom.comp
          (MvPolynomial.aeval S.PhiPoly).toRingHom =
        (MvPolynomial.aeval (R := 𝔽) (S.Phi w)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [FrobSystem.Phi]
    exact congrArg (fun F => F P) hcomp
  filter_upwards [H.W_loci.irred, hdegW, hsmall, hlarge, hεneg (C' + 2), hbig]
    with ℓ hirrℓ hdegℓ hsmallℓ hlargeℓ hεℓ hℓbig
  have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left 2 dPhi) hℓbig
  have hℓpos : 0 < ℓ := by omega
  have hbase : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hWclosed : Var.IsClosedOver 𝔽 M (W ℓ) := hirrℓ.1
  have hdegfin : Var.deg (W ℓ) ≠ ⊤ := by
    intro htop
    have hle : (⊤ : ℕ∞) ≤ ((ℓ ^ Cdeg : ℕ) : ℕ∞) := by
      rw [← htop]
      exact hdegℓ
    exact (WithTop.coe_lt_top (ℓ ^ Cdeg)).not_ge hle
  have hcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) (m := S.NN)
    hWclosed hdegfin
  intro w hw
  have hwW : w ∈ W ℓ := hw
  rw [hcut]
  rw [MvPolynomial.zeroLocus_span]
  intro P hP
  obtain ⟨hPmem, hPdegEN⟩ := hP
  have hPdeg : P.totalDegree ≤ ℓ ^ Cdeg := by
    have hle : (P.totalDegree : ℕ∞) ≤ ((ℓ ^ Cdeg : ℕ) : ℕ∞) := hPdegEN.trans hdegℓ
    exact_mod_cast hle
  have hQmem : MvPolynomial.aeval S.PhiPoly P ∈ vanishingIdeal 𝔽 (W ℓ) := by
    by_contra hnot
    have hQdeg : (MvPolynomial.aeval S.PhiPoly P).totalDegree ≤ ℓ ^ Cq := by
      have hbase_le : (MvPolynomial.aeval S.PhiPoly P).totalDegree ≤ dPhi * ℓ ^ Cdeg :=
        (totalDegree_aeval_PhiPoly_le (S := S) P).trans (Nat.mul_le_mul_left _ hPdeg)
      have hdPhi_le : dPhi ≤ ℓ ^ max 1 dPhi := by
        by_cases hd0 : dPhi = 0
        · simp [hd0]
        · have hd1 : 1 ≤ dPhi := Nat.one_le_iff_ne_zero.mpr hd0
          have hd_le_ell : dPhi ≤ ℓ := le_trans (le_max_right 2 dPhi) hℓbig
          calc dPhi ≤ ℓ := hd_le_ell
            _ = ℓ ^ 1 := (pow_one ℓ).symm
            _ ≤ ℓ ^ max 1 dPhi := pow_le_pow_right₀ (by omega) (le_max_left 1 dPhi)
      have hmul_le : dPhi * ℓ ^ Cdeg ≤ ℓ ^ max 1 dPhi * ℓ ^ Cdeg :=
        Nat.mul_le_mul_right _ hdPhi_le
      rw [← pow_add] at hmul_le
      exact hbase_le.trans (hmul_le.trans (le_of_eq (by dsimp [Cq])))
    have hlow := hlargeℓ (MvPolynomial.aeval S.PhiPoly P) hQdeg hnot
    have hPsmall := hsmallℓ P hPmem hPdeg
    have hPsmall2 : ‖MvPolynomial.aeval (frobPointK S amb η Gk) P‖ ≤
        ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 2))) := hPsmall.trans hεℓ
    have hQcard : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
    have hpow_gt : ℓ ^ C' < Fintype.card 𝔽 * ℓ ^ (C' + 2) := by
      have h1 : ℓ ^ C' < ℓ ^ (C' + 2) := by
        refine pow_lt_pow_right₀ ?_ (by omega)
        exact_mod_cast (by omega : 1 < ℓ)
      have h2 : ℓ ^ (C' + 2) ≤ Fintype.card 𝔽 * ℓ ^ (C' + 2) := by
        exact Nat.le_mul_of_pos_left _ (by omega)
      exact lt_of_lt_of_le h1 h2
    have hnorm_upper : ‖MvPolynomial.aeval (frobPointK S amb η Gk)
        (MvPolynomial.aeval S.PhiPoly P)‖ <
        ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) := by
      rw [norm_aeval_Phi H P]
      have hpownn : 0 ≤ ‖MvPolynomial.aeval (frobPointK S amb η Gk) P‖ := norm_nonneg _
      have hpow_le := pow_le_pow_left₀ hpownn hPsmall2 (Fintype.card 𝔽)
      have hrpow : (‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 2)))) ^ Fintype.card 𝔽 =
          ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 2)) * (Fintype.card 𝔽 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_mul (by linarith)]
      have hExponent_lt : -((ℓ : ℝ) ^ (C' + 2)) * (Fintype.card 𝔽 : ℝ) <
          -((ℓ : ℝ) ^ C') := by
        have hcast : ((Fintype.card 𝔽 * ℓ ^ (C' + 2) : ℕ) : ℝ) > ((ℓ ^ C' : ℕ) : ℝ) := by
          exact_mod_cast hpow_gt
        have hcast2 : ((Fintype.card 𝔽 * ℓ ^ (C' + 2) : ℕ) : ℝ) =
            (Fintype.card 𝔽 : ℝ) * (ℓ : ℝ) ^ (C' + 2) := by
          rw [Nat.cast_mul, Nat.cast_pow]
        have hcast3 : ((ℓ ^ C' : ℕ) : ℝ) = (ℓ : ℝ) ^ C' := by rw [Nat.cast_pow]
        rw [hcast2, hcast3] at hcast
        nlinarith
      have hstrict := Real.rpow_lt_rpow_of_exponent_lt hbase hExponent_lt
      calc ‖MvPolynomial.aeval (frobPointK S amb η Gk) P‖ ^ Fintype.card 𝔽
          ≤ (‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 2)))) ^ Fintype.card 𝔽 := hpow_le
        _ = ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ (C' + 2)) * (Fintype.card 𝔽 : ℝ)) := hrpow
        _ < ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C')) := hstrict
    exact (not_lt_of_ge hlow) hnorm_upper
  have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hQmem) w hwW
  rw [← haeval_aeval w P]
  exact hzero

section DasL2bHelpers


/-- Uniform membership (L2b helper). -/
theorem IsApproxLoci.uniform_mem {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝔽 Ω]
    {K : Type*} [NormedField K] [Algebra 𝔽 K] {m : ℕ}
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    {b : ℝ} (hb : 1 < b) {a : Fin m → K} {X : Set (Fin m → Ω)} {V : ℕ → Set (Fin m → Ω)}
    (hV : IsApproxLoci (𝔽 := 𝔽) 𝒰 b a X V) (ε : ℕ → ℝ) (hε : Negligible 𝒰 b ε) (C : ℕ) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ P : MvPolynomial (Fin m) 𝔽, P.totalDegree ≤ ℓ ^ C →
      ‖aeval a P‖ ≤ ε ℓ → P ∈ vanishingIdeal 𝔽 (V ℓ) := by
  obtain ⟨C', hC'⟩ := hV.large C
  have hneg' := hε (C' + 1)
  have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply h𝒰
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  filter_upwards [hC', hneg', hge] with ℓ hlargeℓ hnegℓ hℓ2 P hdegℓ hPℓ
  by_contra hmem
  have hlow := hlargeℓ P hdegℓ hmem
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlt : -((ℓ : ℝ) ^ (C' + 1)) < -((ℓ : ℝ) ^ C') := by
    have hpos : 0 < (ℓ : ℝ) ^ C' := pow_pos (by linarith) _
    rw [pow_succ]
    nlinarith
  have hstrict : b ^ (-((ℓ : ℝ) ^ (C' + 1))) < b ^ (-((ℓ : ℝ) ^ C')) :=
    Real.rpow_lt_rpow_of_exponent_lt hb hlt
  linarith

section DasL2bLipschitz

variable {R : Type*} [NormedField R] [IsUltrametricDist R] [Algebra 𝔽 R]

private lemma norm_pow_sub_pow_le_aux {a b : R} {Rb δ : ℝ} (hR : 1 ≤ Rb)
    (ha : ‖a‖ ≤ Rb) (hb : ‖b‖ ≤ Rb) (hab : ‖a - b‖ ≤ δ) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ Rb ^ k * δ ∧ ‖b ^ k‖ ≤ Rb ^ k := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hab
  induction k with
  | zero => simp [hδ]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · have hid : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, pow_succ]
        calc ‖a‖ * ‖a ^ k - b ^ k‖ ≤ Rb * (Rb ^ k * δ) :=
              mul_le_mul ha ih1 (norm_nonneg _) (by linarith [pow_nonneg (by linarith : (0:ℝ) ≤ Rb) k])
          _ = Rb ^ k * Rb * δ := by ring
      · rw [norm_mul, pow_succ]
        have hbk : 0 ≤ ‖b ^ k‖ := norm_nonneg _
        calc ‖a - b‖ * ‖b ^ k‖ ≤ δ * Rb ^ k := mul_le_mul hab ih2 hbk hδ
          _ ≤ Rb ^ k * Rb * δ := by
              have hpos : 0 ≤ Rb ^ k := pow_nonneg (by linarith) k
              nlinarith [mul_nonneg (mul_nonneg hpos hδ) (sub_nonneg.mpr hR)]
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hb _

/-- Products of powers: the difference is bounded by `Rb ^ (total exponent) * δ`. -/
private lemma prod_pow_sub_pow_le_aux {ι : Type*} [DecidableEq ι] {Rb δ : ℝ} (hR : 1 ≤ Rb)
    (hδ : 0 ≤ δ) (x y : ι → R) (f : ι → ℕ) (hx : ∀ i, ‖x i‖ ≤ Rb) (hy : ∀ i, ‖y i‖ ≤ Rb)
    (hxy : ∀ i, ‖x i - y i‖ ≤ δ) (s : Finset ι) :
    ‖∏ i ∈ s, x i ^ f i‖ ≤ Rb ^ (∑ i ∈ s, f i) ∧
      ‖∏ i ∈ s, x i ^ f i - ∏ i ∈ s, y i ^ f i‖ ≤ Rb ^ (∑ i ∈ s, f i) * δ := by
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert i s hi ih =>
    obtain ⟨ihn, ihd⟩ := ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨hpow_d, hpow_n⟩ := norm_pow_sub_pow_le_aux (a := x i) (b := y i) hR (hx i) (hy i)
      (hxy i) (f i)
    have hA : ‖x i ^ f i‖ ≤ Rb ^ f i := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      calc ‖x i ^ f i‖ * ‖∏ i ∈ s, x i ^ f i‖ ≤ Rb ^ f i * Rb ^ (∑ i ∈ s, f i) :=
            mul_le_mul hA ihn (norm_nonneg _) (pow_nonneg (by linarith) _)
        _ = Rb ^ (f i + ∑ i ∈ s, f i) := by rw [pow_add]
    · have hid : x i ^ f i * ∏ i ∈ s, x i ^ f i - y i ^ f i * ∏ i ∈ s, y i ^ f i =
          (x i ^ f i - y i ^ f i) * ∏ i ∈ s, x i ^ f i +
            y i ^ f i * (∏ i ∈ s, x i ^ f i - ∏ i ∈ s, y i ^ f i) := by ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖x i ^ f i - y i ^ f i‖ * ‖∏ i ∈ s, x i ^ f i‖ ≤
              (Rb ^ f i * δ) * Rb ^ (∑ i ∈ s, f i) :=
              mul_le_mul hpow_d ihn (norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) hδ)
          _ = Rb ^ (f i + ∑ i ∈ s, f i) * δ := by rw [pow_add]; ring
      · rw [norm_mul]
        calc ‖y i ^ f i‖ * ‖∏ i ∈ s, x i ^ f i - ∏ i ∈ s, y i ^ f i‖ ≤
              Rb ^ f i * (Rb ^ (∑ i ∈ s, f i) * δ) :=
              mul_le_mul (by
                rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _) ihd
                (norm_nonneg _) (pow_nonneg (by linarith) _)
          _ = Rb ^ (f i + ∑ i ∈ s, f i) * δ := by rw [pow_add]; ring


/-- Ultrametric Lipschitz bound for polynomials over `𝔽` (L2b helper): if the coefficients have
norm `≤ 1`, the coordinates have norm `≤ Rb` (with `1 ≤ Rb`) and differ by at most `δ`, then
the values of a polynomial of total degree `≤ d` differ by at most `Rb ^ d * δ`. -/
theorem norm_aeval_sub_aeval_le {n : ℕ} (hF : ∀ c : 𝔽, ‖algebraMap 𝔽 R c‖ ≤ 1)
    (P : MvPolynomial (Fin n) 𝔽) (x y : Fin n → R) {Rb δ : ℝ} (hR : 1 ≤ Rb) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ Rb) (hy : ∀ i, ‖y i‖ ≤ Rb) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) {d : ℕ}
    (hd : P.totalDegree ≤ d) :
    ‖aeval x P - aeval y P‖ ≤ Rb ^ d * δ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro dm hdm
  rw [← mul_sub, norm_mul]
  have hc : ‖algebraMap 𝔽 R (P.coeff dm)‖ ≤ 1 := hF _
  have hprod := (prod_pow_sub_pow_le_aux (ι := Fin n) hR hδ x y (fun i => dm i) hx hy hxy
    dm.support).2
  have hdeg : ∑ i ∈ dm.support, dm i ≤ d := (MvPolynomial.le_totalDegree hdm).trans hd
  calc ‖algebraMap 𝔽 R (P.coeff dm)‖ * ‖∏ i ∈ dm.support, x i ^ dm i - ∏ i ∈ dm.support, y i ^ dm i‖
      ≤ 1 * (Rb ^ (∑ i ∈ dm.support, dm i) * δ) :=
        mul_le_mul hc hprod (norm_nonneg _) zero_le_one
    _ ≤ Rb ^ d * δ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hdeg) hδ

end DasL2bLipschitz

end DasL2bHelpers

/-! ### Helpers for L2b-2: clearing denominators and comparing with `Sect` -/

/-- Embed a univariate polynomial over `M` as a polynomial in the `(t,z)` variables, with
`t = X 0`. -/
private noncomputable def l2b2_polyToMv (S : FrobSystem 𝔽) (P : Polynomial M) :
    MvPolynomial (Fin (S.h + 1)) M :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (S.h + 1))) P

private lemma l2b2_eval_polyToMv (S : FrobSystem 𝔽) (P : Polynomial M)
    (δ : Fin (S.h + 1) → M) :
    MvPolynomial.eval δ (l2b2_polyToMv S P) = P.eval (δ 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      have h : l2b2_polyToMv S (p + q) = l2b2_polyToMv S p + l2b2_polyToMv S q := by
        simp [l2b2_polyToMv, Polynomial.eval₂_add]
      rw [h, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
      simp [l2b2_polyToMv, Polynomial.eval₂_monomial, mul_comm]

/-- Clear denominators in the substitution `Y_k ↦ A_k / β`: the `β`-cleared polynomial in the
`(t,z)` variables. The exponent `N` is chosen at least the `Y`-degree of every monomial in `P`. -/
private noncomputable def l2b2_clearedPoly (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (x : Fin S.m → M)
    (A : Fin S.D → Polynomial M) (β : Polynomial M) (N : ℕ) :
    MvPolynomial (Fin (S.h + 1)) M :=
  ∑ μ ∈ P.support,
    MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ)) *
      (∏ i : Fin S.m, MvPolynomial.C (x i) ^ μ (S.ix i)) *
      (∏ j : Fin (S.h + 1), MvPolynomial.X j ^ μ (S.itz j)) *
      (l2b2_polyToMv S β) ^ (N - ∑ k : Fin S.D, μ (S.iY k)) *
      (∏ k : Fin S.D, (l2b2_polyToMv S (A k)) ^ μ (S.iY k))

/-- Point of `R^{m+d+D}` built from the `x`-block, the `(t,z)`-block and the `Y`-block. -/
private noncomputable def l2b2_pt {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) : Fin S.NN → R :=
  Fin.append (Fin.append x δ) y

private lemma l2b2_pt_ix {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (i : Fin S.m) :
    l2b2_pt x δ y (S.ix i) = x i := by
  simp [l2b2_pt, FrobSystem.ix, Fin.append]

private lemma l2b2_pt_itz {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (j : Fin (S.h + 1)) :
    l2b2_pt x δ y (S.itz j) = δ j := by
  simp [l2b2_pt, FrobSystem.itz]

private lemma l2b2_pt_iY {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (k : Fin S.D) :
    l2b2_pt x δ y (S.iY k) = y k := by
  simp [l2b2_pt, FrobSystem.iY, Fin.append]


private lemma l2b2_aeval_monomial_eq {R : Type*} [CommRing R] [Algebra 𝔽 R]
    (S : FrobSystem 𝔽) (c : 𝔽) (μ : Fin S.NN →₀ ℕ)
    (x : Fin S.m → R) (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) :
    MvPolynomial.aeval (R := 𝔽) (l2b2_pt x δ y) (MvPolynomial.monomial μ c) =
      algebraMap 𝔽 R c *
        (∏ i : Fin S.m, x i ^ μ (S.ix i)) *
        (∏ j : Fin (S.h + 1), δ j ^ μ (S.itz j)) *
        (∏ k : Fin S.D, y k ^ μ (S.iY k)) := by
  classical
  rw [MvPolynomial.aeval_monomial]
  have hprod : ∏ i : Fin S.NN, (l2b2_pt x δ y i) ^ μ i =
      (∏ i : Fin S.m, x i ^ μ (S.ix i)) *
        (∏ j : Fin (S.h + 1), δ j ^ μ (S.itz j)) *
        (∏ k : Fin S.D, y k ^ μ (S.iY k)) := by
    change (∏ i : Fin (S.m + (S.h + 1) + S.D), (l2b2_pt x δ y i) ^ μ i) = _
    rw [Fin.prod_univ_add]
    congr 1
    · rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hcast : (Fin.castAdd S.D (Fin.castAdd (S.h + 1) i) : Fin S.NN) = S.ix i := rfl
        rw [hcast, l2b2_pt_ix]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hcast : (Fin.castAdd S.D (Fin.natAdd S.m j) : Fin S.NN) = S.itz j := rfl
        rw [hcast, l2b2_pt_itz]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hcast : (Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) = S.iY k := rfl
      rw [hcast, l2b2_pt_iY]
  have htoUniv : (μ.prod fun i k => l2b2_pt x δ y i ^ k) =
      ∏ i : Fin S.NN, (l2b2_pt x δ y i) ^ μ i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [htoUniv, hprod]
  ring

private lemma l2b2_eval_clearedPoly (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (x : Fin S.m → M)
    (A : Fin S.D → Polynomial M) (β : Polynomial M) (N : ℕ)
    (hN : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ N)
    (δ : Fin (S.h + 1) → M) (hβ : β.eval (δ 0) ≠ 0) :
    MvPolynomial.eval δ (l2b2_clearedPoly S P x A β N) =
      (β.eval (δ 0)) ^ N *
        MvPolynomial.aeval (R := 𝔽)
          (l2b2_pt x δ fun k => (A k).eval (δ 0) / β.eval (δ 0)) P := by
  classical
  rw [l2b2_clearedPoly, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [l2b2_aeval_monomial_eq (S := S) (c := P.coeff μ) (μ := μ) (x := x) (δ := δ)
    (y := fun k => (A k).eval (δ 0) / β.eval (δ 0))]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    l2b2_eval_polyToMv, MvPolynomial.eval_prod]
  have hNμ : ∑ k : Fin S.D, μ (S.iY k) ≤ N := hN μ hμ
  have hpow : (β.eval (δ 0)) ^ (N - ∑ k : Fin S.D, μ (S.iY k)) *
      (∏ k : Fin S.D, ((A k).eval (δ 0)) ^ μ (S.iY k)) =
      (β.eval (δ 0)) ^ N *
        (∏ k : Fin S.D, ((A k).eval (δ 0) / β.eval (δ 0)) ^ μ (S.iY k)) := by
    have hproddv : (∏ k : Fin S.D,
          ((A k).eval (δ 0) / β.eval (δ 0)) ^ μ (S.iY k)) =
        (∏ k : Fin S.D, ((A k).eval (δ 0)) ^ μ (S.iY k)) *
          ((β.eval (δ 0)) ^ (∑ k : Fin S.D, μ (S.iY k)))⁻¹ := by
      calc
        (∏ k : Fin S.D, ((A k).eval (δ 0) / β.eval (δ 0)) ^ μ (S.iY k))
            = ∏ k : Fin S.D,
                (((A k).eval (δ 0)) ^ μ (S.iY k) *
                  ((β.eval (δ 0)) ^ μ (S.iY k))⁻¹) := by
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [div_pow, div_eq_mul_inv]
        _ = (∏ k : Fin S.D, ((A k).eval (δ 0)) ^ μ (S.iY k)) *
              (∏ k : Fin S.D, ((β.eval (δ 0)) ^ μ (S.iY k))⁻¹) := by
              rw [Finset.prod_mul_distrib]
        _ = (∏ k : Fin S.D, ((A k).eval (δ 0)) ^ μ (S.iY k)) *
              ((∏ k : Fin S.D, (β.eval (δ 0)) ^ μ (S.iY k)))⁻¹ := by
              rw [Finset.prod_inv_distrib]
        _ = _ := by
              rw [Finset.prod_pow_eq_pow_sum]
    rw [hproddv, pow_sub₀ _ hβ hNμ]
    ring
  conv_lhs => rw [mul_assoc]
  rw [hpow]
  ring


private lemma l2b2_kappa_poly (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+*
      GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (Q : Polynomial M) :
    κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) Q) =
      gaussPoly M (S.h + 1) (l2b2_polyToMv S Q) := by
  have hsub : TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) Q =
      ⟨(Q : PowerSeries M), isDisc_poly Q zero_lt_one⟩ := by
    apply Subtype.ext
    exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) Q
  rw [hsub, kappa_poly_aux κ (h := S.h) hκC hκt Q]
  rfl

private lemma l2b2_gaussPoly_clearedPoly (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (x : Fin S.m → M)
    (A : Fin S.D → Polynomial M) (β : Polynomial M) (N : ℕ)
    (hN : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ N)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hβ : gaussPoly M (S.h + 1) (l2b2_polyToMv S β) ≠ 0) :
    (gaussPoly M (S.h + 1)) (l2b2_clearedPoly S P x A β N) =
      (gaussPoly M (S.h + 1) (l2b2_polyToMv S β)) ^ N *
        MvPolynomial.aeval (R := 𝔽)
          (l2b2_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j)
            (fun k =>
              κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) (A k)) /
              κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) β))) P := by
  classical
  let xK : Fin S.m → GaussCompletion M (S.h + 1) := fun i => gaussC M (S.h + 1) (x i)
  let δK : Fin (S.h + 1) → GaussCompletion M (S.h + 1) := fun j => gaussVar M (S.h + 1) j
  let βK : GaussCompletion M (S.h + 1) := gaussPoly M (S.h + 1) (l2b2_polyToMv S β)
  let AK : Fin S.D → GaussCompletion M (S.h + 1) := fun k =>
    κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) (A k))
  let yK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => AK k / βK
  have hmapG : ∀ (s : Finset (Fin S.NN →₀ ℕ))
      (f : (Fin S.NN →₀ ℕ) → MvPolynomial (Fin (S.h + 1)) M),
      (gaussPoly M (S.h + 1)) (∑ μ ∈ s, f μ) =
        ∑ μ ∈ s, (gaussPoly M (S.h + 1)) (f μ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RingHom.map_add, ih]
  rw [l2b2_clearedPoly, hmapG P.support]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [l2b2_aeval_monomial_eq (S := S) (c := P.coeff μ) (μ := μ)
    (x := fun i => gaussC M (S.h + 1) (x i))
    (δ := fun j => gaussVar M (S.h + 1) j)
    (y := fun k =>
      κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) (A k)) /
      κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) β))]
  simp only [map_mul, map_pow, map_prod, gaussC, gaussVar]
  have hcoeff : (gaussPoly M (S.h + 1))
      (MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ))) =
      algebraMap 𝔽 (GaussCompletion M (S.h + 1)) (P.coeff μ) := rfl
  have hβpoly : (gaussPoly M (S.h + 1)) (l2b2_polyToMv S β) = βK := rfl
  have hβKappa : κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) β) = βK := by
    rw [l2b2_kappa_poly S κ hκC hκt β]
  have hApoly : ∀ k, (gaussPoly M (S.h + 1)) (l2b2_polyToMv S (A k)) = AK k := by
    intro k
    rw [← l2b2_kappa_poly S κ hκC hκt (A k)]
  have hAKkappa : ∀ k,
      κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) (A k)) = AK k := by
    intro k; rfl
  simp only [hβpoly, hApoly, hAKkappa, hβKappa, hcoeff, RingHom.comp_apply]
  have hNμ : ∑ k : Fin S.D, μ (S.iY k) ≤ N := hN μ hμ
  have hpow : βK ^ (N - ∑ k : Fin S.D, μ (S.iY k)) *
      (∏ k : Fin S.D, (AK k) ^ μ (S.iY k)) =
      βK ^ N * (∏ k : Fin S.D, (AK k / βK) ^ μ (S.iY k)) := by
    have hproddv : (∏ k : Fin S.D, (AK k / βK) ^ μ (S.iY k)) =
        (∏ k : Fin S.D, (AK k) ^ μ (S.iY k)) *
          (βK ^ (∑ k : Fin S.D, μ (S.iY k)))⁻¹ := by
      calc
        (∏ k : Fin S.D, (AK k / βK) ^ μ (S.iY k))
            = ∏ k : Fin S.D, ((AK k) ^ μ (S.iY k) * (βK ^ μ (S.iY k))⁻¹) := by
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [div_pow, div_eq_mul_inv]
        _ = (∏ k : Fin S.D, (AK k) ^ μ (S.iY k)) *
              (∏ k : Fin S.D, (βK ^ μ (S.iY k))⁻¹) := by
              rw [Finset.prod_mul_distrib]
        _ = (∏ k : Fin S.D, (AK k) ^ μ (S.iY k)) *
              ((∏ k : Fin S.D, βK ^ μ (S.iY k)))⁻¹ := by
              rw [Finset.prod_inv_distrib]
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
    rw [hproddv, pow_sub₀ _ hβ hNμ]
    ring
  conv_lhs => rw [mul_assoc]
  rw [hpow]
  ring


private lemma l2b2_invUnitsSub_isDisc {b : ℝ} (hb : 0 < b) {α : M}
    (hα : 0 < ‖α‖) (hbα : b < ‖α‖) :
    IsDisc b (PowerSeries.invUnitsSub (Units.mk0 α (norm_pos_iff.mp hα))) := by
  rw [IsDisc, PowerSeries.isRestricted_iff']
  have hlt : b / ‖α‖ < 1 := (div_lt_one hα).mpr hbα
  have hlt' : ‖b / ‖α‖‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.le (norm_nonneg _))]
  have htend : Filter.Tendsto (fun n : ℕ => ‖α‖⁻¹ * (b / ‖α‖) ^ n)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (b / ‖α‖)) hlt').const_mul ‖α‖⁻¹
    simpa [Real.norm_eq_abs, abs_of_pos hb] using h
  have hcoeff_norm : ∀ n : ℕ,
      ‖PowerSeries.coeff n (PowerSeries.invUnitsSub (Units.mk0 α (norm_pos_iff.mp hα)))‖ =
        ‖α‖⁻¹ ^ (n + 1) := by
    intro n
    rw [PowerSeries.coeff_invUnitsSub]
    simp [one_divp, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, norm_inv, norm_pow]
  refine htend.congr fun n => ?_
  rw [hcoeff_norm n]
  calc ‖α‖⁻¹ * (b / ‖α‖) ^ n
      = ‖α‖⁻¹ * (‖α‖⁻¹) ^ n * b ^ n := by rw [div_pow]; ring
    _ = (‖α‖⁻¹) ^ (n + 1) * b ^ n := by rw [pow_succ']

private lemma l2b2_isDisc_inv_poly {b : ℝ} (hb : 0 < b) (β : Polynomial M)
    (hβeval : ∀ τ : M, ‖τ‖ ≤ b → ‖β.eval τ‖ = 1)
    (γ : PowerSeries M) (hγ : (β : PowerSeries M) * γ = 1) :
    IsDisc b γ := by
  classical
  have hβ0 : β ≠ 0 := by
    intro h0
    have h := hβeval 0 (by simpa using hb.le)
    rw [h0] at h
    norm_num at h
  have hroot_norm : ∀ α ∈ β.roots, b < ‖α‖ := by
    intro α hαmem
    have hroot := Polynomial.isRoot_of_mem_roots hαmem
    by_contra hle
    push Not at hle
    have h := hβeval α hle
    rw [hroot, norm_zero] at h
    norm_num at h
  have hsplit : β.Splits := IsAlgClosed.splits β
  let pf : M → PowerSeries M := fun α => (Polynomial.X - Polynomial.C α : Polynomial M)
  let invFactor : M → PowerSeries M := fun α =>
    if h : α = 0 then 0 else -PowerSeries.invUnitsSub (Units.mk0 α h)
  let L : List M := β.roots.toList
  have hrootL : ∀ α ∈ L, b < ‖α‖ := by
    intro α hα
    exact hroot_norm α (by simpa [L] using hα)
  have hpf_apply : ∀ α : M, pf α = PowerSeries.X - PowerSeries.C α := by
    intro α
    simp [pf]
  have hroot_fac : ∀ α, b < ‖α‖ → pf α * invFactor α = 1 := by
    intro α hα
    have hαpos : 0 < ‖α‖ := lt_trans hb hα
    have hne : α ≠ 0 := norm_pos_iff.mp hαpos
    let u : Mˣ := Units.mk0 α hne
    have hI := PowerSeries.invUnitsSub_mul_sub u
    have hfact : invFactor α = -PowerSeries.invUnitsSub u := by
      simp [invFactor, hne, u]
    rw [hpf_apply, hfact]
    have hswap : (PowerSeries.X - PowerSeries.C α) * (-PowerSeries.invUnitsSub u) =
        PowerSeries.invUnitsSub u * (PowerSeries.C (u : M) - PowerSeries.X) := by
      change (PowerSeries.X - PowerSeries.C α) * (-PowerSeries.invUnitsSub u) =
        PowerSeries.invUnitsSub u * (PowerSeries.C α - PowerSeries.X)
      ring
    rw [hswap, hI]
  have hprod_inv : ∀ l : List M, (∀ α ∈ l, b < ‖α‖) →
      (l.map pf).prod * (l.map invFactor).prod = 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro hl
        have ha : b < ‖a‖ := hl a (by simp)
        have hl' : ∀ x ∈ l, b < ‖x‖ := fun x hx => hl x (by simp [hx])
        simp only [List.map_cons, List.prod_cons]
        calc (pf a * (l.map pf).prod) * (invFactor a * (l.map invFactor).prod)
            = (pf a * invFactor a) * ((l.map pf).prod * (l.map invFactor).prod) := by ring
          _ = 1 := by rw [hroot_fac a ha, ih hl', one_mul]
  have hprod_disc : ∀ l : List M, (∀ α ∈ l, b < ‖α‖) →
      IsDisc b (l.map invFactor).prod := by
    intro l
    induction l with
    | nil =>
        intro _
        change PowerSeries.IsRestricted b (1 : PowerSeries M)
        exact PowerSeries.isRestricted_one (c := b)
    | cons a l ih =>
        intro hl
        have ha : b < ‖a‖ := hl a (by simp)
        have hl' : ∀ x ∈ l, b < ‖x‖ := fun x hx => hl x (by simp [hx])
        have hapos : 0 < ‖a‖ := lt_trans hb ha
        have hne : a ≠ 0 := norm_pos_iff.mp hapos
        have hfa : IsDisc b (invFactor a) := by
          have hbase : IsDisc b (PowerSeries.invUnitsSub (Units.mk0 a hne)) :=
            l2b2_invUnitsSub_isDisc (M := M) hb hapos ha
          have hbase' : PowerSeries.IsRestricted b
              (PowerSeries.invUnitsSub (Units.mk0 a hne)) := hbase
          have hneg : PowerSeries.IsRestricted b
              (-PowerSeries.invUnitsSub (Units.mk0 a hne)) := hbase'.neg
          rw [show invFactor a = -PowerSeries.invUnitsSub (Units.mk0 a hne) by
            simp [invFactor, hne]]
          exact hneg
        rw [List.map_cons, List.prod_cons]
        exact hfa.mul (ih hl')
  have hβfacL : (β : PowerSeries M) = PowerSeries.C β.leadingCoeff * (L.map pf).prod := by
    have h := congrArg (fun p : Polynomial M => (p : PowerSeries M)) hsplit.eq_prod_roots
    rw [h]
    simp only [Polynomial.coe_mul, Polynomial.coe_C]
    congr 1
    have hmp := map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := M))
      (β.roots.map (fun a => Polynomial.X - Polynomial.C a))
    have hmp' : (((β.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :
        Polynomial M) : PowerSeries M) =
        (β.roots.map (fun x => PowerSeries.X - PowerSeries.C x)).prod := by
      simpa [Function.comp_def, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_sub] using hmp
    change (((β.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :
      Polynomial M) : PowerSeries M) = _
    rw [hmp']
    simp [pf, L, Multiset.map_map, Function.comp_def, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_sub]
  let g : PowerSeries M := PowerSeries.C (β.leadingCoeff)⁻¹ * (L.map invFactor).prod
  have hg_disc : IsDisc b g := by
    have hC : IsDisc b (PowerSeries.C (β.leadingCoeff)⁻¹) := by
      change PowerSeries.IsRestricted b (PowerSeries.C (β.leadingCoeff)⁻¹)
      exact PowerSeries.isRestricted_C (c := b) _
    exact hC.mul (hprod_disc L hrootL)
  have hlead_ne : β.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hβ0
  have hβg : (β : PowerSeries M) * g = 1 := by
    rw [hβfacL]
    have hgdef : g = PowerSeries.C (β.leadingCoeff)⁻¹ * (L.map invFactor).prod := rfl
    rw [hgdef]
    have hrearr : PowerSeries.C β.leadingCoeff * (L.map pf).prod *
        (PowerSeries.C (β.leadingCoeff)⁻¹ * (L.map invFactor).prod) =
        (PowerSeries.C β.leadingCoeff * PowerSeries.C (β.leadingCoeff)⁻¹) *
          ((L.map pf).prod * (L.map invFactor).prod) := by ring
    rw [hrearr, hprod_inv L hrootL]
    have hco : PowerSeries.C β.leadingCoeff * PowerSeries.C (β.leadingCoeff)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hlead_ne, map_one]
    rw [hco, one_mul]
  have hg_eq : g = γ := by
    have h1 : g = g * ((β : PowerSeries M) * γ) := by rw [hγ, mul_one]
    rw [← mul_assoc] at h1
    rw [mul_comm g (β : PowerSeries M), hβg, one_mul] at h1
    exact h1
  rwa [← hg_eq]


private lemma l2b2_discNorm_poly_le {b : ℝ} (hb1 : 1 ≤ b) (P : Polynomial M) {D : ℕ}
    (hD : P.natDegree ≤ D) (hcoeff : ∀ n, ‖P.coeff n‖ ≤ 1) :
    discNorm b (P : PowerSeries M) ≤ b ^ D := by
  rw [discNorm, PowerSeries.gaussNorm_eq]
  refine Real.iSup_le (fun n => ?_) (pow_nonneg (by linarith [hb1]) D)
  rw [Polynomial.coeff_coe]
  by_cases h : P.coeff n = 0
  · rw [h, norm_zero, zero_mul]
    exact pow_nonneg (by linarith [hb1]) D
  · have hn : n ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero h
    have hnD : n ≤ D := hn.trans hD
    have h1 : ‖P.coeff n‖ ≤ 1 := hcoeff n
    have h2 : b ^ n ≤ b ^ D := pow_le_pow_right₀ hb1 hnD
    have hbn : 0 ≤ b ^ n := pow_nonneg (by linarith [hb1]) n
    calc ‖P.coeff n‖ * b ^ n ≤ 1 * b ^ D := mul_le_mul h1 h2 hbn (by norm_num)
      _ = b ^ D := one_mul _

private lemma l2b2_norm_eval_le_gaussNormMv {σ : Type*} [Fintype σ]
    (Q : MvPolynomial σ M) (δ : σ → M) {b : ℝ} (hb1 : 1 ≤ b)
    (hδ : ∀ i, ‖δ i‖ ≤ b) :
    ‖MvPolynomial.eval δ Q‖ ≤ gaussNormMv Q * b ^ Q.totalDegree := by
  classical
  have hbound_nonneg : 0 ≤ gaussNormMv Q * b ^ Q.totalDegree :=
    mul_nonneg (gaussNormMv_nonneg Q) (pow_nonneg (by linarith [hb1]) _)
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound_nonneg ?_
  intro μ hμ
  rw [MvPolynomial.eval_monomial]
  have hc : ‖Q.coeff μ‖ ≤ gaussNormMv Q := norm_coeff_le_gaussNormMv Q μ
  have hprod : ‖μ.prod (fun i e => δ i ^ e)‖ ≤ b ^ (∑ i ∈ μ.support, μ i) := by
    rw [Finsupp.prod, norm_prod]
    calc ∏ i ∈ μ.support, ‖δ i ^ μ i‖ ≤ ∏ i ∈ μ.support, b ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => by
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hδ i) _)
      _ = b ^ (∑ i ∈ μ.support, μ i) := by rw [Finset.prod_pow_eq_pow_sum]
  have hdeg : (∑ i ∈ μ.support, μ i) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hμ
  have hpow : b ^ (∑ i ∈ μ.support, μ i) ≤ b ^ Q.totalDegree := pow_le_pow_right₀ hb1 hdeg
  rw [norm_mul]
  calc ‖Q.coeff μ‖ * ‖μ.prod (fun i e => δ i ^ e)‖
      ≤ gaussNormMv Q * b ^ Q.totalDegree :=
        mul_le_mul hc (hprod.trans hpow) (norm_nonneg _) (gaussNormMv_nonneg Q)


private lemma l2b2_eventually_quadratic_le_geom {lam : ℝ} (hlam : 1 < lam) (C K : ℕ) :
    ∀ᶠ ℓ : ℕ in Filter.atTop,
      (C : ℝ) * ((ℓ : ℝ) + 1) + (ℓ : ℝ) ^ K ≤ lam ^ ℓ := by
  let J : ℕ := C + K + 5
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ J / lam ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt J hlam
  have hev := htend.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have hlarge : ∀ᶠ ℓ : ℕ in Filter.atTop, 2 ≤ ℓ ∧ C + 1 ≤ ℓ := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 (C + 1))] with ℓ hℓ
    omega
  filter_upwards [hev, hlarge] with ℓ hℓ hℓlarge
  have hℓ2 : 2 ≤ ℓ := hℓlarge.1
  have hℓC : C + 1 ≤ ℓ := hℓlarge.2
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hC : (C : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : C ≤ ℓ)
  have hterm1 : (C : ℝ) * ((ℓ : ℝ) + 1) ≤ (ℓ : ℝ) ^ J := by
    have h1 : (C : ℝ) * ((ℓ : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) ^ 2 := by
      have hc1 : (C : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
      calc (C : ℝ) * ((ℓ : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = ((ℓ : ℝ) + 1) ^ 2 := by ring
    have h2 : ((ℓ : ℝ) + 1) ^ 2 ≤ (4 : ℝ) * (ℓ : ℝ) ^ 2 := by
      have hle : (ℓ : ℝ) + 1 ≤ 2 * (ℓ : ℝ) := by linarith
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ (2 * (ℓ : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
        _ = (4 : ℝ) * (ℓ : ℝ) ^ 2 := by ring
    have h3 : (4 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 4 := by
      have hℓ2r : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hsq : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
      calc (4 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (ℓ : ℝ) ^ 4 := by ring
    have h4 : (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ J := pow_le_pow_right₀ hℓ1 (by dsimp [J]; omega)
    exact h1.trans (h2.trans (h3.trans h4))
  have hterm2 : (ℓ : ℝ) ^ K ≤ (ℓ : ℝ) ^ J :=
    pow_le_pow_right₀ hℓ1 (by dsimp [J]; omega)
  have hratio : (ℓ : ℝ) ^ J < (1 / 4) * lam ^ ℓ := by
    have hlampos : 0 < lam ^ (ℓ : ℕ) := pow_pos (by linarith) _
    rw [div_lt_iff₀ hlampos] at hℓ
    simpa [mul_comm] using hℓ
  have hsum : (C : ℝ) * ((ℓ : ℝ) + 1) + (ℓ : ℝ) ^ K ≤ 2 * (ℓ : ℝ) ^ J := by
    linarith
  have h2 : 2 * (ℓ : ℝ) ^ J < lam ^ ℓ := by
    have hp := pow_pos (by linarith : (0 : ℝ) < lam) ℓ
    nlinarith [hratio, hp]
  have hlampos : 0 < lam ^ (ℓ : ℕ) := pow_pos (by linarith) _
  linarith

private lemma l2b2_negligible_lam_pow {b lam : ℝ} (hb : 1 < b) (hlam : 1 < lam)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite) (C : ℕ) :
    Negligible 𝒰 b (fun ℓ : ℕ => b ^ ((C * (ℓ + 1) : ℕ) - lam ^ (ℓ : ℕ))) := by
  intro K
  let Q : ℕ → Prop := fun ℓ =>
    (C : ℝ) * ((ℓ : ℝ) + 1) + (ℓ : ℝ) ^ K ≤ lam ^ (ℓ : ℕ)
  have hev : ∀ᶠ ℓ : ℕ in Filter.atTop, Q ℓ := by
    simpa [Q] using l2b2_eventually_quadratic_le_geom (lam := lam) hlam C K
  have hevC : ∀ᶠ ℓ in (Filter.cofinite : Filter ℕ), Q ℓ := by
    simpa [Nat.cofinite_eq_atTop] using hev
  have hevU : ∀ᶠ ℓ in (𝒰 : Filter ℕ), Q ℓ := h𝒰 hevC
  filter_upwards [hevU] with ℓ hℓ
  have hle : ((C * (ℓ + 1) : ℕ) : ℝ) - lam ^ (ℓ : ℕ) ≤ -((ℓ : ℝ) ^ K) := by
    have h1 : ((C * (ℓ + 1) : ℕ) : ℝ) = (C : ℝ) * ((ℓ : ℝ) + 1) := by
      push_cast; ring
    rw [h1]
    have hℓ' : (C : ℝ) * ((ℓ : ℝ) + 1) + (ℓ : ℝ) ^ K ≤ lam ^ (ℓ : ℕ) := hℓ
    linarith
  exact Real.rpow_le_rpow_of_exponent_le hb.le hle


private lemma l2b2_totalDegree_polyToMv_le (S : FrobSystem 𝔽) (Q : Polynomial M) :
    (l2b2_polyToMv S Q).totalDegree ≤ Q.natDegree := by
  classical
  conv_lhs => rw [Polynomial.as_sum_range Q]
  change (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (S.h + 1)) M)
    (MvPolynomial.X (0 : Fin (S.h + 1)))
    (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (Q.coeff i))).totalDegree ≤
      Q.natDegree
  rw [Polynomial.eval₂_finsetSum]
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro n hn
  have hnle : n ≤ Q.natDegree := by
    rw [Finset.mem_range] at hn; omega
  by_cases ha : Q.coeff n = 0
  · simp [l2b2_polyToMv, Polynomial.eval₂_monomial, ha]
  · have hmon : Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (S.h + 1)) M)
        (MvPolynomial.X (0 : Fin (S.h + 1))) (Polynomial.monomial n (Q.coeff n)) =
        MvPolynomial.C (Q.coeff n) * MvPolynomial.X (0 : Fin (S.h + 1)) ^ n := by
      simp [Polynomial.eval₂_monomial]
    rw [hmon]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C (Q.coeff n) : MvPolynomial (Fin (S.h + 1)) M).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hX : (MvPolynomial.X (0 : Fin (S.h + 1)) ^ n :
        MvPolynomial (Fin (S.h + 1)) M).totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    rw [hC, zero_add]
    exact hX.trans hnle


private lemma l2b2_totalDegree_clearedPoly_le (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (x : Fin S.m → M)
    (A : Fin S.D → Polynomial M) (β : Polynomial M) (N R : ℕ)
    (hN : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ N)
    (hβ : β.natDegree ≤ R) (hA : ∀ k, (A k).natDegree ≤ R) :
    (l2b2_clearedPoly S P x A β N).totalDegree ≤ P.totalDegree + N * R := by
  classical
  unfold l2b2_clearedPoly
  refine MvPolynomial.totalDegree_finsetSum_le (d := P.totalDegree + N * R) ?_
  intro μ hμ
  let tzdeg : ℕ := ∑ j : Fin (S.h + 1), μ (S.itz j)
  let s : ℕ := ∑ k : Fin S.D, μ (S.iY k)
  have hsN : s ≤ N := hN μ hμ
  have htz : tzdeg ≤ P.totalDegree := by
    have huniv_eq : (∑ i : Fin S.NN, μ i) = ∑ i ∈ μ.support, μ i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi])
    have hle_univ : tzdeg ≤ ∑ i : Fin S.NN, μ i := by
      dsimp only [tzdeg]
      let f : Fin (S.h + 1) → Fin S.NN := fun j => S.itz j
      have hinj : Function.Injective f := by
        intro a b hab
        apply Fin.ext
        have hval := congrArg Fin.val hab
        dsimp [f, FrobSystem.itz] at hval
        simp [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      rw [← Finset.sum_image (f := fun i : Fin S.NN => μ i) (by
        intro a _ b _ hab; exact hinj hab)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intro i _ _; exact Nat.zero_le _)
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, -, rfl⟩ := hi
      exact Finset.mem_univ _
    calc tzdeg ≤ ∑ i : Fin S.NN, μ i := hle_univ
      _ = ∑ i ∈ μ.support, μ i := huniv_eq
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
  let px : MvPolynomial (Fin (S.h + 1)) M :=
    MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ)) *
      (∏ i : Fin S.m, MvPolynomial.C (x i) ^ μ (S.ix i))
  let tz : MvPolynomial (Fin (S.h + 1)) M :=
    ∏ j : Fin (S.h + 1), MvPolynomial.X j ^ μ (S.itz j)
  let Yterm : MvPolynomial (Fin (S.h + 1)) M :=
    (∏ k : Fin S.D, (l2b2_polyToMv S (A k)) ^ μ (S.iY k))
  have hpx : px.totalDegree = 0 := by
    have h1 : (∏ i : Fin S.m,
        (MvPolynomial.C (x i) : MvPolynomial (Fin (S.h + 1)) M) ^ μ (S.ix i)).totalDegree = 0 := by
      have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
        (fun i : Fin S.m => (MvPolynomial.C (x i) : MvPolynomial (Fin (S.h + 1)) M) ^ μ (S.ix i))
      have hsum0 : (∑ i : Fin S.m,
          ((MvPolynomial.C (x i) : MvPolynomial (Fin (S.h + 1)) M) ^ μ (S.ix i)).totalDegree) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        refine le_antisymm ?_ (Nat.zero_le _)
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, mul_zero]
      have hle := hprod.trans (le_of_eq hsum0)
      exact Nat.eq_zero_of_le_zero hle
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ)) : MvPolynomial (Fin (S.h + 1)) M)
      (∏ i : Fin S.m, (MvPolynomial.C (x i) : MvPolynomial (Fin (S.h + 1)) M) ^ μ (S.ix i))
    have hCdeg : (MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ)) :
        MvPolynomial (Fin (S.h + 1)) M).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have hle := hmul.trans (le_of_eq (by rw [hCdeg, h1, Nat.add_zero]))
    exact Nat.eq_zero_of_le_zero hle
  have htzdeg : tz.totalDegree ≤ tzdeg := by
    have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun j : Fin (S.h + 1) => (MvPolynomial.X j : MvPolynomial (Fin (S.h + 1)) M) ^ μ (S.itz j))
    refine hprod.trans ?_
    dsimp only [tzdeg]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, mul_one]
  have hβdeg : (l2b2_polyToMv S β).totalDegree ≤ R :=
    (l2b2_totalDegree_polyToMv_le S β).trans hβ
  have hβpow : ((l2b2_polyToMv S β) ^ (N - s)).totalDegree ≤ (N - s) * R := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul_left (N - s) hβdeg
  have hYdeg : Yterm.totalDegree ≤ R * s := by
    have hprod := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun k : Fin S.D => (l2b2_polyToMv S (A k)) ^ μ (S.iY k))
    refine hprod.trans ?_
    have hsum : (∑ k : Fin S.D, ((l2b2_polyToMv S (A k)) ^ μ (S.iY k)).totalDegree) ≤
        ∑ k : Fin S.D, μ (S.iY k) * R := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hAk : (l2b2_polyToMv S (A k)).totalDegree ≤ R :=
        (l2b2_totalDegree_polyToMv_le S (A k)).trans (hA k)
      exact Nat.mul_le_mul_left _ hAk
    refine hsum.trans (le_of_eq ?_)
    dsimp only [s]
    rw [← Finset.sum_mul, mul_comm]
  have hterm_eq : MvPolynomial.C (algebraMap 𝔽 M (P.coeff μ)) *
      (∏ i : Fin S.m, MvPolynomial.C (x i) ^ μ (S.ix i)) *
      (∏ j : Fin (S.h + 1), MvPolynomial.X j ^ μ (S.itz j)) *
      (l2b2_polyToMv S β) ^ (N - s) *
      (∏ k : Fin S.D, (l2b2_polyToMv S (A k)) ^ μ (S.iY k)) =
      ((px * tz) * (l2b2_polyToMv S β) ^ (N - s)) * Yterm := rfl
  rw [hterm_eq]
  have hstep1 : ((px * tz) * (l2b2_polyToMv S β) ^ (N - s)).totalDegree ≤
      (px.totalDegree + tz.totalDegree) + (N - s) * R := by
    have h := MvPolynomial.totalDegree_mul (px * tz) ((l2b2_polyToMv S β) ^ (N - s))
    have h2 := MvPolynomial.totalDegree_mul px tz
    omega
  have hstep2 : (((px * tz) * (l2b2_polyToMv S β) ^ (N - s)) * Yterm).totalDegree ≤
      (((px * tz) * (l2b2_polyToMv S β) ^ (N - s)).totalDegree) + Yterm.totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have hmain : (((px * tz) * (l2b2_polyToMv S β) ^ (N - s)) * Yterm).totalDegree ≤
      tzdeg + (N - s) * R + R * s := by
    have hA := hstep2.trans (Nat.add_le_add_right hstep1 _)
    omega
  have hNsR : (N - s) * R + R * s = N * R := by
    rw [mul_comm R s]
    rw [← Nat.add_mul]
    congr 1
    omega
  have hbound : tzdeg + (N - s) * R + R * s ≤ P.totalDegree + N * R := by
    omega
  exact hmain.trans hbound


private lemma l2b2_discNorm_nonneg (f : PowerSeries M) (b : ℝ) : 0 ≤ discNorm b f := by
  rw [discNorm]
  exact PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) b f (fun _ => norm_nonneg _)

private lemma l2b2_discNorm_one_poly_eq_one (P : Polynomial M) {R : ℕ}
    (hdeg : P.natDegree ≤ R) (hcoeff : ∀ n, ‖P.coeff n‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) :
    discNorm 1 (P : PowerSeries M) = 1 := by
  have hle : discNorm 1 (P : PowerSeries M) ≤ 1 := by
    have := l2b2_discNorm_poly_le (M := M) (b := 1) (by norm_num) P (D := R) hdeg hcoeff
    simpa using this
  have hge : 1 ≤ discNorm 1 (P : PowerSeries M) := by
    have hub : ∀ n, ‖PowerSeries.coeff n (P : PowerSeries M)‖ * (1 : ℝ) ^ n ≤ 1 := by
      intro n
      rw [Polynomial.coeff_coe, one_pow, mul_one]
      exact hcoeff n
    have hbdd : BddAbove (Set.range fun n : ℕ =>
        ‖PowerSeries.coeff n (P : PowerSeries M)‖ * (1 : ℝ) ^ n) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hub n
    have hle' : PowerSeries.gaussNorm (fun x => ‖x‖) 1 (P : PowerSeries M) =
        discNorm 1 (P : PowerSeries M) := rfl
    rw [← hle', PowerSeries.gaussNorm_eq]
    have h0' := le_ciSup hbdd 0
    have hc0 : ‖PowerSeries.coeff 0 (P : PowerSeries M)‖ * (1 : ℝ) ^ 0 = 1 := by
      rw [Polynomial.coeff_coe, one_pow, mul_one]; exact h0
    simpa [Polynomial.coeff_coe, one_pow, mul_one, h0] using h0'
  exact le_antisymm hle hge

private lemma l2b2_aeval_sect_eq (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    MvPolynomial.aeval (R := 𝔽) (S.Sect x) P =
      MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.aeval S.SectPoly P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, hp]
      rfl

set_option maxHeartbeats 1000000 in
private lemma l2b2_sect_bound
    (S : FrobSystem 𝔽) {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
    {η : Fin S.m → L} {G : Fin S.D → PowerSeries M}
    {Gk : Fin S.D → GaussCompletion M (S.h + 1)}
    (Hpt : IsFrobPoint S Gf amb η G)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+*
      GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hGdisc : ∀ k, IsDisc ‖Gf.θ‖ (G k) ∧ discNorm ‖Gf.θ‖ (G k) ≤ C0)
    (P : MvPolynomial (Fin S.NN) 𝔽) {D R : ℕ} (hPdeg : P.totalDegree ≤ D)
    (A : Fin S.D → Polynomial M) (β : Polynomial M) (γ : PowerSeries M)
    (hβdeg : β.natDegree ≤ R) (hAdeg : ∀ k, (A k).natDegree ≤ R)
    (hβcoeff : ∀ n, ‖β.coeff n‖ ≤ 1) (hβ0 : ‖β.coeff 0‖ = 1)
    (hβeval : ∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ → ‖β.eval τ‖ = 1)
    (hβγ : (β : PowerSeries M) * γ = 1)
    {δapprox : ℝ} (hδapprox0 : 0 ≤ δapprox)
    (happrox : ∀ k, discNorm ‖Gf.θ‖
      (((A k : Polynomial M) : PowerSeries M) * γ - G k) ≤ δapprox)
    {ε : ℝ} (hWsmall : ‖MvPolynomial.aeval (R := 𝔽)
      (frobPointK S amb η Gk) P‖ ≤ ε) (hε0 : 0 ≤ ε) :
    let b : ℝ := ‖Gf.θ‖
    let δK : ℝ := b ^ R * δapprox
    let Rθb : ℝ := b ^ R * (C0 + δapprox)
    let xsup : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
    let RbK : ℝ := max 1 (max C0 (max xsup δK))
    let RbM : ℝ := max 1 (max b (max C0 (max xsup Rθb)))
    let degQ : ℕ := D * (R + 1)
    ‖MvPolynomial.aeval (R := 𝔽) (S.Sect (fun i => amb.ι (η i))) P‖ ≤
      b ^ degQ * (RbK ^ D * (ε + δK)) + RbM ^ D * δapprox := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) := isUltrametricDist_gaussCompletion
  let b : ℝ := ‖Gf.θ‖
  have hb : 1 < b := Gf.one_lt_norm_theta
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ b := le_of_lt hb
  have hGdisc_b : ∀ k, IsDisc b (G k) ∧ discNorm b (G k) ≤ C0 := by
    intro k; exact hGdisc k
  have happrox_b : ∀ k, discNorm b
      (((A k : Polynomial M) : PowerSeries M) * γ - G k) ≤ δapprox := by
    intro k; exact happrox k
  let xη : Fin S.m → M := fun i => amb.ι (η i)
  let δ : Fin (S.h + 1) → M := fun j => amb.ι (Gf.marking j)
  have hδ0 : δ 0 = amb.ι Gf.θ := by simp [δ, GaussField.marking]
  have hθnorm : ‖δ 0‖ = b := by rw [hδ0]; exact (amb.isometry Gf.θ).trans rfl
  have hδ_bound : ∀ j, ‖δ j‖ ≤ b := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hθnorm]
    · dsimp [δ]
      rw [amb.isometry]
      have h1 : ‖Gf.marking i.succ‖ = 1 := by simp [GaussField.marking, Gf.norm_zeta]
      rw [h1]
      linarith
  have hxη_aeval_y : ∀ k, MvPolynomial.aeval (R := 𝔽) xη (S.y k) = psEval (G k) (δ 0) := by
    intro k
    have hmap : MvPolynomial.aeval (R := 𝔽) xη (S.y k) =
        amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.y k)) := by
      have hcomp : (MvPolynomial.aeval (R := 𝔽) xη).toRingHom =
          amb.ι.toRingHom.comp (MvPolynomial.aeval (R := 𝔽) η).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [xη, amb.ι.commutes]
        · intro i; simp [xη]
      exact congrArg (fun φ => φ (S.y k)) hcomp
    rw [hmap, ← Hpt.init k, hδ0]
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1 : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1, amb.isometry, Gf.norm_const c hc]
  have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
    intro c
    have h1 : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1, norm_gaussC]
    exact hF_M c
  let δK : ℝ := b ^ R * δapprox
  have hδK0 : 0 ≤ δK := mul_nonneg (pow_nonneg hb0.le R) hδapprox0
  let Rθb : ℝ := b ^ R * (C0 + δapprox)
  have hRθb0 : 0 ≤ Rθb := mul_nonneg (pow_nonneg hb0.le R) (by linarith)
  let xsup : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
  have hxsup0 : 0 ≤ xsup := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hxsup_bound : ∀ i : Fin S.m, ‖xη i‖ ≤ xsup := by
    intro i
    dsimp only [xsup, xη]
    exact Finset.single_le_sum (f := fun j : Fin S.m => ‖amb.ι (η j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  let RbK : ℝ := max 1 (max C0 (max xsup δK))
  let RbM : ℝ := max 1 (max b (max C0 (max xsup Rθb)))
  have hRbK1 : 1 ≤ RbK := le_max_left 1 _
  have hRbK_x : xsup ≤ RbK := by
    dsimp only [RbK]
    exact ((le_max_left xsup δK).trans (le_max_right C0 _)).trans (le_max_right 1 _)
  have hRbK_C0 : C0 ≤ RbK := by
    dsimp only [RbK]
    exact (le_max_left C0 (max xsup δK)).trans (le_max_right 1 _)
  have hRbK_δK : δK ≤ RbK := by
    dsimp only [RbK]
    exact ((le_max_right xsup δK).trans (le_max_right C0 _)).trans (le_max_right 1 _)
  have hRbM1 : 1 ≤ RbM := le_max_left 1 _
  have hRbM_b : b ≤ RbM := by
    dsimp only [RbM]
    exact (le_max_left b (max C0 (max xsup Rθb))).trans (le_max_right 1 _)
  have hRbM_C0 : C0 ≤ RbM := by
    dsimp only [RbM]
    exact ((le_max_left C0 (max xsup Rθb)).trans (le_max_right b _)).trans (le_max_right 1 _)
  have hRbM_x : xsup ≤ RbM := by
    dsimp only [RbM]
    exact (((le_max_left xsup Rθb).trans (le_max_right C0 _)).trans (le_max_right b _)).trans
      (le_max_right 1 _)
  have hRbM_Rθb : Rθb ≤ RbM := by
    dsimp only [RbM]
    exact (((le_max_right xsup Rθb).trans (le_max_right C0 _)).trans (le_max_right b _)).trans
      (le_max_right 1 _)
  let toR : Polynomial M → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun Q =>
    TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) Q
  let βK : GaussCompletion M (S.h + 1) := κ (toR β)
  let AK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => κ (toR (A k))
  let yK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => AK k / βK
  have hκpoly : ∀ Q : Polynomial M,
      κ (toR Q) = gaussPoly M (S.h + 1) (l2b2_polyToMv S Q) :=
    fun Q => l2b2_kappa_poly S κ hκC hκt Q
  have hβK_norm1 : ‖βK‖ = 1 := by
    have hdisc_eq := l2b2_discNorm_one_poly_eq_one β (R := R) hβdeg hβcoeff hβ0
    have hβrestr : (β : PowerSeries M) ∈ PowerSeries.IsRestricted.subring (R := M) 1 := by
      change PowerSeries.IsRestricted (1 : ℝ) (β : PowerSeries M)
      have := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (isDisc_poly β hb0)
      exact this.1
    have helem_eq : (⟨(β : PowerSeries M), hβrestr⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) = toR β := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) β).symm
    dsimp only [βK]
    rw [← helem_eq, hκnorm]
    change discNorm 1 (β : PowerSeries M) = 1
    exact hdisc_eq
  have hβK_ne : βK ≠ 0 := by
    intro h0
    have : ‖βK‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hγdisc : IsDisc b γ := l2b2_isDisc_inv_poly hb0 β hβeval γ hβγ
  have hβdisc_b : IsDisc b (β : PowerSeries M) := isDisc_poly β hb0
  have hβdisc_le : discNorm b (β : PowerSeries M) ≤ b ^ R := by
    have := l2b2_discNorm_poly_le (M := M) (b := b) hb1 β (D := R) hβdeg hβcoeff
    simpa using this
  have hAdisc : ∀ k, IsDisc b ((A k : Polynomial M) : PowerSeries M) :=
    fun k => isDisc_poly (A k) hb0
  have hAγdisc : ∀ k, IsDisc b (((A k : Polynomial M) : PowerSeries M) * γ) :=
    fun k => (hAdisc k).mul hγdisc
  have hdiffdisc : ∀ k, IsDisc b (((A k : Polynomial M) : PowerSeries M) * γ - G k) :=
    fun k => (hAγdisc k).sub (hGdisc k).1
  have hAγ_le : ∀ k, discNorm b (((A k : Polynomial M) : PowerSeries M) * γ) ≤
      C0 + δapprox := by
    intro k
    have hsplit : ((A k : Polynomial M) : PowerSeries M) * γ =
        G k + (((A k : Polynomial M) : PowerSeries M) * γ - G k) := by ring
    rw [hsplit]
    have hle := discNorm_add_le hb0 (hGdisc_b k).1 (hdiffdisc k)
    have h1 := (hGdisc_b k).2
    have h2 := happrox_b k
    calc discNorm b (G k + (((A k : Polynomial M) : PowerSeries M) * γ - G k))
        ≤ max (discNorm b (G k))
            (discNorm b (((A k : Polynomial M) : PowerSeries M) * γ - G k)) := hle
      _ ≤ C0 + δapprox := max_le (h1.trans (le_add_of_nonneg_right hδapprox0))
          (h2.trans (le_add_of_nonneg_left hC0))
  have hAdisc_le : ∀ k, discNorm b ((A k : Polynomial M) : PowerSeries M) ≤
      b ^ R * (C0 + δapprox) := by
    intro k
    have hmul : ((A k : Polynomial M) : PowerSeries M) =
        (β : PowerSeries M) * (((A k : Polynomial M) : PowerSeries M) * γ) := by
      calc ((A k : Polynomial M) : PowerSeries M)
          = ((A k : Polynomial M) : PowerSeries M) * 1 := (mul_one _).symm
        _ = ((A k : Polynomial M) : PowerSeries M) * ((β : PowerSeries M) * γ) := by rw [hβγ]
        _ = (β : PowerSeries M) * (((A k : Polynomial M) : PowerSeries M) * γ) := by ring
    rw [hmul, discNorm_mul hb0 hβdisc_b (hAγdisc k)]
    have hy0 : 0 ≤ discNorm b (((A k : Polynomial M) : PowerSeries M) * γ) :=
      l2b2_discNorm_nonneg _ b
    have hbpow0 : 0 ≤ b ^ R := pow_nonneg hb0.le R
    have := mul_le_mul hβdisc_le (hAγ_le k) hy0 hbpow0
    simpa using this
  have hβevalθ : ‖β.eval (δ 0)‖ = 1 := by
    exact hβeval (δ 0) (by rw [hθnorm])
  have hβevalθ_ne : β.eval (δ 0) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hβevalθ; norm_num at hβevalθ
  let yR : Fin S.D → M := fun k => (A k).eval (δ 0) / β.eval (δ 0)
  have hRθ_norm : ∀ k, ‖yR k‖ ≤ Rθb := by
    intro k
    have hAval : ‖(A k).eval (δ 0)‖ ≤ discNorm b ((A k : Polynomial M) : PowerSeries M) := by
      rw [← psEval_poly_coe_aux (A k) (δ 0)]
      exact (summable_eval_of_isDisc hb0 (hAdisc k) (by rw [hθnorm])).2
    dsimp [yR]
    rw [norm_div, hβevalθ, div_one]
    exact hAval.trans (hAdisc_le k)
  have hγeval : psEval γ (δ 0) = (β.eval (δ 0))⁻¹ := by
    have hmul_eval := psEval_mul_poly_aux (M := M) β γ (δ 0) hb0 hγdisc
      (by rw [hθnorm])
    have h1 : β.eval (δ 0) * psEval γ (δ 0) = 1 := by
      have hps1 : psEval (1 : PowerSeries M) (δ 0) = 1 := by
        rw [← Polynomial.coe_one]
        rw [psEval_poly_coe_aux]
        simp
      rw [← hmul_eval, hβγ]
      exact hps1
    refine mul_left_cancel₀ hβevalθ_ne ?_
    rw [h1, mul_inv_cancel₀ hβevalθ_ne]
  have hRθ_close : ∀ k, ‖yR k - psEval (G k) (δ 0)‖ ≤ δapprox := by
    intro k
    have hAγ_eval : psEval (((A k : Polynomial M) : PowerSeries M) * γ) (δ 0) =
        (A k).eval (δ 0) / β.eval (δ 0) := by
      rw [psEval_mul_poly_aux (A k) γ (δ 0) hb0 hγdisc (by rw [hθnorm]), hγeval,
        div_eq_mul_inv]
    have hdiff_eval : psEval (((A k : Polynomial M) : PowerSeries M) * γ - G k) (δ 0) =
        psEval (((A k : Polynomial M) : PowerSeries M) * γ) (δ 0) -
          psEval (G k) (δ 0) := by
      have hsum := psEval_add_aux (M := M)
        (f := (((A k : Polynomial M) : PowerSeries M) * γ - G k)) (g := G k) (δ 0) hb0
        (hdiffdisc k) (hGdisc_b k).1 (by rw [hθnorm])
      have hval : (((A k : Polynomial M) : PowerSeries M) * γ - G k) + G k =
          (((A k : Polynomial M) : PowerSeries M) * γ) := by ring
      rw [hval] at hsum
      rw [hsum]; ring
    dsimp only [yR]
    rw [← hAγ_eval, ← hdiff_eval]
    exact (summable_eval_of_isDisc hb0 (hdiffdisc k) (by rw [hθnorm])).2.trans (happrox k)
  let pt0 : Fin S.NN → GaussCompletion M (S.h + 1) := frobPointK S amb η Gk
  let xgK : Fin S.m → GaussCompletion M (S.h + 1) := fun i => gaussC M (S.h + 1) (xη i)
  let δKv : Fin (S.h + 1) → GaussCompletion M (S.h + 1) := fun j => gaussVar M (S.h + 1) j
  let vK : Fin S.NN → GaussCompletion M (S.h + 1) := l2b2_pt xgK δKv yK
  have hG1 : ∀ k, IsDisc 1 (G k) := fun k =>
    (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc_b k).1).1
  have hGk_eq : ∀ k, Gk k = κ ⟨G k, hG1 k⟩ := by
    intro k
    obtain ⟨hk, hGk⟩ := hκG k
    rw [hGk]
  have hβ1 : IsDisc 1 (β : PowerSeries M) := isDisc_poly β zero_lt_one
  have hγ1 : IsDisc 1 γ := (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hγdisc).1
  have hA1 : ∀ k, IsDisc 1 ((A k : Polynomial M) : PowerSeries M) :=
    fun k => isDisc_poly (A k) zero_lt_one
  let eβ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) := ⟨(β : PowerSeries M), hβ1⟩
  let eγ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) := ⟨γ, hγ1⟩
  let eA : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun k => ⟨((A k : Polynomial M) : PowerSeries M), hA1 k⟩
  let eG : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun k => ⟨G k, hG1 k⟩
  have hκeβ : κ eβ = βK := by
    have h : eβ = toR β := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) β).symm
    rw [h]
  have hκeγ_mul : βK * κ eγ = 1 := by
    have hsub : eβ * eγ = 1 := by
      apply Subtype.ext
      change (β : PowerSeries M) * γ = 1
      exact hβγ
    have h1 : κ (eβ * eγ) = κ 1 := by rw [hsub]
    rw [RingHom.map_mul κ eβ eγ, hκeβ] at h1
    simpa using h1
  have hκeA : ∀ k, κ (eA k) = AK k := by
    intro k
    have h : eA k = toR (A k) := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) (A k)).symm
    rw [h]
  have hκeG : ∀ k, κ (eG k) = Gk k := by intro k; rw [hGk_eq k]
  have hprod1 : ∀ k, IsDisc 1 ((β : PowerSeries M) *
      (((A k : Polynomial M) : PowerSeries M) * γ - G k)) := by
    intro k
    have hγ1' : IsDisc 1 γ := hγ1
    have hAγ1 : IsDisc 1 (((A k : Polynomial M) : PowerSeries M) * γ) := (hA1 k).mul hγ1'
    exact hβ1.mul (hAγ1.sub (hG1 k))
  have hκ_prod : ∀ k, κ ⟨(β : PowerSeries M) *
      (((A k : Polynomial M) : PowerSeries M) * γ - G k), hprod1 k⟩ =
      AK k - βK * Gk k := by
    intro k
    let eD : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
      ⟨(β : PowerSeries M) * (((A k : Polynomial M) : PowerSeries M) * γ - G k), hprod1 k⟩
    have hsub : eD = eβ * (eA k * eγ - eG k) := by
      apply Subtype.ext
      change (β : PowerSeries M) * (((A k : Polynomial M) : PowerSeries M) * γ - G k) =
        (β : PowerSeries M) * (((A k : Polynomial M) : PowerSeries M) * γ - G k)
      rfl
    have h1 : κ eD = κ eβ * (κ (eA k) * κ eγ - κ (eG k)) := by
      rw [hsub, RingHom.map_mul κ eβ _, RingHom.map_sub κ _ (eG k),
        RingHom.map_mul κ (eA k) eγ]
    rw [h1, hκeβ, hκeA k, hκeG k, mul_sub, ← mul_assoc, mul_comm βK (AK k), mul_assoc,
      hκeγ_mul, mul_one]
  have hYdiff : ∀ k, ‖Gk k - yK k‖ ≤ δK := by
    intro k
    have hprodDdisc_b : IsDisc b ((β : PowerSeries M) *
        (((A k : Polynomial M) : PowerSeries M) * γ - G k)) :=
      hβdisc_b.mul (hdiffdisc k)
    have hnorm_prod : ‖κ ⟨(β : PowerSeries M) *
        (((A k : Polynomial M) : PowerSeries M) * γ - G k), hprod1 k⟩‖ ≤ δK := by
      rw [hκnorm]
      have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hprodDdisc_b
      calc discNorm 1 ((β : PowerSeries M) *
            (((A k : Polynomial M) : PowerSeries M) * γ - G k))
          ≤ discNorm b ((β : PowerSeries M) *
            (((A k : Polynomial M) : PowerSeries M) * γ - G k)) := hmono.2
        _ = discNorm b (β : PowerSeries M) *
              discNorm b (((A k : Polynomial M) : PowerSeries M) * γ - G k) :=
            discNorm_mul hb0 hβdisc_b (hdiffdisc k)
        _ ≤ b ^ R * δapprox :=
            mul_le_mul hβdisc_le (happrox_b k) (l2b2_discNorm_nonneg _ b)
              (pow_nonneg hb0.le R)
        _ = δK := rfl
    have hmulnorm : ‖Gk k - yK k‖ = ‖βK * (Gk k - yK k)‖ := by
      rw [norm_mul, hβK_norm1, one_mul]
    have hyK : βK * yK k = AK k := by
      dsimp only [yK]
      field_simp [hβK_ne]
    have hmul_eq : βK * (Gk k - yK k) =
        -κ ⟨(β : PowerSeries M) *
          (((A k : Polynomial M) : PowerSeries M) * γ - G k), hprod1 k⟩ := by
      rw [mul_sub, hyK, hκ_prod k]
      ring
    rw [hmulnorm, hmul_eq, norm_neg]
    exact hnorm_prod
  have hGk_C0 : ∀ k, ‖Gk k‖ ≤ C0 := by
    intro k
    rw [hGk_eq k, hκnorm]
    change discNorm 1 (G k) ≤ C0
    have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc_b k).1
    exact hmono.2.trans (hGdisc_b k).2
  have hY_norm : ∀ k, ‖yK k‖ ≤ RbK := by
    intro k
    have hsub : yK k = Gk k + (-(Gk k - yK k)) := by ring
    rw [hsub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hGk_C0 k).trans hRbK_C0
    · rw [norm_neg]
      exact (hYdiff k).trans hRbK_δK
  have hpt0_norm : ∀ i : Fin S.NN, ‖pt0 i‖ ≤ RbK := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖pt0 (S.ix j)‖ ≤ RbK
        rw [show pt0 (S.ix j) = gaussC M (S.h + 1) (xη j) by
          simp [pt0, frobPointK, FrobSystem.ix, xη]]
        rw [norm_gaussC]
        exact (hxsup_bound j).trans hRbK_x
      · change ‖pt0 (S.itz t)‖ ≤ RbK
        rw [show pt0 (S.itz t) = gaussVar M (S.h + 1) t by
          simp [pt0, frobPointK, FrobSystem.itz]]
        rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRbK1
    · change ‖pt0 (S.iY k)‖ ≤ RbK
      rw [show pt0 (S.iY k) = Gk k by simp [pt0, frobPointK, FrobSystem.iY]]
      exact (hGk_C0 k).trans hRbK_C0
  have hvK_norm : ∀ i : Fin S.NN, ‖vK i‖ ≤ RbK := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vK (S.ix j)‖ ≤ RbK
        rw [show vK (S.ix j) = xgK j by
          change l2b2_pt xgK δKv yK (S.ix j) = xgK j
          exact l2b2_pt_ix xgK δKv yK j]
        dsimp only [xgK]
        rw [norm_gaussC]
        exact (hxsup_bound j).trans hRbK_x
      · change ‖vK (S.itz t)‖ ≤ RbK
        rw [show vK (S.itz t) = δKv t by
          change l2b2_pt xgK δKv yK (S.itz t) = δKv t
          exact l2b2_pt_itz xgK δKv yK t]
        dsimp only [δKv]
        rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRbK1
    · change ‖vK (S.iY k)‖ ≤ RbK
      rw [show vK (S.iY k) = yK k by
        change l2b2_pt xgK δKv yK (S.iY k) = yK k
        exact l2b2_pt_iY xgK δKv yK k]
      exact hY_norm k
  have hpt_diff : ∀ i : Fin S.NN, ‖pt0 i - vK i‖ ≤ δK := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖pt0 (S.ix j) - vK (S.ix j)‖ ≤ δK
        have hp : pt0 (S.ix j) = gaussC M (S.h + 1) (xη j) := by
          simp [pt0, frobPointK, FrobSystem.ix, xη]
        have hv : vK (S.ix j) = xgK j := by
          change l2b2_pt xgK δKv yK (S.ix j) = xgK j
          exact l2b2_pt_ix xgK δKv yK j
        have hx : gaussC M (S.h + 1) (xη j) = xgK j := rfl
        rw [hp, hv, hx, sub_self, norm_zero]
        exact hδK0
      · change ‖pt0 (S.itz t) - vK (S.itz t)‖ ≤ δK
        have hp : pt0 (S.itz t) = gaussVar M (S.h + 1) t := by
          simp [pt0, frobPointK, FrobSystem.itz]
        have hv : vK (S.itz t) = δKv t := by
          change l2b2_pt xgK δKv yK (S.itz t) = δKv t
          exact l2b2_pt_itz xgK δKv yK t
        have hx : gaussVar M (S.h + 1) t = δKv t := rfl
        rw [hp, hv, hx, sub_self, norm_zero]
        exact hδK0
    · change ‖pt0 (S.iY k) - vK (S.iY k)‖ ≤ δK
      have hp : pt0 (S.iY k) = Gk k := by simp [pt0, frobPointK, FrobSystem.iY]
      have hv : vK (S.iY k) = yK k := by
        change l2b2_pt xgK δKv yK (S.iY k) = yK k
        exact l2b2_pt_iY xgK δKv yK k
      rw [hp, hv]
      exact hYdiff k
  have hK_lip := norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1)) hF_K P pt0 vK
    (Rb := RbK) (δ := δK) hRbK1 hδK0 hpt0_norm hvK_norm hpt_diff (d := D) hPdeg
  have hpt0_small : ‖MvPolynomial.aeval (R := 𝔽) pt0 P‖ ≤ ε := hWsmall
  have hKbound : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ ≤ ε + RbK ^ D * δK := by
    have heq : MvPolynomial.aeval (R := 𝔽) vK P =
        MvPolynomial.aeval (R := 𝔽) pt0 P -
          (MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P) := by
      ring
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    linarith
  let Q : MvPolynomial (Fin (S.h + 1)) M := l2b2_clearedPoly S P xη A β D
  have hND : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ D := by
    intro μ hμ
    have huniv_eq : (∑ i : Fin S.NN, μ i) = ∑ i ∈ μ.support, μ i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi])
    have hle_univ : (∑ k : Fin S.D, μ (S.iY k)) ≤ ∑ i : Fin S.NN, μ i := by
      let f : Fin S.D → Fin S.NN := fun k => S.iY k
      have hinj : Function.Injective f := by
        intro a b hab
        apply Fin.ext
        have hval := congrArg Fin.val hab
        dsimp [f, FrobSystem.iY] at hval
        simp at hval
        omega
      rw [← Finset.sum_image (f := fun i : Fin S.NN => μ i) (by
        intro a _ b _ hab; exact hinj hab)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intro i _ _; exact Nat.zero_le _)
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, -, rfl⟩ := hi
      exact Finset.mem_univ _
    calc (∑ k : Fin S.D, μ (S.iY k)) ≤ ∑ i : Fin S.NN, μ i := hle_univ
      _ = ∑ i ∈ μ.support, μ i := huniv_eq
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
      _ ≤ D := hPdeg
  have hQdeg : Q.totalDegree ≤ D * (R + 1) := by
    have h := l2b2_totalDegree_clearedPoly_le S P xη A β D R hND hβdeg hAdeg
    dsimp only [Q]
    have h' : P.totalDegree + D * R ≤ D + D * R := Nat.add_le_add_right hPdeg _
    have heq : D + D * R = D * (R + 1) := by ring
    exact h.trans (h'.trans (le_of_eq heq))
  have hβK_gauss : gaussPoly M (S.h + 1) (l2b2_polyToMv S β) = βK := by
    rw [← hκpoly β]
  have hβK_gauss_ne : gaussPoly M (S.h + 1) (l2b2_polyToMv S β) ≠ 0 := by
    rw [hβK_gauss]; exact hβK_ne
  have hQ_gauss0 := l2b2_gaussPoly_clearedPoly S P xη A β D hND κ hκC hκt hβK_gauss_ne
  have hQ_gauss : gaussPoly M (S.h + 1) Q =
      βK ^ D * MvPolynomial.aeval (R := 𝔽) vK P := by
    simpa [Q, βK, AK, yK, xgK, δKv, vK, toR, l2b2_pt, hβK_gauss] using hQ_gauss0
  have hQnorm_eq : ‖gaussPoly M (S.h + 1) Q‖ =
      ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by
    rw [hQ_gauss, norm_mul, norm_pow, hβK_norm1, one_pow, one_mul]
  have hQeval_le : ‖MvPolynomial.eval δ Q‖ ≤
      b ^ (D * (R + 1)) * ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by
    have h1 := l2b2_norm_eval_le_gaussNormMv (M := M) Q δ hb1 hδ_bound
    have hgn : gaussNormMv Q = ‖gaussPoly M (S.h + 1) Q‖ := (norm_gaussPoly Q).symm
    rw [hgn] at h1
    have hpow : b ^ Q.totalDegree ≤ b ^ (D * (R + 1)) := pow_le_pow_right₀ hb1 hQdeg
    have hgn0 : 0 ≤ ‖gaussPoly M (S.h + 1) Q‖ := norm_nonneg _
    calc ‖MvPolynomial.eval δ Q‖
        ≤ ‖gaussPoly M (S.h + 1) Q‖ * b ^ Q.totalDegree := h1
      _ ≤ ‖gaussPoly M (S.h + 1) Q‖ * b ^ (D * (R + 1)) :=
          mul_le_mul_of_nonneg_left hpow hgn0
      _ = b ^ (D * (R + 1)) * ‖gaussPoly M (S.h + 1) Q‖ := by ring
      _ = b ^ (D * (R + 1)) * ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by rw [hQnorm_eq]
  have hQ_eval := l2b2_eval_clearedPoly S P xη A β D hND δ hβevalθ_ne
  have hvR_eval_le : ‖MvPolynomial.aeval (R := 𝔽)
      (l2b2_pt xη δ yR) P‖ ≤ b ^ (D * (R + 1)) * ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by
    have hQe' : MvPolynomial.eval δ Q =
        (β.eval (δ 0)) ^ D * MvPolynomial.aeval (R := 𝔽)
          (l2b2_pt xη δ (fun k => (A k).eval (δ 0) / β.eval (δ 0))) P := by
      simpa [Q] using hQ_eval
    have hnorm_eval : ‖MvPolynomial.eval δ Q‖ =
        ‖MvPolynomial.aeval (R := 𝔽) (l2b2_pt xη δ yR) P‖ := by
      rw [hQe', norm_mul, norm_pow, hβevalθ, one_pow, one_mul]
    rw [← hnorm_eval]
    exact hQeval_le
  let yG : Fin S.D → M := fun k => psEval (G k) (δ 0)
  let vR : Fin S.NN → M := l2b2_pt xη δ yR
  let vG : Fin S.NN → M := l2b2_pt xη δ yG
  have hSect_eq : S.Sect xη = vG := by
    funext i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change S.Sect xη (S.ix j) = vG (S.ix j)
        have hv : vG (S.ix j) = xη j := by
          change l2b2_pt xη δ yG (S.ix j) = xη j
          exact l2b2_pt_ix xη δ yG j
        rw [hv]
        simp [FrobSystem.Sect, FrobSystem.SectPoly, FrobSystem.ix, xη]
      · change S.Sect xη (S.itz t) = vG (S.itz t)
        have hv : vG (S.itz t) = δ t := by
          change l2b2_pt xη δ yG (S.itz t) = δ t
          exact l2b2_pt_itz xη δ yG t
        rw [hv]
        simp [FrobSystem.Sect, FrobSystem.SectPoly, FrobSystem.itz, δ, xη, Hpt.marking]
    · change S.Sect xη (S.iY k) = vG (S.iY k)
      have hv : vG (S.iY k) = yG k := by
        change l2b2_pt xη δ yG (S.iY k) = yG k
        exact l2b2_pt_iY xη δ yG k
      rw [hv]
      change S.Sect xη (S.iY k) = psEval (G k) (δ 0)
      rw [← hxη_aeval_y k]
      simp [FrobSystem.Sect, FrobSystem.SectPoly, FrobSystem.iY]
  have hyG_norm : ∀ k, ‖yG k‖ ≤ C0 := by
    intro k
    dsimp only [yG]
    exact (summable_eval_of_isDisc hb0 (hGdisc_b k).1 (by rw [hθnorm])).2.trans (hGdisc_b k).2
  have hvG_norm : ∀ i : Fin S.NN, ‖vG i‖ ≤ RbM := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vG (S.ix j)‖ ≤ RbM
        rw [show vG (S.ix j) = xη j by
          change l2b2_pt xη δ yG (S.ix j) = xη j
          exact l2b2_pt_ix xη δ yG j]
        exact (hxsup_bound j).trans hRbM_x
      · change ‖vG (S.itz t)‖ ≤ RbM
        rw [show vG (S.itz t) = δ t by
          change l2b2_pt xη δ yG (S.itz t) = δ t
          exact l2b2_pt_itz xη δ yG t]
        exact (hδ_bound t).trans hRbM_b
    · change ‖vG (S.iY k)‖ ≤ RbM
      rw [show vG (S.iY k) = yG k by
        change l2b2_pt xη δ yG (S.iY k) = yG k
        exact l2b2_pt_iY xη δ yG k]
      exact (hyG_norm k).trans hRbM_C0
  have hvR_norm : ∀ i : Fin S.NN, ‖vR i‖ ≤ RbM := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vR (S.ix j)‖ ≤ RbM
        rw [show vR (S.ix j) = xη j by
          change l2b2_pt xη δ yR (S.ix j) = xη j
          exact l2b2_pt_ix xη δ yR j]
        exact (hxsup_bound j).trans hRbM_x
      · change ‖vR (S.itz t)‖ ≤ RbM
        rw [show vR (S.itz t) = δ t by
          change l2b2_pt xη δ yR (S.itz t) = δ t
          exact l2b2_pt_itz xη δ yR t]
        exact (hδ_bound t).trans hRbM_b
    · change ‖vR (S.iY k)‖ ≤ RbM
      rw [show vR (S.iY k) = yR k by
        change l2b2_pt xη δ yR (S.iY k) = yR k
        exact l2b2_pt_iY xη δ yR k]
      exact (hRθ_norm k).trans hRbM_Rθb
  have hvRM_diff : ∀ i : Fin S.NN, ‖vR i - vG i‖ ≤ δapprox := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vR (S.ix j) - vG (S.ix j)‖ ≤ δapprox
        have hvr : vR (S.ix j) = xη j := by
          change l2b2_pt xη δ yR (S.ix j) = xη j
          exact l2b2_pt_ix xη δ yR j
        have hvg : vG (S.ix j) = xη j := by
          change l2b2_pt xη δ yG (S.ix j) = xη j
          exact l2b2_pt_ix xη δ yG j
        rw [hvr, hvg, sub_self, norm_zero]
        exact hδapprox0
      · change ‖vR (S.itz t) - vG (S.itz t)‖ ≤ δapprox
        have hvr : vR (S.itz t) = δ t := by
          change l2b2_pt xη δ yR (S.itz t) = δ t
          exact l2b2_pt_itz xη δ yR t
        have hvg : vG (S.itz t) = δ t := by
          change l2b2_pt xη δ yG (S.itz t) = δ t
          exact l2b2_pt_itz xη δ yG t
        rw [hvr, hvg, sub_self, norm_zero]
        exact hδapprox0
    · change ‖vR (S.iY k) - vG (S.iY k)‖ ≤ δapprox
      have hvr : vR (S.iY k) = yR k := by
        change l2b2_pt xη δ yR (S.iY k) = yR k
        exact l2b2_pt_iY xη δ yR k
      have hvg : vG (S.iY k) = yG k := by
        change l2b2_pt xη δ yG (S.iY k) = yG k
        exact l2b2_pt_iY xη δ yG k
      rw [hvr, hvg]
      exact hRθ_close k
  have hM_lip := norm_aeval_sub_aeval_le (R := M) hF_M P vR vG
    (Rb := RbM) (δ := δapprox) hRbM1 hδapprox0 hvR_norm hvG_norm hvRM_diff (d := D) hPdeg
  -- assemble
  have hvK_bound : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ ≤ RbK ^ D * (ε + δK) := by
    have hpow1 : 1 ≤ RbK ^ D := one_le_pow₀ hRbK1
    have heps : ε ≤ RbK ^ D * ε := by
      calc ε = 1 * ε := (one_mul _).symm
        _ ≤ RbK ^ D * ε := mul_le_mul_of_nonneg_right hpow1 hε0
    have hk := hKbound
    have hdist : RbK ^ D * δK ≥ 0 := mul_nonneg (pow_nonneg (by linarith [hRbK1]) D) hδK0
    linarith
  have hvR_bound : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤
      b ^ (D * (R + 1)) * (RbK ^ D * (ε + δK)) := by
    have hnonneg : 0 ≤ b ^ (D * (R + 1)) := pow_nonneg hb0.le _
    exact hvR_eval_le.trans (mul_le_mul_of_nonneg_left hvK_bound hnonneg)
  have hfinal : ‖MvPolynomial.aeval (R := 𝔽) (S.Sect xη) P‖ ≤
      b ^ (D * (R + 1)) * (RbK ^ D * (ε + δK)) + RbM ^ D * δapprox := by
    rw [hSect_eq]
    have heq : MvPolynomial.aeval (R := 𝔽) vG P =
        MvPolynomial.aeval (R := 𝔽) vR P -
          (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P) := by
      ring
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    linarith [hvR_bound, hM_lip]
  exact hfinal

private lemma l2b2_negligible_of_nonneg_le {b : ℝ} {𝒰 : Ultrafilter ℕ} {c d : ℕ → ℝ}
    (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hcd : ∀ ℓ, c ℓ ≤ d ℓ) (hd : Negligible 𝒰 b d) :
    Negligible 𝒰 b c := by
  intro C
  filter_upwards [hd C] with ℓ hℓ
  exact (hcd ℓ).trans hℓ

private lemma l2b2_negligible_max {b : ℝ} {𝒰 : Ultrafilter ℕ} {c d : ℕ → ℝ}
    (hc : Negligible 𝒰 b c) (hd : Negligible 𝒰 b d) :
    Negligible 𝒰 b (fun ℓ => max (c ℓ) (d ℓ)) := by
  intro C
  filter_upwards [hc C, hd C] with ℓ hℓc hℓd
  exact max_le hℓc hℓd

private lemma l2b2_negligible_add {b : ℝ} {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    (hb : 1 < b) {c d : ℕ → ℝ} (hc : Negligible 𝒰 b c) (hd : Negligible 𝒰 b d)
    (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hd0 : ∀ ℓ, 0 ≤ d ℓ) :
    Negligible 𝒰 b (fun ℓ => c ℓ + d ℓ) := by
  have hmax := l2b2_negligible_max hc hd
  have hmax0 : ∀ ℓ, 0 ≤ max (c ℓ) (d ℓ) := fun ℓ => le_trans (hc0 ℓ) (le_max_left _ _)
  have hmod2 : Moderate 𝒰 b (fun _ : ℕ => (2 : ℝ)) := moderate_const h𝒰 hb 2
  have htwo := hmax.mul_moderate h𝒰 hb hmod2 hmax0 (fun _ => by norm_num)
  have htwo' : Negligible 𝒰 b (fun ℓ => (2 : ℝ) * max (c ℓ) (d ℓ)) := by
    simpa [mul_comm] using htwo
  refine l2b2_negligible_of_nonneg_le (d := fun ℓ => (2 : ℝ) * max (c ℓ) (d ℓ))
    (fun ℓ => add_nonneg (hc0 ℓ) (hd0 ℓ)) (fun ℓ => ?_) htwo'
  nlinarith [le_max_left (c ℓ) (d ℓ), le_max_right (c ℓ) (d ℓ)]

private lemma l2b2_moderate_of_le {b : ℝ} {𝒰 : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hg : Moderate 𝒰 b g) (hf0 : ∀ ℓ, 0 ≤ f ℓ) (hle : ∀ᶠ ℓ in (𝒰 : Filter ℕ), f ℓ ≤ g ℓ) :
    Moderate 𝒰 b f := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hle, hC] with ℓ hℓ hℓC
  exact hℓ.trans hℓC

/-- L2b-2 (second clause of L2b). Eventually `S(V ℓ) ⊆ W ℓ`. Route: for generators `P` of
`I(W ℓ)` of bounded degree, compare `(P ∘ S)(η)` with `P(𝔞)`: they differ in the `G`-coordinates
only. Replace `G` by the `H.adm.L3` approximants with `j` polynomial in `ℓ` and use an ultrametric
Lipschitz bound for `P` over `𝔽`; then `P ∘ S` is small at `η` and lies in `I(V ℓ)`. -/
theorem dimension_b_sect (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ, S.Sect x ∈ W ℓ := by
  classical
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  obtain ⟨κ, hκC, hκt, hκnorm, hκG⟩ := H.Gk_spec
  obtain ⟨ρ₀, C₀, Gx, ϖ₀, hρ₀, hρle, hϖ₀, hC₀, hGxη, hGxDisc, hGxLip, hGxDiff,
    hGxInv, hGxTate⟩ := H.adm.L2
  obtain ⟨lam, cA, hlam, hcA, hL3⟩ := H.adm.L3
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  let b : ℝ := ‖Gf.θ‖
  have hηball : (fun j => amb.ι (η j)) ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨fun i => congrArg amb.ι (H.pt.marking i), fun j => ?_⟩
    simp [hρ₀.le]
  have hGdisc : ∀ k, IsDisc b (G k) ∧ discNorm b (G k) ≤ C₀ := by
    intro k
    have h := hGxDisc (fun j => amb.ι (η j)) hηball k
    have hGx_eq : Gx (fun j => amb.ι (η j)) = G := hGxη
    rw [hGx_eq] at h
    simpa [b] using h
  let Cnat : ℕ := Nat.ceil cA
  have hcA_le : cA ≤ (Cnat : ℝ) := Nat.le_ceil cA
  obtain ⟨Cw, hdegW⟩ := H.W_loci.deg
  obtain ⟨ε0, hε0neg, hsmallW⟩ := H.W_loci.small Cw
  let Cq : ℕ := Cw + 1
  obtain ⟨C', hlargeV⟩ := H.V_loci.large Cq
  let xsup : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
  let δapprox : ℕ → ℝ := fun ℓ => b ^ (-(lam ^ (ℓ : ℕ)))
  let Dfun : ℕ → ℕ := fun ℓ => ℓ ^ Cw
  let Rfun : ℕ → ℕ := fun ℓ => Cnat * (ℓ + 1)
  let δKfun : ℕ → ℝ := fun ℓ => b ^ (Rfun ℓ) * δapprox ℓ
  let Rθbfun : ℕ → ℝ := fun ℓ => b ^ (Rfun ℓ) * (C₀ + δapprox ℓ)
  let RbKfun : ℕ → ℝ := fun ℓ => max 1 (max C₀ (max xsup (δKfun ℓ)))
  let RbMfun : ℕ → ℝ := fun ℓ => max 1 (max b (max C₀ (max xsup (Rθbfun ℓ))))
  let εfun : ℕ → ℝ := fun ℓ => max 0 (ε0 ℓ)
  let ηfun : ℕ → ℝ := fun ℓ =>
    b ^ (Dfun ℓ * (Rfun ℓ + 1)) *
      (RbKfun ℓ ^ Dfun ℓ * (εfun ℓ + δKfun ℓ)) +
      RbMfun ℓ ^ Dfun ℓ * δapprox ℓ
  have hM0_ex : ∃ M0 : ℕ, max 2 (max C₀ (max xsup 1)) ≤ b ^ M0 := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hb
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (htend.eventually_ge_atTop (max 2 (max C₀ (max xsup 1))))
    exact ⟨k0, hk0 k0 le_rfl⟩
  obtain ⟨M0, hM0⟩ := hM0_ex
  have hev_ge (N : ℕ) : ∀ᶠ ℓ in (𝒰 : Filter ℕ), N ≤ ℓ := by
    apply H.free
    simpa [Nat.cofinite_eq_atTop] using Filter.eventually_ge_atTop N
  have hηneg : Negligible 𝒰 b ηfun := by
    have hb1 : (1 : ℝ) ≤ b := le_of_lt hb
    have hεfun_neg : Negligible 𝒰 b εfun := by
      intro K
      filter_upwards [hε0neg K] with ℓ hℓ
      dsimp only [εfun]
      by_cases h0 : 0 ≤ ε0 ℓ
      · rw [max_eq_right h0]; exact hℓ
      · rw [max_eq_left (le_of_not_ge h0)]
        exact Real.rpow_nonneg hb0.le _
    have hεfun0 : ∀ ℓ, 0 ≤ εfun ℓ := fun ℓ => by
      dsimp only [εfun]; exact le_max_left 0 _
    have hδapprox_neg : Negligible 𝒰 b δapprox := by
      have h := l2b2_negligible_lam_pow (b := b) (lam := lam) hb hlam H.free 0
      refine l2b2_negligible_of_nonneg_le (fun ℓ => Real.rpow_nonneg hb0.le _) (fun ℓ => ?_) h
      dsimp only [δapprox]
      congr 1
      norm_num
    have hδapprox0 : ∀ ℓ, 0 ≤ δapprox ℓ := fun ℓ => Real.rpow_nonneg hb0.le _
    have hδKfun_neg : Negligible 𝒰 b δKfun := by
      have h := l2b2_negligible_lam_pow (b := b) (lam := lam) hb hlam H.free Cnat
      refine l2b2_negligible_of_nonneg_le
        (fun ℓ => mul_nonneg (pow_nonneg hb0.le _) (hδapprox0 ℓ)) (fun ℓ => ?_) h
      dsimp only [δKfun, δapprox, Rfun]
      rw [← Real.rpow_natCast b (Cnat * (ℓ + 1)), ← Real.rpow_add hb0]
      apply le_of_eq
      congr 1
    have hδKfun0 : ∀ ℓ, 0 ≤ δKfun ℓ := fun ℓ =>
      mul_nonneg (pow_nonneg hb0.le _) (hδapprox0 ℓ)
    have hεδ_neg : Negligible 𝒰 b (fun ℓ => εfun ℓ + δKfun ℓ) :=
      l2b2_negligible_add H.free hb hεfun_neg hδKfun_neg hεfun0 hδKfun0
    have hδle1 : ∀ ℓ, δapprox ℓ ≤ 1 := by
      intro ℓ
      dsimp only [δapprox]
      have hle : -(lam ^ (ℓ : ℕ)) ≤ 0 := neg_nonpos.mpr (pow_nonneg (by linarith) _)
      have hpow := Real.rpow_le_rpow_of_exponent_le hb.le hle
      simpa using hpow
    have hM0_ge1 : 1 ≤ M0 := by
      by_contra h
      have h0 : M0 = 0 := by omega
      subst M0
      have h2 : (2 : ℝ) ≤ 1 := by
        calc (2 : ℝ) ≤ max 2 (max C₀ (max xsup 1)) := le_max_left _ _
          _ ≤ b ^ 0 := hM0
          _ = 1 := pow_zero b
      norm_num at h2
    have hM0_two : (2 : ℝ) ≤ b ^ M0 := le_trans (le_max_left _ _) hM0
    have hM0_C0 : C₀ ≤ b ^ M0 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM0)
    have hM0_xsup : xsup ≤ b ^ M0 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM0))
    have hM0_one : (1 : ℝ) ≤ b ^ M0 := by linarith
    have hM0_b : b ≤ b ^ M0 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ M0 := pow_le_pow_right₀ hb1 hM0_ge1
    have hC0_add : C₀ + 1 ≤ b ^ (2 * M0) := by
      have h1 : C₀ + 1 ≤ b ^ M0 + b ^ M0 := add_le_add hM0_C0 hM0_one
      have h2 : b ^ M0 + b ^ M0 ≤ b ^ M0 * b ^ M0 := by
        have hpos : 0 ≤ b ^ M0 := pow_nonneg hb0.le _
        nlinarith
      calc C₀ + 1 ≤ b ^ M0 * b ^ M0 := h1.trans h2
        _ = b ^ (M0 + M0) := by rw [← pow_add]
        _ = b ^ (2 * M0) := by congr 1; omega
    have hpolyR : PolyBounded 𝒰 Rfun := by
      refine ⟨3, ?_⟩
      filter_upwards [hev_ge (max Cnat 2)] with ℓ hℓ
      have hC : Cnat ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hℓ2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
      have h1 : Rfun ℓ ≤ Cnat * (2 * ℓ) := by
        dsimp only [Rfun]
        exact Nat.mul_le_mul_left Cnat (by omega)
      calc Rfun ℓ ≤ Cnat * (2 * ℓ) := h1
        _ ≤ ℓ * (2 * ℓ) := Nat.mul_le_mul_right _ hC
        _ = 2 * ℓ ^ 2 := by ring
        _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_right _ hℓ2
        _ = ℓ ^ 3 := by ring
    have hpolyOne : PolyBounded 𝒰 (fun _ : ℕ => 1) := by
      refine ⟨0, Filter.Eventually.of_forall fun ℓ => ?_⟩
      simp
    have hpolyN : PolyBounded 𝒰 (fun ℓ => Dfun ℓ * (Rfun ℓ + 1)) :=
      (polyBounded_pow (𝒰 := 𝒰) Cw).mul (hpolyR.add H.free hpolyOne)
    have hmodDeg : Moderate 𝒰 b (fun ℓ => b ^ (Dfun ℓ * (Rfun ℓ + 1))) := by
      have h := moderate_pow_of_polyBounded (𝒰 := 𝒰) (b := b) hb hpolyN
      refine l2b2_moderate_of_le h (fun ℓ => pow_nonneg hb0.le _) ?_
      filter_upwards with ℓ
      rw [Real.rpow_natCast]
    have hpolyRb : PolyBounded 𝒰 (fun ℓ => (Rfun ℓ + 2 * M0) * Dfun ℓ) := by
      have hconst : PolyBounded 𝒰 (fun _ : ℕ => 2 * M0) := by
        refine ⟨1, ?_⟩
        filter_upwards [hev_ge (2 * M0)] with ℓ hℓ
        simpa using hℓ
      exact (hpolyR.add H.free hconst).mul (polyBounded_pow Cw)
    have hmodRb : Moderate 𝒰 b
        (fun ℓ => b ^ (((Rfun ℓ + 2 * M0) * Dfun ℓ : ℕ) : ℝ)) :=
      moderate_pow_of_polyBounded (𝒰 := 𝒰) (b := b) hb hpolyRb
    have hδK_le : ∀ ℓ, δKfun ℓ ≤ b ^ (Rfun ℓ) := by
      intro ℓ
      have hbpow0 : 0 ≤ b ^ (Rfun ℓ) := pow_nonneg hb0.le _
      have h := mul_le_mul_of_nonneg_left (hδle1 ℓ) hbpow0
      simpa [δKfun] using h
    have hRbK_le : ∀ ℓ, RbKfun ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
      intro ℓ
      have hpow1 : (1 : ℝ) ≤ b ^ (Rfun ℓ + 2 * M0) := one_le_pow₀ hb1
      have hm0 : M0 ≤ Rfun ℓ + 2 * M0 := by omega
      have hRpow : b ^ (Rfun ℓ) ≤ b ^ (Rfun ℓ + 2 * M0) :=
        pow_le_pow_right₀ hb1 (by omega)
      dsimp only [RbKfun]
      refine max_le hpow1 (max_le ?_ (max_le ?_ ?_))
      · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
      · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
      · exact (hδK_le ℓ).trans hRpow
    have hRθ_le : ∀ ℓ, Rθbfun ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
      intro ℓ
      have hδC : C₀ + δapprox ℓ ≤ C₀ + 1 := by linarith [hδle1 ℓ]
      have hmul := mul_le_mul_of_nonneg_left hC0_add (pow_nonneg hb0.le (Rfun ℓ))
      have h1 : Rθbfun ℓ ≤ b ^ (Rfun ℓ) * b ^ (2 * M0) := by
        dsimp only [Rθbfun]
        exact (mul_le_mul_of_nonneg_left hδC (pow_nonneg hb0.le _)).trans hmul
      calc Rθbfun ℓ ≤ b ^ (Rfun ℓ) * b ^ (2 * M0) := h1
        _ = b ^ (Rfun ℓ + 2 * M0) := by rw [← pow_add]
    have hRbM_le : ∀ ℓ, RbMfun ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
      intro ℓ
      have hpow1 : (1 : ℝ) ≤ b ^ (Rfun ℓ + 2 * M0) := one_le_pow₀ hb1
      have hm0 : M0 ≤ Rfun ℓ + 2 * M0 := by omega
      dsimp only [RbMfun]
      refine max_le hpow1 (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
      · exact hM0_b.trans (pow_le_pow_right₀ hb1 hm0)
      · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
      · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
      · exact hRθ_le ℓ
    have hRbKfun1 : ∀ ℓ, 1 ≤ RbKfun ℓ := fun ℓ => by
      dsimp only [RbKfun]; exact le_max_left 1 _
    have hRbMfun1 : ∀ ℓ, 1 ≤ RbMfun ℓ := fun ℓ => by
      dsimp only [RbMfun]; exact le_max_left 1 _
    have hRbKpow0 : ∀ ℓ, 0 ≤ RbKfun ℓ ^ Dfun ℓ := fun ℓ =>
      pow_nonneg (le_trans zero_le_one (hRbKfun1 ℓ)) _
    have hRbMpow0 : ∀ ℓ, 0 ≤ RbMfun ℓ ^ Dfun ℓ := fun ℓ =>
      pow_nonneg (le_trans zero_le_one (hRbMfun1 ℓ)) _
    have hmodRbK : Moderate 𝒰 b (fun ℓ => RbKfun ℓ ^ Dfun ℓ) := by
      refine l2b2_moderate_of_le hmodRb (fun ℓ => hRbKpow0 ℓ) ?_
      filter_upwards with ℓ
      calc RbKfun ℓ ^ Dfun ℓ ≤ (b ^ (Rfun ℓ + 2 * M0)) ^ Dfun ℓ :=
            pow_le_pow_left₀ (le_trans zero_le_one (hRbKfun1 ℓ)) (hRbK_le ℓ) _
        _ = b ^ ((Rfun ℓ + 2 * M0) * Dfun ℓ) := by rw [pow_mul]
        _ = b ^ ((((Rfun ℓ + 2 * M0) * Dfun ℓ : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
    have hmodRbM : Moderate 𝒰 b (fun ℓ => RbMfun ℓ ^ Dfun ℓ) := by
      refine l2b2_moderate_of_le hmodRb (fun ℓ => hRbMpow0 ℓ) ?_
      filter_upwards with ℓ
      calc RbMfun ℓ ^ Dfun ℓ ≤ (b ^ (Rfun ℓ + 2 * M0)) ^ Dfun ℓ :=
            pow_le_pow_left₀ (le_trans zero_le_one (hRbMfun1 ℓ)) (hRbM_le ℓ) _
        _ = b ^ ((Rfun ℓ + 2 * M0) * Dfun ℓ) := by rw [pow_mul]
        _ = b ^ ((((Rfun ℓ + 2 * M0) * Dfun ℓ : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
    have hdegpow0 : ∀ ℓ, 0 ≤ b ^ (Dfun ℓ * (Rfun ℓ + 1)) := fun ℓ =>
      pow_nonneg hb0.le _
    have hεδ0 : ∀ ℓ, 0 ≤ εfun ℓ + δKfun ℓ := fun ℓ => add_nonneg (hεfun0 ℓ) (hδKfun0 ℓ)
    have hterm1_neg : Negligible 𝒰 b (fun ℓ =>
        b ^ (Dfun ℓ * (Rfun ℓ + 1)) *
          (RbKfun ℓ ^ Dfun ℓ * (εfun ℓ + δKfun ℓ))) := by
      have h1 : Negligible 𝒰 b
          (fun ℓ => (εfun ℓ + δKfun ℓ) * RbKfun ℓ ^ Dfun ℓ) :=
        hεδ_neg.mul_moderate H.free hb hmodRbK hεδ0 hRbKpow0
      have h2 : Negligible 𝒰 b
          (fun ℓ => ((εfun ℓ + δKfun ℓ) * RbKfun ℓ ^ Dfun ℓ) *
            b ^ (Dfun ℓ * (Rfun ℓ + 1))) :=
        h1.mul_moderate H.free hb hmodDeg
          (fun ℓ => mul_nonneg (hεδ0 ℓ) (hRbKpow0 ℓ)) hdegpow0
      refine l2b2_negligible_of_nonneg_le
        (fun ℓ => mul_nonneg (hdegpow0 ℓ) (mul_nonneg (hRbKpow0 ℓ) (hεδ0 ℓ)))
        (fun ℓ => le_of_eq ?_) h2
      ring
    have hterm2_neg : Negligible 𝒰 b (fun ℓ =>
        RbMfun ℓ ^ Dfun ℓ * δapprox ℓ) := by
      have h1 : Negligible 𝒰 b (fun ℓ => δapprox ℓ * RbMfun ℓ ^ Dfun ℓ) :=
        hδapprox_neg.mul_moderate H.free hb hmodRbM hδapprox0 hRbMpow0
      refine l2b2_negligible_of_nonneg_le
        (fun ℓ => mul_nonneg (hRbMpow0 ℓ) (hδapprox0 ℓ))
        (fun ℓ => le_of_eq ?_) h1
      ring
    have hsum := l2b2_negligible_add H.free hb hterm1_neg hterm2_neg
      (fun ℓ => mul_nonneg (hdegpow0 ℓ) (mul_nonneg (hRbKpow0 ℓ) (hεδ0 ℓ)))
      (fun ℓ => mul_nonneg (hRbMpow0 ℓ) (hδapprox0 ℓ))
    simpa [ηfun] using hsum
  let Bdeg : ℕ := Finset.univ.sup fun i : Fin S.NN => (S.SectPoly i).totalDegree
  have hdthr_pos : ∀ᶠ ℓ : ℕ in (𝒰 : Filter ℕ),
      0 < b ^ (-((ℓ : ℝ) ^ C')) :=
    Filter.Eventually.of_forall fun ℓ => Real.rpow_pos_of_pos hb0 _
  have hdthr_inv : Moderate 𝒰 b (fun ℓ => (b ^ (-((ℓ : ℝ) ^ C')))⁻¹) := by
    have h := moderate_pow_of_polyBounded (𝒰 := 𝒰) (b := b) hb
      (polyBounded_pow (𝒰 := 𝒰) C')
    refine l2b2_moderate_of_le h ?_ ?_
    · intro ℓ
      exact inv_nonneg.mpr (Real.rpow_nonneg hb0.le _)
    · filter_upwards with ℓ
      rw [Real.rpow_neg hb0.le, inv_inv]
      rw [Nat.cast_pow]
  have hηlt : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ηfun ℓ < b ^ (-((ℓ : ℝ) ^ C')) :=
    hηneg.eventually_lt H.free hb ⟨hdthr_pos, hdthr_inv⟩
  have hδle1 : ∀ ℓ, δapprox ℓ ≤ 1 := by
    intro ℓ
    dsimp only [δapprox]
    have hle : -(lam ^ (ℓ : ℕ)) ≤ 0 := neg_nonpos.mpr (pow_nonneg (by linarith) _)
    have hpow := Real.rpow_le_rpow_of_exponent_le hb.le hle
    simpa using hpow
  filter_upwards [H.W_loci.irred, hdegW, hsmallW, hlargeV, hev_ge (max Bdeg 1), hηlt]
    with ℓ hirrW hdegWℓ hsmallWℓ hlargeVℓ hℓB hηltℓ
  have hℓB' : Bdeg ≤ ℓ := le_trans (le_max_left _ _) hℓB
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓB
  obtain ⟨Aj, βj, γj, hAjdeg, hβjdeg, hβsup, hβevalL, hβγL, happroxL⟩ := hL3 ℓ
  let A : Fin S.D → Polynomial M := fun k => (Aj k).map amb.ι.toRingHom
  let β : Polynomial M := βj.map amb.ι.toRingHom
  let γ : PowerSeries M := γj
  have hRle : cA * ((ℓ : ℝ) + 1) ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hcA_le (by positivity)
  have hβdegR : β.natDegree ≤ Rfun ℓ := by
    have hreal : (βj.natDegree : ℝ) ≤ (Rfun ℓ : ℝ) := by
      calc (βj.natDegree : ℝ) ≤ cA * ((ℓ : ℝ) + 1) := hβjdeg
        _ ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) := hRle
        _ = (Rfun ℓ : ℝ) := by dsimp [Rfun]; push_cast; ring
    have hnat : βj.natDegree ≤ Rfun ℓ := by exact_mod_cast hreal
    exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := βj)).trans hnat
  have hAdegR : ∀ k, (A k).natDegree ≤ Rfun ℓ := by
    intro k
    have hreal : ((Aj k).natDegree : ℝ) ≤ (Rfun ℓ : ℝ) := by
      calc ((Aj k).natDegree : ℝ) ≤ cA * ((ℓ : ℝ) + 1) := hAjdeg k
        _ ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) := hRle
        _ = (Rfun ℓ : ℝ) := by dsimp [Rfun]; push_cast; ring
    have hnat : (Aj k).natDegree ≤ Rfun ℓ := by exact_mod_cast hreal
    exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := Aj k)).trans hnat
  have hβcoeffj : ∀ n, ‖βj.coeff n‖ ≤ 1 := by
    intro n
    by_cases hn : n ∈ βj.support
    · have hleNN : ‖βj.coeff n‖₊ ≤ βj.support.sup (fun m => ‖βj.coeff m‖₊) :=
        Finset.le_sup (f := fun m => ‖βj.coeff m‖₊) hn
      rw [hβsup] at hleNN
      exact_mod_cast hleNN
    · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]; norm_num
  have hβcoeff : ∀ n, ‖β.coeff n‖ ≤ 1 := by
    intro n
    have hc : β.coeff n = amb.ι (βj.coeff n) := by
      dsimp only [β]; rw [Polynomial.coeff_map]
      rfl
    rw [hc, amb.isometry]
    exact hβcoeffj n
  have hβeval : ∀ τ : M, ‖τ‖ ≤ b → ‖β.eval τ‖ = 1 := by
    intro τ hτ
    have h := hβevalL τ hτ
    simpa [β] using h
  have hβ0 : ‖β.coeff 0‖ = 1 := by
    have h := hβeval 0 (by rw [norm_zero]; exact hb0.le)
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h
  have hβγ : (β : PowerSeries M) * γ = 1 := by
    simpa [β, γ] using hβγL
  have happrox : ∀ k, discNorm b
      (((A k : Polynomial M) : PowerSeries M) * γ - G k) ≤ δapprox ℓ := by
    intro k
    have h := happroxL k
    simpa [b, A, γ, δapprox] using h
  have hPzero : ∀ P : MvPolynomial (Fin S.NN) 𝔽, P ∈ vanishingIdeal 𝔽 (W ℓ) →
      P.totalDegree ≤ Dfun ℓ → ∀ x ∈ V ℓ,
        MvPolynomial.aeval (R := 𝔽) (S.Sect x) P = 0 := by
    intro P hPmem hPdegD x hx
    have hPdegD' : P.totalDegree ≤ ℓ ^ Cw := by simpa [Dfun] using hPdegD
    have hWsmallP : ‖MvPolynomial.aeval (R := 𝔽)
        (frobPointK S amb η Gk) P‖ ≤ εfun ℓ := by
      have h := hsmallWℓ P hPmem hPdegD'
      dsimp only [εfun]
      exact h.trans (le_max_right 0 (ε0 ℓ))
    have hbound0 := l2b2_sect_bound S H.pt κ hκC hκt hκnorm hκG
      (le_trans zero_le_one hC₀)
      hGdisc P (D := Dfun ℓ) (R := Rfun ℓ) (by simpa [Dfun] using hPdegD)
      A β γ hβdegR hAdegR hβcoeff hβ0 hβeval hβγ (δapprox := δapprox ℓ)
      (by dsimp [δapprox]; exact Real.rpow_nonneg hb0.le _) happrox
      (ε := εfun ℓ) hWsmallP (le_max_left 0 (ε0 ℓ))
    have hbound : ‖MvPolynomial.aeval (R := 𝔽)
        (S.Sect (fun i => amb.ι (η i))) P‖ ≤ ηfun ℓ := by
      simpa [ηfun, Dfun, Rfun, δKfun, Rθbfun, RbKfun, RbMfun, εfun, δapprox, xsup, b]
        using hbound0
    let Qx : MvPolynomial (Fin S.m) 𝔽 := MvPolynomial.aeval S.SectPoly P
    have hQxdeg : Qx.totalDegree ≤ ℓ ^ Cq := by
      have hB : ∀ i ∈ P.vars, (S.SectPoly i).totalDegree ≤ Bdeg := fun i _ =>
        Finset.le_sup (f := fun i : Fin S.NN => (S.SectPoly i).totalDegree)
          (Finset.mem_univ i)
      have hdeg := FrobSystem.totalDegree_aeval_le_of_vars S.SectPoly Bdeg P hB
      have hmul : Bdeg * P.totalDegree ≤ ℓ * ℓ ^ Cw :=
        Nat.mul_le_mul hℓB' hPdegD'
      have hpow : ℓ * ℓ ^ Cw = ℓ ^ Cq := by
        dsimp [Cq]
        rw [mul_comm, ← pow_succ]
      exact hdeg.trans (hmul.trans (le_of_eq hpow))
    have hQx_mem : Qx ∈ vanishingIdeal 𝔽 (V ℓ) := by
      by_contra hnot
      have hlarge := hlargeVℓ Qx hQxdeg hnot
      have hnorm_eq : ‖MvPolynomial.aeval (R := 𝔽)
          (fun j => amb.ι (η j)) Qx‖ =
          ‖MvPolynomial.aeval (R := 𝔽) (S.Sect (fun i => amb.ι (η i))) P‖ := by
        have h := l2b2_aeval_sect_eq S (fun i => amb.ι (η i)) P
        dsimp only [Qx]
        rw [h]
      rw [hnorm_eq] at hlarge
      have hlt := hηltℓ
      linarith
    have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hQx_mem) x hx
    rw [l2b2_aeval_sect_eq S x P]
    exact hzero
  intro x hx
  have hdegFin : Var.deg (W ℓ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top (ℓ ^ Cw)) hdegWℓ
  have hWcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) (m := S.NN)
    hirrW.1 hdegFin
  rw [hWcut, MvPolynomial.zeroLocus_span]
  intro P hP
  obtain ⟨hPmem, hPdegEN⟩ := hP
  have hPdegD : P.totalDegree ≤ ℓ ^ Cw := by
    have hle : (P.totalDegree : ℕ∞) ≤ ((ℓ ^ Cw : ℕ) : ℕ∞) := hPdegEN.trans hdegWℓ
    exact_mod_cast hle
  exact hPzero P hPmem (by simpa [Dfun] using hPdegD) x hx

/-- L2a (`prop:dimension`(a)). Eventually `W ℓ ⊆ V ℓ × 𝔸^{d+D}`, the projection of `W ℓ` to
`V ℓ × 𝔸^d` is dominant (no nonzero polynomial in `(x,t,z)` outside `I(V ℓ)` vanishes on
`W ℓ`), and `δ(V ℓ)` is dominant. -/
theorem dimension_a (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      (∀ w ∈ W ℓ, (fun i => w (S.ix i)) ∈ V ℓ) ∧
      (∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
        (∀ w ∈ W ℓ, aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
        ∀ x ∈ V ℓ, ∀ tz : Fin (S.h + 1) → M, aeval (Fin.append x tz) P = 0) ∧
      S.MarkDominant (V ℓ) := by
  filter_upwards [dimension_a_sub H, dimension_a_dominant H, dimension_a_mark H]
    with ℓ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- L2b (`prop:dimension`(b)). Eventually `Φ(W ℓ) ⊆ W ℓ` and `S(V ℓ) ⊆ W ℓ`. -/
theorem dimension_b (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), (∀ w ∈ W ℓ, S.Phi w ∈ W ℓ) ∧ (∀ x ∈ V ℓ, S.Sect x ∈ W ℓ) := by
  filter_upwards [dimension_b_phi H, dimension_b_sect H] with ℓ h1 h2
  exact ⟨h1, h2⟩

private lemma l3_qpow_ge_add_one {q : ℕ} (hq : 2 ≤ q) (M : ℕ) : M + 1 ≤ q ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ]
      have : 2 * (M + 1) ≤ q ^ M * q := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul ih hq
      omega

lemma l3_choose_N (h𝒰 : (𝒰 : Filter ℕ) ≤ cofinite)
    (eL lL cA a : ℕ) (ha : 1 ≤ a) (hcA : 1 ≤ cA) (hlL : 1 ≤ lL) :
    ∃ N : ℕ → ℕ, PolyBounded 𝒰 N ∧
      PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ →
        eL * (ℓ ^ a) * (1 + cA * (ℓ + 1)) < Fintype.card 𝔽 ^ N ℓ ∧
        lL * (ℓ ^ a + 1) ≤ Fintype.card 𝔽 ^ N ℓ) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ),
        N ℓ ≤ ℓ ^ (a + 2) ∧ Fintype.card 𝔽 ^ N ℓ ≤ ℓ ^ (a + 2)) := by
  classical
  let q := Fintype.card 𝔽
  have hq : 2 ≤ q := Fintype.one_lt_card
  let f : ℕ → ℕ := fun ℓ => eL * (ℓ ^ a) * (1 + cA * (ℓ + 1))
  let g : ℕ → ℕ := fun ℓ => lL * (ℓ ^ a + 1)
  have hex : ∀ ℓ : ℕ, ∃ n : ℕ, f ℓ < q ^ n ∧ g ℓ ≤ q ^ n := by
    intro ℓ
    refine ⟨f ℓ + g ℓ + 1, ?_, ?_⟩
    · have h := l3_qpow_ge_add_one hq (f ℓ + g ℓ + 1)
      omega
    · have h := l3_qpow_ge_add_one hq (f ℓ + g ℓ + 1)
      omega
  let N : ℕ → ℕ := fun ℓ => Nat.find (hex ℓ)
  have hbound : ∃ D : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), ℓ ≥ D ∧ 1 ≤ ℓ ∧
      q * max (f ℓ) (g ℓ) ≤ ℓ ^ (a + 2) := by
    let C := q * (2 * eL * (1 + cA) + 2 * lL)
    refine ⟨max 1 C, ?_⟩
    have hge : ∀ᶠ ℓ in (𝒰 : Filter ℕ), max 1 C ≤ ℓ := by
      have htop : ∀ᶠ ℓ : ℕ in Filter.atTop, max 1 C ≤ ℓ :=
        Filter.eventually_ge_atTop (max 1 C)
      exact h𝒰 (by rwa [Nat.cofinite_eq_atTop])
    filter_upwards [hge] with ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left 1 C) hℓ
    have hℓC : C ≤ ℓ := le_trans (le_max_right 1 C) hℓ
    refine ⟨hℓ, hℓ1, ?_⟩
    have hf : f ℓ ≤ eL * (1 + cA) * 2 * (ℓ ^ (a + 1)) := by
      dsimp [f]
      have h1 : 1 + cA * (ℓ + 1) ≤ 2 * (1 + cA) * ℓ := by
        have : ℓ + 1 ≤ 2 * ℓ := by omega
        nlinarith [Nat.mul_le_mul_left cA this]
      calc eL * ℓ ^ a * (1 + cA * (ℓ + 1))
          ≤ eL * ℓ ^ a * (2 * (1 + cA) * ℓ) :=
            Nat.mul_le_mul_left _ h1
        _ = eL * (1 + cA) * 2 * (ℓ ^ a * ℓ) := by ring
        _ = eL * (1 + cA) * 2 * (ℓ ^ (a + 1)) := by rw [pow_succ]
    have hg : g ℓ ≤ 2 * lL * ℓ ^ a := by
      dsimp [g]
      have hsa : ℓ ^ a ≥ 1 := Nat.one_le_pow a ℓ (by omega)
      have : ℓ ^ a + 1 ≤ 2 * ℓ ^ a := by omega
      calc lL * (ℓ ^ a + 1) ≤ lL * (2 * ℓ ^ a) := Nat.mul_le_mul_left _ this
        _ = 2 * lL * ℓ ^ a := by ring
    have hmax : max (f ℓ) (g ℓ) ≤ (2 * eL * (1 + cA) + 2 * lL) * ℓ ^ (a + 1) := by
      refine max_le ?_ ?_
      · have hp : ℓ ^ a ≤ ℓ ^ (a + 1) := pow_le_pow_right₀ (by omega) (Nat.le_succ a)
        have hle := Nat.mul_le_mul_right (ℓ ^ (a + 1))
          (show eL * (1 + cA) * 2 ≤ 2 * eL * (1 + cA) + 2 * lL by nlinarith)
        calc f ℓ ≤ eL * (1 + cA) * 2 * ℓ ^ (a + 1) := hf
          _ ≤ (2 * eL * (1 + cA) + 2 * lL) * ℓ ^ (a + 1) := by
            simpa [mul_comm] using hle
      · have hp : ℓ ^ a ≤ ℓ ^ (a + 1) := pow_le_pow_right₀ (by omega) (Nat.le_succ a)
        have hle := Nat.mul_le_mul_right (ℓ ^ (a + 1))
          (show 2 * lL ≤ 2 * eL * (1 + cA) + 2 * lL by omega)
        calc g ℓ ≤ 2 * lL * ℓ ^ a := hg
          _ ≤ 2 * lL * ℓ ^ (a + 1) := Nat.mul_le_mul_left _ hp
          _ ≤ (2 * eL * (1 + cA) + 2 * lL) * ℓ ^ (a + 1) := by
            simpa [mul_comm] using hle
    calc q * max (f ℓ) (g ℓ)
        ≤ q * ((2 * eL * (1 + cA) + 2 * lL) * ℓ ^ (a + 1)) :=
          Nat.mul_le_mul_left q hmax
      _ = C * ℓ ^ (a + 1) := by dsimp [C]; ring
      _ ≤ ℓ * ℓ ^ (a + 1) := Nat.mul_le_mul_right _ hℓC
      _ = ℓ ^ (a + 2) := by ring
  obtain ⟨D, hD⟩ := hbound
  have hBle_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), q ^ N ℓ ≤ ℓ ^ (a + 2) := by
    filter_upwards [hD] with ℓ hℓ
    have hspec : f ℓ < q ^ N ℓ ∧ g ℓ ≤ q ^ N ℓ := Nat.find_spec (hex ℓ)
    have hBle : q ^ N ℓ ≤ q * max (f ℓ) (g ℓ) := by
      by_cases hN0 : N ℓ = 0
      · rw [hN0]
        simp only [pow_zero]
        have hq1 : 1 ≤ q := by omega
        have hg1 : 1 ≤ max (f ℓ) (g ℓ) := by
          have h1g : 1 ≤ g ℓ := by
            dsimp [g]
            exact le_trans hlL (Nat.le_mul_of_pos_right lL (by omega))
          exact le_trans h1g (le_max_right _ _)
        simpa using Nat.mul_le_mul hq1 hg1
      · have hpos : 0 < N ℓ := Nat.pos_of_ne_zero hN0
        have hnot : ¬ (f ℓ < q ^ (N ℓ - 1) ∧ g ℓ ≤ q ^ (N ℓ - 1)) := by
          have hmin := Nat.find_min (hex ℓ) (show N ℓ - 1 < N ℓ by omega)
          exact hmin
        have hprev : q ^ (N ℓ - 1) ≤ max (f ℓ) (g ℓ) := by
          by_contra hcon
          push_neg at hcon
          exact hnot ⟨lt_of_le_of_lt (le_max_left _ _) hcon,
            le_trans (le_max_right _ _) hcon.le⟩
        have hpow : q ^ N ℓ = q ^ (N ℓ - 1) * q := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hpow]
        calc q ^ (N ℓ - 1) * q = q * q ^ (N ℓ - 1) := mul_comm _ _
          _ ≤ q * max (f ℓ) (g ℓ) := Nat.mul_le_mul_left q hprev
    exact hBle.trans hℓ.2.2
  have hNle_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), N ℓ ≤ q ^ N ℓ :=
    Filter.Eventually.of_forall fun ℓ => by
      have := l3_qpow_ge_add_one hq (N ℓ)
      omega
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · refine ⟨a + 2, ?_⟩
    filter_upwards [hNle_ev, hBle_ev] with ℓ h1 h2
    exact h1.trans h2
  · refine ⟨a + 2, ?_⟩
    exact hBle_ev
  · intro ℓ hℓ
    exact ⟨(Nat.find_spec (hex ℓ)).1, (Nat.find_spec (hex ℓ)).2⟩
  · filter_upwards [hNle_ev, hBle_ev] with ℓ h1 h2
    exact ⟨h1.trans h2, h2⟩

private noncomputable def l3c_polyToMv {R : Type*} [CommSemiring R] (S : FrobSystem 𝔽)
    (Q : Polynomial R) : MvPolynomial (Fin (S.h + 1)) R :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (S.h + 1))) Q

private lemma l3c_polyToMv_map {R T : Type*} [CommSemiring R] [CommSemiring T]
    (S : FrobSystem 𝔽) (φ : R →+* T) (Q : Polynomial R) :
    MvPolynomial.map φ (l3c_polyToMv S Q) = l3c_polyToMv S (Q.map φ) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      have hsum : l3c_polyToMv S (p + q) =
          l3c_polyToMv S p + l3c_polyToMv S q := by
        simp [l3c_polyToMv, Polynomial.eval₂_add]
      rw [hsum, map_add, hp, hq]
      simp [l3c_polyToMv, Polynomial.map_add, Polynomial.eval₂_add]
  | monomial n a =>
      simp [l3c_polyToMv, Polynomial.eval₂_monomial, Polynomial.map_monomial,
        MvPolynomial.map_monomial, MvPolynomial.map_C, MvPolynomial.map_X]

private noncomputable def l3c_clearedPoly (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (x : Fin S.m → L)
    (A : Fin S.D → Polynomial L) (β : Polynomial L) (N : ℕ) :
    MvPolynomial (Fin (S.h + 1)) L :=
  ∑ μ ∈ P.support,
    MvPolynomial.C (algebraMap 𝔽 L (P.coeff μ)) *
      (∏ i : Fin S.m, MvPolynomial.C (x i) ^ μ (S.ix i)) *
      (∏ j : Fin (S.h + 1), MvPolynomial.X j ^ μ (S.itz j)) *
      (l3c_polyToMv S β) ^ (N - ∑ k : Fin S.D, μ (S.iY k)) *
      (∏ k : Fin S.D, (l3c_polyToMv S (A k)) ^ μ (S.iY k))

private lemma l3c_map_eq (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (P : MvPolynomial (Fin S.NN) 𝔽)
    (A : Fin S.D → Polynomial L) (β : Polynomial L) (N : ℕ) :
    MvPolynomial.map amb.ι.toRingHom (l3c_clearedPoly S P η A β N) =
      l2b2_clearedPoly S P (fun i => amb.ι (η i))
        (fun k => (A k).map amb.ι.toRingHom) (β.map amb.ι.toRingHom) N := by
  classical
  unfold l3c_clearedPoly l2b2_clearedPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  simp only [map_mul, map_pow, map_prod, MvPolynomial.map_C, MvPolynomial.map_X,
    l3c_polyToMv_map]
  rw [show amb.ι.toRingHom (algebraMap 𝔽 L (P.coeff μ)) =
    algebraMap 𝔽 M (P.coeff μ) from amb.ι.commutes _]
  rfl

private lemma l3c_injective_amb (amb : AmbientData 𝔽 L M) :
    Function.Injective (amb.ι.toRingHom : L →+* M) := by
  intro a b h
  have h' : amb.ι a = amb.ι b := h
  have hzero : ‖a - b‖ = 0 := by
    rw [← amb.isometry, map_sub, h', sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma l3c_totalDegree_map_eq {σ : Type*} {K T : Type*} [CommSemiring K] [CommSemiring T]
    (φ : K →+* T) (hφ : Function.Injective φ) (P : MvPolynomial σ K) :
    (MvPolynomial.map φ P).totalDegree = P.totalDegree := by
  classical
  have hs := MvPolynomial.support_map_of_injective P hφ
  simp only [MvPolynomial.totalDegree, hs]

private lemma l3c_gaussNormMv_map_eq {σ : Type*} {K T : Type*} [NormedField K] [NormedField T]
    (φ : K →+* T) (hφ : Function.Injective φ) (hiso : ∀ x, ‖φ x‖ = ‖x‖)
    (P : MvPolynomial σ K) :
    gaussNormMv (MvPolynomial.map φ P) = gaussNormMv P := by
  classical
  unfold gaussNormMv
  rw [MvPolynomial.support_map_of_injective P hφ]
  congr 1
  refine Finset.sup_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map]
  apply NNReal.coe_injective
  simp [hiso]

private lemma l3c_clearedPoly_totalDegree_le (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (P : MvPolynomial (Fin S.NN) 𝔽)
    (A : Fin S.D → Polynomial L) (β : Polynomial L) (N R : ℕ)
    (hN : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ N)
    (hβ : (β.map amb.ι.toRingHom).natDegree ≤ R)
    (hA : ∀ k, ((A k).map amb.ι.toRingHom).natDegree ≤ R) :
    (l3c_clearedPoly S P η A β N).totalDegree ≤ P.totalDegree + N * R := by
  classical
  let φ : L →+* M := amb.ι.toRingHom
  have hinj : Function.Injective φ := l3c_injective_amb amb
  have hmap := l3c_map_eq S amb η P A β N
  have hdeg_eq : (l3c_clearedPoly S P η A β N).totalDegree =
      (MvPolynomial.map φ (l3c_clearedPoly S P η A β N)).totalDegree :=
    (l3c_totalDegree_map_eq φ hinj _).symm
  rw [hdeg_eq, hmap]
  exact l2b2_totalDegree_clearedPoly_le S P (fun i => amb.ι (η i))
    (fun k => (A k).map φ) (β.map φ) N R hN hβ hA

private lemma l3c_degZ_le_totalDegree (S : FrobSystem 𝔽) {P : MvPolynomial (Fin S.NN) 𝔽}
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

set_option maxHeartbeats 2000000 in
/-- L3a (`prop:dimension`(c)). For every `a ≥ 1` there is a polynomially bounded `N_ℓ` with
`Q^{N_ℓ}` polynomially bounded such that eventually: every `P` over `𝔽` of degree `≤ ℓ^a` with
`P ∘ Φ^{N_ℓ} ∘ S ∈ I(V ℓ)` lies in `I(W ℓ)`. -/
private theorem dimension_c_explicit (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (a : ℕ) (ha : 1 ≤ a) :
    ∃ N : ℕ → ℕ, PolyBounded 𝒰 N ∧ PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ P : MvPolynomial (Fin S.NN) 𝔽, P.totalDegree ≤ ℓ ^ a →
        aeval (S.orbitPoly (N ℓ)) P ∈ vanishingIdeal 𝔽 (V ℓ) → P ∈ vanishingIdeal 𝔽 (W ℓ)) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ),
        N ℓ ≤ ℓ ^ (a + 4) ∧ Fintype.card 𝔽 ^ N ℓ ≤ ℓ ^ (a + 4)) := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) := isUltrametricDist_gaussCompletion
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Fintype.card 𝔽 = p ^ s := by simpa [s] using hqcard
  have hp2 : 2 ≤ p := hp.two_le
  haveI : CharP L p := by
    have hinj : Function.Injective (algebraMap 𝔽 L) := RingHom.injective _
    exact charP_of_injective_algebraMap hinj p
  obtain ⟨eL, lL, heL, ⟨kL, hlLpow⟩, hinterp⟩ := Gf.interpolation p
  let hInterp := hinterp M amb.ι.toRingHom amb.isometry
  have hlL : 1 ≤ lL := by
    rw [hlLpow]
    exact Nat.one_le_pow kL p (by omega)
  obtain ⟨lam, cA, hlam, hcA, hL3⟩ := H.adm.L3
  let Cnat : ℕ := Nat.ceil cA
  have hcA_leC : cA ≤ (Cnat : ℝ) := Nat.le_ceil cA
  have hCnat1 : 1 ≤ Cnat := by
    have h : (1 : ℝ) ≤ (Cnat : ℝ) := hcA.trans hcA_leC
    exact_mod_cast h
  obtain ⟨N, hNpoly, hBpoly, hNspec, hNbound⟩ :=
    @l3_choose_N 𝔽 _ _ 𝒰 H.free eL lL Cnat (a + 2) (by omega) hCnat1 hlL
  refine ⟨N, hNpoly, hBpoly, ?_, hNbound⟩
  let cA0 : ℕ := Finset.univ.sup fun i : Fin S.D =>
    Finset.univ.sup fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree
  let cB0 : ℕ := Finset.univ.sup fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree
  let cY0 : ℕ := Finset.univ.sup fun i : Fin S.D => (S.y i).totalDegree
  let cS : ℕ := max 1 (max cA0 (max cB0 cY0))
  have hcS1 : 1 ≤ cS := le_max_left _ _
  have hAcS : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cS := by
    intro i k
    have h1 : (S.liftXT (S.A i k)).totalDegree ≤
        Finset.univ.sup (fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree) :=
      Finset.le_sup (f := fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree) (Finset.mem_univ k)
    have h2 : _ ≤ cA0 :=
      Finset.le_sup (f := fun i : Fin S.D =>
        Finset.univ.sup fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree) (Finset.mem_univ i)
    exact (h1.trans h2).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbcS : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ cS := by
    intro i
    have h1 : (S.liftXT (S.b i)).totalDegree ≤ cB0 :=
      Finset.le_sup (f := fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree) (Finset.mem_univ i)
    exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hycS : ∀ i, (S.y i).totalDegree ≤ cS := by
    intro i
    have h1 : (S.y i).totalDegree ≤ cY0 :=
      Finset.le_sup (f := fun i : Fin S.D => (S.y i).totalDegree) (Finset.mem_univ i)
    exact h1.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hBpoly_saved : PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) := hBpoly
  obtain ⟨Cb, hCb⟩ := hBpoly
  let Cq : ℕ := Cb + a + 2
  obtain ⟨C', hlargeW⟩ := H.W_loci.large a
  obtain ⟨ε0, hε0neg, hsmallV⟩ := H.V_loci.small Cq
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  let εfun : ℕ → ℝ := fun ℓ => max 0 (ε0 ℓ)
  have hεfun_neg : Negligible 𝒰 b εfun := by
    intro C
    filter_upwards [hε0neg C] with ℓ hℓ
    dsimp only [εfun]
    by_cases h0 : 0 ≤ ε0 ℓ
    · rw [max_eq_right h0]; exact hℓ
    · rw [max_eq_left (le_of_not_ge h0)]
      exact Real.rpow_nonneg hb0.le _
  have hεfun0 : ∀ ℓ, 0 ≤ εfun ℓ := fun ℓ => le_max_left 0 _
  obtain ⟨ρ₀, C₀, Gx, ϖ₀, hρ₀, hρle, hϖ₀, hC₀, hGxη, hGxDisc, hGxLip, hGxDiff,
    hGxInv, hGxTate⟩ := H.adm.L2
  have hηball : (fun j => amb.ι (η j)) ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨fun i => congrArg amb.ι (H.pt.marking i), fun j => ?_⟩
    simp [hρ₀.le]
  have hGdisc : ∀ k, IsDisc b (G k) ∧ discNorm b (G k) ≤ C₀ := by
    intro k
    have h := hGxDisc (fun j => amb.ι (η j)) hηball k
    have hGx_eq : Gx (fun j => amb.ι (η j)) = G := hGxη
    rw [hGx_eq] at h
    have hb_eq : b = ‖Gf.θ‖ := rfl
    simpa [b] using h
  obtain ⟨κ, hκC, hκt, hκnorm, hκG⟩ := H.Gk_spec
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1 : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1, amb.isometry, Gf.norm_const c hc]
  let Ha : ℕ → ℕ := fun ℓ => ℓ ^ a
  let Rfun : ℕ → ℕ := fun ℓ => Cnat * (ℓ + 1)
  let B : ℕ → ℕ := fun ℓ => Fintype.card 𝔽 ^ N ℓ
  have hBpoly_keep : PolyBounded 𝒰 B := hBpoly_saved
  let δapprox : ℕ → ℝ := fun ℓ => b ^ (-(lam ^ (ℓ : ℕ)))
  let δK : ℕ → ℝ := fun ℓ => b ^ Rfun ℓ * δapprox ℓ
  let xsup : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
  have hxsup0 : 0 ≤ xsup := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hxsup_bound : ∀ i : Fin S.m, ‖amb.ι (η i)‖ ≤ xsup := by
    intro i
    dsimp only [xsup]
    exact Finset.single_le_sum (f := fun j : Fin S.m => ‖amb.ι (η j)‖)
      (fun j _ => norm_nonneg (amb.ι (η j))) (Finset.mem_univ i)
  let Rθb : ℕ → ℝ := fun ℓ => b ^ Rfun ℓ * (C₀ + δapprox ℓ)
  let RbK : ℕ → ℝ := fun ℓ => max 1 (max C₀ (max xsup (δK ℓ)))
  let RbM : ℕ → ℝ := fun ℓ => max 1 (max b (max C₀ (max xsup (Rθb ℓ))))
  let ηfun : ℕ → ℝ := fun ℓ =>
    (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) + RbM ℓ ^ Ha ℓ * δapprox ℓ +
      (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ
  have hev_ge (D : ℕ) : ∀ᶠ ℓ in (𝒰 : Filter ℕ), D ≤ ℓ := by
    apply H.free
    simpa [Nat.cofinite_eq_atTop] using Filter.eventually_ge_atTop D
  have hM0_ex : ∃ M0 : ℕ, max 2 (max C₀ (max xsup 1)) ≤ b ^ M0 := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hb
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (htend.eventually_ge_atTop (max 2 (max C₀ (max xsup 1))))
    exact ⟨k0, hk0 k0 le_rfl⟩
  obtain ⟨M0, hM0⟩ := hM0_ex
  have hM0_ge1 : 1 ≤ M0 := by
    by_contra h
    have h0 : M0 = 0 := by omega
    subst M0
    have h2 : (2 : ℝ) ≤ 1 := by
      calc (2 : ℝ) ≤ max 2 (max C₀ (max xsup 1)) := le_max_left _ _
        _ ≤ b ^ 0 := hM0
        _ = 1 := pow_zero b
    norm_num at h2
  have hM0_two : (2 : ℝ) ≤ b ^ M0 := le_trans (le_max_left _ _) hM0
  have hM0_C0 : C₀ ≤ b ^ M0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM0)
  have hM0_xsup : xsup ≤ b ^ M0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hM0))
  have hM0_one : (1 : ℝ) ≤ b ^ M0 := by linarith
  have hM0_b : b ≤ b ^ M0 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ M0 := pow_le_pow_right₀ hb1 hM0_ge1
  have hC0_add : C₀ + 1 ≤ b ^ (2 * M0) := by
    have h1 : C₀ + 1 ≤ b ^ M0 + b ^ M0 := add_le_add hM0_C0 hM0_one
    have h2 : b ^ M0 + b ^ M0 ≤ b ^ M0 * b ^ M0 := by
      have hpos : 0 ≤ b ^ M0 := pow_nonneg hb0.le _
      nlinarith
    calc C₀ + 1 ≤ b ^ M0 * b ^ M0 := h1.trans h2
      _ = b ^ (M0 + M0) := by rw [← pow_add]
      _ = b ^ (2 * M0) := by congr 1; omega
  have hpolyR : PolyBounded 𝒰 Rfun := by
    refine ⟨3, ?_⟩
    filter_upwards [hev_ge (max Cnat 2)] with ℓ hℓ
    have hC : Cnat ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have h1 : Rfun ℓ ≤ Cnat * (2 * ℓ) := by
      dsimp only [Rfun]
      exact Nat.mul_le_mul_left Cnat (by omega)
    calc Rfun ℓ ≤ Cnat * (2 * ℓ) := h1
      _ ≤ ℓ * (2 * ℓ) := Nat.mul_le_mul_right _ hC
      _ = 2 * ℓ ^ 2 := by ring
      _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_right _ hℓ2
      _ = ℓ ^ 3 := by ring
  have hpolyHa : PolyBounded 𝒰 Ha :=
    ⟨a, Filter.Eventually.of_forall fun ℓ => le_rfl⟩
  have hpolyOne : PolyBounded 𝒰 (fun _ : ℕ => 1) := by
    refine ⟨0, Filter.Eventually.of_forall fun ℓ => ?_⟩
    simp
  have hpolyConst : PolyBounded 𝒰 (fun _ : ℕ => 2 * M0) := by
    refine ⟨1, ?_⟩
    filter_upwards [hev_ge (2 * M0)] with ℓ hℓ
    simpa using hℓ
  have hpolyExp1 : PolyBounded 𝒰 (fun ℓ => (Rfun ℓ + 2 * M0) * Ha ℓ) :=
    (hpolyR.add H.free hpolyConst).mul hpolyHa
  have hpolyExp2 : PolyBounded 𝒰 (fun ℓ => (Rfun ℓ + 2 * M0) * Ha ℓ + Rfun ℓ) :=
    hpolyExp1.add H.free hpolyR
  have hmodExp1 : Moderate 𝒰 b (fun ℓ => b ^ (((Rfun ℓ + 2 * M0) * Ha ℓ : ℕ) : ℝ)) :=
    moderate_pow_of_polyBounded (𝒰 := 𝒰) (b := b) hb hpolyExp1
  have hmodExp2 : Moderate 𝒰 b
      (fun ℓ => b ^ (((Rfun ℓ + 2 * M0) * Ha ℓ + Rfun ℓ : ℕ) : ℝ)) :=
    moderate_pow_of_polyBounded (𝒰 := 𝒰) (b := b) hb hpolyExp2
  have hδapprox0 : ∀ ℓ, 0 ≤ δapprox ℓ := fun ℓ => Real.rpow_nonneg hb0.le _
  have hδle1 : ∀ ℓ, δapprox ℓ ≤ 1 := by
    intro ℓ
    dsimp only [δapprox]
    have hle : -(lam ^ (ℓ : ℕ)) ≤ 0 := neg_nonpos.mpr (pow_nonneg (by linarith) _)
    have hpow := Real.rpow_le_rpow_of_exponent_le hb.le hle
    simpa using hpow
  have hδapprox_neg : Negligible 𝒰 b δapprox := by
    have h := l2b2_negligible_lam_pow (b := b) (lam := lam) hb hlam H.free 0
    refine l2b2_negligible_of_nonneg_le (fun ℓ => hδapprox0 ℓ) (fun ℓ => ?_) h
    dsimp only [δapprox]
    congr 1
    norm_num
  have hδK0 : ∀ ℓ, 0 ≤ δK ℓ := fun ℓ =>
    mul_nonneg (pow_nonneg hb0.le _) (hδapprox0 ℓ)
  have hRbK_le : ∀ ℓ, RbK ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
    intro ℓ
    have hpow1 : (1 : ℝ) ≤ b ^ (Rfun ℓ + 2 * M0) := one_le_pow₀ hb1
    have hm0 : M0 ≤ Rfun ℓ + 2 * M0 := by omega
    have hRpow : b ^ (Rfun ℓ) ≤ b ^ (Rfun ℓ + 2 * M0) :=
      pow_le_pow_right₀ hb1 (by omega)
    have hδK_le : δK ℓ ≤ b ^ (Rfun ℓ) := by
      have h := mul_le_mul_of_nonneg_left (hδle1 ℓ) (pow_nonneg hb0.le (Rfun ℓ))
      simpa [δK] using h
    dsimp only [RbK]
    refine max_le hpow1 (max_le ?_ (max_le ?_ ?_))
    · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hδK_le.trans hRpow
  have hRbM_le : ∀ ℓ, RbM ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
    intro ℓ
    have hpow1 : (1 : ℝ) ≤ b ^ (Rfun ℓ + 2 * M0) := one_le_pow₀ hb1
    have hm0 : M0 ≤ Rfun ℓ + 2 * M0 := by omega
    have hRθ_le : Rθb ℓ ≤ b ^ (Rfun ℓ + 2 * M0) := by
      have hδC : C₀ + δapprox ℓ ≤ C₀ + 1 := by linarith [hδle1 ℓ]
      have hmul := mul_le_mul_of_nonneg_left hC0_add (pow_nonneg hb0.le (Rfun ℓ))
      have h1 : Rθb ℓ ≤ b ^ (Rfun ℓ) * b ^ (2 * M0) := by
        dsimp only [Rθb]
        exact (mul_le_mul_of_nonneg_left hδC (pow_nonneg hb0.le _)).trans hmul
      calc Rθb ℓ ≤ b ^ (Rfun ℓ) * b ^ (2 * M0) := h1
        _ = b ^ (Rfun ℓ + 2 * M0) := by rw [← pow_add]
    dsimp only [RbM]
    refine max_le hpow1 (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · exact hM0_b.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hRθ_le
  have hRbK1 : ∀ ℓ, 1 ≤ RbK ℓ := fun ℓ => le_max_left 1 _
  have hRbM1 : ∀ ℓ, 1 ≤ RbM ℓ := fun ℓ => le_max_left 1 _
  have hmodRbMpow : Moderate 𝒰 b (fun ℓ => RbM ℓ ^ Ha ℓ) := by
    refine l2b2_moderate_of_le hmodExp1
      (fun ℓ => pow_nonneg (le_trans zero_le_one (hRbM1 ℓ)) _) ?_
    filter_upwards with ℓ
    calc RbM ℓ ^ Ha ℓ ≤ (b ^ (Rfun ℓ + 2 * M0)) ^ Ha ℓ :=
          pow_le_pow_left₀ (le_trans zero_le_one (hRbM1 ℓ)) (hRbM_le ℓ) _
      _ = b ^ ((Rfun ℓ + 2 * M0) * Ha ℓ) := by rw [pow_mul]
      _ = b ^ (((Rfun ℓ + 2 * M0) * Ha ℓ : ℕ) : ℝ) := by rw [Real.rpow_natCast]
  have hmodRbKcomb : Moderate 𝒰 b (fun ℓ => RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) := by
    refine l2b2_moderate_of_le hmodExp2
      (fun ℓ => mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbK1 ℓ)) _) (pow_nonneg hb0.le _)) ?_
    filter_upwards with ℓ
    calc RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ ≤ (b ^ (Rfun ℓ + 2 * M0)) ^ Ha ℓ * b ^ Rfun ℓ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (le_trans zero_le_one (hRbK1 ℓ)) (hRbK_le ℓ) _)
            (pow_nonneg hb0.le _)
      _ = b ^ ((Rfun ℓ + 2 * M0) * Ha ℓ) * b ^ Rfun ℓ := by
          exact congrArg (fun x : ℝ => x * b ^ Rfun ℓ)
            (pow_mul b (Rfun ℓ + 2 * M0) (Ha ℓ)).symm
      _ = b ^ ((Rfun ℓ + 2 * M0) * Ha ℓ + Rfun ℓ : ℕ) := by rw [← pow_add]
      _ = b ^ (((Rfun ℓ + 2 * M0) * Ha ℓ + Rfun ℓ : ℕ) : ℝ) :=
          (Real.rpow_natCast b ((Rfun ℓ + 2 * M0) * Ha ℓ + Rfun ℓ)).symm
  have hB1 : ∀ ℓ, 1 ≤ B ℓ := fun ℓ =>
    Nat.one_le_pow (N ℓ) (Fintype.card 𝔽) (by have := Fintype.card_pos (α := 𝔽); omega)
  have hrootneg : Negligible 𝒰 b (fun ℓ => (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹)) :=
    hεfun_neg.rpow_inv H.free hb hεfun0 hBpoly_keep hB1
  have hterm2 : Negligible 𝒰 b (fun ℓ => RbM ℓ ^ Ha ℓ * δapprox ℓ) := by
    have h := hδapprox_neg.mul_moderate H.free hb hmodRbMpow hδapprox0
      (fun ℓ => pow_nonneg (le_trans zero_le_one (hRbM1 ℓ)) _)
    refine l2b2_negligible_of_nonneg_le
      (fun ℓ => mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbM1 ℓ)) _) (hδapprox0 ℓ))
      (fun ℓ => le_of_eq ?_) h
    ring
  have hterm3 : Negligible 𝒰 b (fun ℓ => (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ) := by
    have h := hδapprox_neg.mul_moderate H.free hb hmodRbKcomb hδapprox0
      (fun ℓ => mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbK1 ℓ)) _) (pow_nonneg hb0.le _))
    refine l2b2_negligible_of_nonneg_le
      (fun ℓ => mul_nonneg
        (mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbK1 ℓ)) _) (pow_nonneg hb0.le _))
        (hδapprox0 ℓ)) (fun ℓ => le_of_eq ?_) h
    ring
  have hηneg : Negligible 𝒰 b ηfun := by
    have h12 := l2b2_negligible_add H.free hb hrootneg hterm2
      (fun ℓ => Real.rpow_nonneg (hεfun0 ℓ) _)
      (fun ℓ => mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbM1 ℓ)) _) (hδapprox0 ℓ))
    have h123 := l2b2_negligible_add H.free hb h12 hterm3
      (fun ℓ => add_nonneg (Real.rpow_nonneg (hεfun0 ℓ) _)
        (mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbM1 ℓ)) _) (hδapprox0 ℓ)))
      (fun ℓ => mul_nonneg
        (mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbK1 ℓ)) _) (pow_nonneg hb0.le _))
        (hδapprox0 ℓ))
    simpa [ηfun] using h123
  have hηsmall : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ηfun ℓ < b ^ (-((ℓ : ℝ) ^ C')) := by
    have hlem := hηneg (C' + 1)
    filter_upwards [hlem, hev_ge 2] with ℓ hℓ hℓ2
    have hℓr1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    have hpos : 0 < (ℓ : ℝ) ^ C' := pow_pos (by linarith) _
    have hlt : -((ℓ : ℝ) ^ (C' + 1)) < -((ℓ : ℝ) ^ C') := by
      rw [pow_succ]
      nlinarith
    have hstrict := Real.rpow_lt_rpow_of_exponent_lt hb hlt
    exact hℓ.trans_lt hstrict
  filter_upwards [hsmallV, hlargeW, hCb, hηsmall, hev_ge 2, hev_ge (Cnat + 2),
    hev_ge (4 * cS ^ 2 + 1)] with ℓ hsmallVℓ hlargeWℓ hCbℓ hηsmallℓ hℓ2 hℓCnat hℓcS
  intro P hPdeg hQxmem
  have hℓ1 : 1 ≤ ℓ := by omega
  have hspec := hNspec ℓ hℓ1
  let Dtot : ℕ := Ha ℓ * (1 + Rfun ℓ)
  have hDtot_le_pow : Dtot ≤ ℓ ^ (a + 2) := by
    have hcoef : 1 + Cnat * (ℓ + 1) ≤ ℓ ^ 2 := by
      have hc : Cnat + 2 ≤ ℓ := hℓCnat
      nlinarith [Nat.zero_le Cnat, Nat.zero_le ℓ]
    have hpoweq : ℓ ^ (a + 2) = ℓ ^ a * ℓ ^ 2 := by rw [pow_add]
    rw [hpoweq]
    dsimp only [Dtot, Ha, Rfun]
    exact Nat.mul_le_mul_left _ hcoef
  have hDlt : eL * Dtot < B ℓ := by
    have h1 : Dtot ≤ ℓ ^ (a + 2) * (1 + Cnat * (ℓ + 1)) := by
      dsimp only [Dtot, Ha, Rfun]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega : a ≤ a + 2))
    have h2 : eL * Dtot ≤ eL * (ℓ ^ (a + 2) * (1 + Cnat * (ℓ + 1))) :=
      Nat.mul_le_mul_left eL h1
    have h3 : eL * (ℓ ^ (a + 2) * (1 + Cnat * (ℓ + 1))) < B ℓ := by
      dsimp only [B]
      simpa [Nat.mul_assoc] using hspec.1
    exact h2.trans_lt h3
  have hDle : lL * (Dtot + 1) ≤ B ℓ := by
    have h1 : Dtot + 1 ≤ ℓ ^ (a + 2) + 1 := Nat.add_le_add_right hDtot_le_pow 1
    have h2 : lL * (Dtot + 1) ≤ lL * (ℓ ^ (a + 2) + 1) := Nat.mul_le_mul_left lL h1
    dsimp only [B]
    exact h2.trans hspec.2
  have hBpos : 0 < B ℓ := by
    dsimp only [B]
    exact pow_pos (by have := Fintype.one_lt_card (α := 𝔽); omega) _
  have hrootEx : ∀ i : Fin (S.h + 1), ∃ r : M, r ^ B ℓ = amb.ι (Gf.marking i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ hBpos
  let δB : Fin (S.h + 1) → M := fun i => Classical.choose (hrootEx i)
  have hδBroot : ∀ i, δB i ^ B ℓ = amb.ι (Gf.marking i) :=
    fun i => Classical.choose_spec (hrootEx i)
  have hB1' : 1 ≤ B ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hBpos)
  have hδBn : ∀ i, ‖δB i‖ ≤ b := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · have hroot0 := hδBroot 0
      have hmark0 : Gf.marking 0 = Gf.θ := by simp [GaussField.marking]
      have hpow : ‖δB 0‖ ^ B ℓ = b := by
        rw [← norm_pow, hroot0, hmark0, amb.isometry]
      by_cases hle : ‖δB 0‖ ≤ 1
      · exact hle.trans (le_of_lt hb)
      · push_neg at hle
        have hlepow : ‖δB 0‖ ≤ ‖δB 0‖ ^ B ℓ := by
          calc ‖δB 0‖ = ‖δB 0‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖δB 0‖ ^ B ℓ := pow_le_pow_right₀ (le_of_lt hle) hB1'
        rw [hpow] at hlepow
        exact hlepow
    · have hroot := hδBroot k.succ
      have hmark : Gf.marking k.succ = Gf.ζ k := by simp [GaussField.marking]
      have hnormpow : ‖δB k.succ‖ ^ B ℓ = 1 := by
        rw [← norm_pow, hroot, hmark]
        exact (amb.isometry (Gf.ζ k)).trans (Gf.norm_zeta k)
      have hBne : B ℓ ≠ 0 := Nat.ne_of_gt hBpos
      have hnorm1 : ‖δB k.succ‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) hBne).mp hnormpow
      rw [hnorm1]
      exact le_of_lt hb
  have hθNroot : (δB 0) ^ (Fintype.card 𝔽 ^ N ℓ) = amb.ι Gf.θ := by
    simpa [B, GaussField.marking] using hδBroot 0
  have horbit := orbit_identity S Gf amb η G H.pt (N ℓ) (δB 0) hθNroot
  let xM : Fin S.m → M := fun i => amb.ι (η i)
  let yG : Fin S.D → M := fun k => psEval (G k) (δB 0)
  let vG : Fin S.NN → M := l2b2_pt xM δB yG
  let Qx : MvPolynomial (Fin S.m) 𝔽 := MvPolynomial.aeval (R := 𝔽) (S.orbitPoly (N ℓ)) P
  have hBle : B ℓ ≤ ℓ ^ Cb := by simpa [B] using hCbℓ
  have hQxdeg : Qx.totalDegree ≤ ℓ ^ Cq := by
    have hdeg0 := S.totalDegree_aeval_orbitPoly_le cS hcS1 hAcS hbcS hycS (N ℓ) P
    have hbase : Fintype.card 𝔽 ^ N ℓ * P.totalDegree ≤ ℓ ^ Cb * Ha ℓ :=
      Nat.mul_le_mul hBle hPdeg
    have hm := Nat.mul_le_mul_left (4 * cS ^ 2) hbase
    have hpow : ℓ ^ Cb * Ha ℓ = ℓ ^ (Cb + a) := by
      dsimp only [Ha]
      rw [← pow_add]
    have hconst : 4 * cS ^ 2 ≤ ℓ := by omega
    have hbig : 4 * cS ^ 2 * (ℓ ^ Cb * Ha ℓ) ≤ ℓ * ℓ ^ (Cb + a) := by
      rw [hpow]
      exact Nat.mul_le_mul_right _ hconst
    have hstep : ℓ * ℓ ^ (Cb + a) = ℓ ^ (Cb + a + 1) := by
      rw [pow_succ']
    have hfin : ℓ ^ (Cb + a + 1) ≤ ℓ ^ Cq :=
      Nat.pow_le_pow_right (by omega) (by dsimp [Cq]; omega)
    refine hdeg0.trans ?_
    calc 4 * cS ^ 2 * Fintype.card 𝔽 ^ N ℓ * P.totalDegree
        = 4 * cS ^ 2 * (Fintype.card 𝔽 ^ N ℓ * P.totalDegree) := by ring
      _ ≤ 4 * cS ^ 2 * (ℓ ^ Cb * Ha ℓ) := hm
      _ ≤ ℓ * ℓ ^ (Cb + a) := hbig
      _ = ℓ ^ (Cb + a + 1) := hstep
      _ ≤ ℓ ^ Cq := hfin
  have hsmallQx0 := hsmallVℓ Qx hQxmem hQxdeg
  have hsmallQx : ‖MvPolynomial.aeval (R := 𝔽) xM Qx‖ ≤ εfun ℓ :=
    hsmallQx0.trans (le_max_right 0 (ε0 ℓ))
  haveI hCharM : CharP M p := by
    have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
    exact charP_of_injective_algebraMap hinj p
  have hBNpow : B ℓ = p ^ (s * N ℓ) := by
    dsimp only [B]
    rw [hqcard']
    exact (pow_mul p s (N ℓ)).symm
  have hfixBN : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ (s * N ℓ)) = algebraMap 𝔽 M c := by
    intro c
    have h : (algebraMap 𝔽 M c) ^ (Fintype.card 𝔽 ^ N ℓ) = algebraMap 𝔽 M c := by
      rw [← map_pow]
      exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card_pow (N ℓ) c)
    have hcardp : Fintype.card 𝔽 ^ N ℓ = p ^ (s * N ℓ) := by
      simpa [B] using hBNpow
    rw [← hcardp]
    exact h
  have hcomp1 : (MvPolynomial.aeval (R := 𝔽) xM).toRingHom.comp
      (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly (N ℓ))).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (fun i => MvPolynomial.aeval (R := 𝔽) xM
        (S.orbitPoly (N ℓ) i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hx_orbit : ∀ i, MvPolynomial.aeval (R := 𝔽) xM (S.orbitPoly (N ℓ) i) =
      amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i)) := by
    intro i
    have hcomp : amb.ι.toRingHom.comp (MvPolynomial.aeval (R := 𝔽) η).toRingHom =
        (MvPolynomial.aeval (R := 𝔽) xM).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [amb.ι.commutes]
      · intro j; simp [xM]
    exact (DFunLike.congr_fun hcomp (S.orbitPoly (N ℓ) i)).symm
  have hQx_eq : MvPolynomial.aeval (R := 𝔽) xM Qx =
      MvPolynomial.aeval (R := 𝔽)
        (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i))) P := by
    dsimp only [Qx]
    have h1 : MvPolynomial.aeval (R := 𝔽) xM
        (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly (N ℓ)) P) =
        MvPolynomial.aeval (R := 𝔽) (fun i => MvPolynomial.aeval (R := 𝔽) xM
          (S.orbitPoly (N ℓ) i)) P := by
      simpa using DFunLike.congr_fun hcomp1 P
    rw [h1]
    rw [show (fun i => MvPolynomial.aeval (R := 𝔽) xM (S.orbitPoly (N ℓ) i)) =
        (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i))) from
      funext fun i => hx_orbit i]
  have hcoord : ∀ i, vG i ^ (p ^ (s * N ℓ)) =
      amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i)) := by
    intro i
    have hpowcoord : vG i ^ B ℓ =
        amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i)) := by
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change vG (S.ix j) ^ B ℓ = _
          rw [show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j]
          have hix := orbitPoly_ix S (N ℓ) j
          simp only [FrobSystem.ix] at hix
          rw [hix]
          rw [show (MvPolynomial.aeval (R := 𝔽) η
              (MvPolynomial.X j ^ Fintype.card 𝔽 ^ N ℓ)) =
              (η j) ^ (Fintype.card 𝔽 ^ N ℓ) by
            rw [map_pow, MvPolynomial.aeval_X]]
          simpa [xM, B] using (map_pow amb.ι (η j) (Fintype.card 𝔽 ^ N ℓ)).symm
        · change vG (S.itz t) ^ B ℓ = _
          rw [show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t]
          rw [hδBroot t]
          exact (horbit.2.1 t).symm
      · change vG (S.iY k) ^ B ℓ = _
        rw [show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
        simpa [B, yG, FrobSystem.iY] using (horbit.2.2 k).symm
    simpa [hBNpow] using hpowcoord
  have hpow_eval : (MvPolynomial.aeval (R := 𝔽) vG P) ^ B ℓ =
      MvPolynomial.aeval (R := 𝔽) xM Qx := by
    rw [hBNpow, aeval_pow_char_mv P vG hfixBN]
    rw [show (fun i => vG i ^ (p ^ (s * N ℓ))) =
        (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly (N ℓ) i))) from
      funext hcoord]
    exact hQx_eq.symm
  have hnormpow : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ ^ B ℓ ≤ εfun ℓ := by
    calc ‖MvPolynomial.aeval (R := 𝔽) vG P‖ ^ B ℓ
        = ‖(MvPolynomial.aeval (R := 𝔽) vG P) ^ B ℓ‖ :=
          (norm_pow (MvPolynomial.aeval (R := 𝔽) vG P) (B ℓ)).symm
      _ = ‖MvPolynomial.aeval (R := 𝔽) xM Qx‖ := by rw [hpow_eval]
      _ ≤ εfun ℓ := hsmallQx
  have hroot_bound : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ ≤ (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) := by
    have hnn : 0 ≤ ‖MvPolynomial.aeval (R := 𝔽) vG P‖ := norm_nonneg _
    have hBr : (0 : ℝ) < (B ℓ : ℝ) := by exact_mod_cast hBpos
    have hinvnn : 0 ≤ ((B ℓ : ℝ)⁻¹) := inv_nonneg.mpr hBr.le
    have hnormpow_r : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ ^ (B ℓ : ℝ) ≤ εfun ℓ := by
      simpa [Real.rpow_natCast] using hnormpow
    have hstep := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hnormpow_r hinvnn
    have hleft : (‖MvPolynomial.aeval (R := 𝔽) vG P‖ ^ (B ℓ : ℝ)) ^ ((B ℓ : ℝ)⁻¹) =
        ‖MvPolynomial.aeval (R := 𝔽) vG P‖ := by
      rw [← Real.rpow_mul hnn (B ℓ : ℝ) ((B ℓ : ℝ)⁻¹),
        mul_inv_cancel₀ (ne_of_gt hBr), Real.rpow_one]
    rwa [hleft] at hstep
  obtain ⟨Aj, βj, γj, hAjdeg, hβjdeg, hβsup, hβevalL, hβγL, happroxL⟩ := hL3 ℓ
  let AM : Fin S.D → Polynomial M := fun k => (Aj k).map amb.ι.toRingHom
  let βM : Polynomial M := βj.map amb.ι.toRingHom
  let γM : PowerSeries M := γj
  have hRle : cA * ((ℓ : ℝ) + 1) ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hcA_leC (by positivity)
  have hβdegR : βM.natDegree ≤ Rfun ℓ := by
    have hreal : (βj.natDegree : ℝ) ≤ (Rfun ℓ : ℝ) := by
      calc (βj.natDegree : ℝ) ≤ cA * ((ℓ : ℝ) + 1) := hβjdeg
        _ ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) := hRle
        _ = (Rfun ℓ : ℝ) := by dsimp [Rfun]; push_cast; ring
    have hnat : βj.natDegree ≤ Rfun ℓ := by exact_mod_cast hreal
    exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := βj)).trans hnat
  have hAdegR : ∀ k, (AM k).natDegree ≤ Rfun ℓ := by
    intro k
    have hreal : ((Aj k).natDegree : ℝ) ≤ (Rfun ℓ : ℝ) := by
      calc ((Aj k).natDegree : ℝ) ≤ cA * ((ℓ : ℝ) + 1) := hAjdeg k
        _ ≤ (Cnat : ℝ) * ((ℓ : ℝ) + 1) := hRle
        _ = (Rfun ℓ : ℝ) := by dsimp [Rfun]; push_cast; ring
    have hnat : (Aj k).natDegree ≤ Rfun ℓ := by exact_mod_cast hreal
    exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := Aj k)).trans hnat
  have hβcoeffj : ∀ n, ‖βj.coeff n‖ ≤ 1 := by
    intro n
    by_cases hn : n ∈ βj.support
    · have hleNN : ‖βj.coeff n‖₊ ≤ βj.support.sup (fun m => ‖βj.coeff m‖₊) :=
        Finset.le_sup (f := fun m => ‖βj.coeff m‖₊) hn
      rw [hβsup] at hleNN
      exact_mod_cast hleNN
    · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]; norm_num
  have hβcoeff : ∀ n, ‖βM.coeff n‖ ≤ 1 := by
    intro n
    have hc : βM.coeff n = amb.ι (βj.coeff n) := by
      dsimp only [βM]; rw [Polynomial.coeff_map]
      rfl
    rw [hc, amb.isometry]
    exact hβcoeffj n
  have hβeval : ∀ τ : M, ‖τ‖ ≤ b → ‖βM.eval τ‖ = 1 := by
    intro τ hτ
    have h := hβevalL τ hτ
    simpa [βM] using h
  have hβ0 : ‖βM.coeff 0‖ = 1 := by
    have h := hβeval 0 (by rw [norm_zero]; exact hb0.le)
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h
  have hβγ : (βM : PowerSeries M) * γM = 1 := by
    simpa [βM, γM] using hβγL
  have happrox : ∀ k, discNorm b
      (((AM k : Polynomial M) : PowerSeries M) * γM - G k) ≤ δapprox ℓ := by
    intro k
    have h := happroxL k
    simpa [b, AM, γM, δapprox] using h
  let Rpoly : MvPolynomial (Fin (S.h + 1)) L :=
    l3c_clearedPoly S P η Aj βj (Ha ℓ)
  let Qpoly : MvPolynomial (Fin (S.h + 1)) M :=
    MvPolynomial.map amb.ι.toRingHom Rpoly
  have hQmap : Qpoly = l2b2_clearedPoly S P xM AM βM (Ha ℓ) := by
    dsimp only [Qpoly, Rpoly, xM, AM, βM]
    exact l3c_map_eq S amb η P Aj βj (Ha ℓ)
  have hNcleared : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ Ha ℓ := fun μ hμ =>
    (l3c_degZ_le_totalDegree S hμ).trans hPdeg
  have hRtotal : Rpoly.totalDegree ≤ Dtot := by
    have h := l3c_clearedPoly_totalDegree_le S amb η P Aj βj (Ha ℓ) (Rfun ℓ) hNcleared
      (by simpa [βM] using hβdegR) (fun k => by simpa [AM] using hAdegR k)
    have h1 : P.totalDegree + Ha ℓ * Rfun ℓ ≤ Ha ℓ + Ha ℓ * Rfun ℓ :=
      Nat.add_le_add_right hPdeg _
    have h2 : Ha ℓ + Ha ℓ * Rfun ℓ = Dtot := by dsimp only [Dtot]; ring
    exact h.trans (h1.trans (le_of_eq h2))
  have hcoordDeg : ∀ μ ∈ Rpoly.support, μ 0 ≤ Dtot ∧ ∀ j : Fin S.h, μ j.succ ≤ Dtot := by
    intro μ hμ
    have hle : ∀ i : Fin (S.h + 1), μ i ≤ Rpoly.totalDegree := by
      intro i
      have hsingle : μ i ≤ ∑ j : Fin (S.h + 1), μ j := by
        simpa using Finset.single_le_sum (f := fun j : Fin (S.h + 1) => μ j)
          (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
      have hsum : (∑ j : Fin (S.h + 1), μ j) = μ.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype]
        intro j; rfl
      exact hsingle.trans (hsum.trans_le (MvPolynomial.le_totalDegree hμ))
    exact ⟨(hle 0).trans hRtotal, fun j => (hle j.succ).trans hRtotal⟩
  have hRint := hInterp Rpoly Dtot Dtot (B ℓ) hcoordDeg ⟨s * N ℓ, hBNpow⟩ hDlt hDle δB hδBroot
  have hQeval : MvPolynomial.eval δB Qpoly =
      MvPolynomial.eval₂ amb.ι.toRingHom δB Rpoly := by
    dsimp only [Qpoly]
    simpa using (MvPolynomial.eval_map amb.ι.toRingHom δB Rpoly)
  have hβevalθ : ‖βM.eval (δB 0)‖ = 1 := hβeval (δB 0) (hδBn 0)
  have hβevalθ_ne : βM.eval (δB 0) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hβevalθ; norm_num at hβevalθ
  let yR : Fin S.D → M := fun k => (AM k).eval (δB 0) / βM.eval (δB 0)
  let vR : Fin S.NN → M := l2b2_pt xM δB yR
  have hQeval_formula : MvPolynomial.eval δB Qpoly =
      (βM.eval (δB 0)) ^ (Ha ℓ) * MvPolynomial.aeval (R := 𝔽) vR P := by
    rw [hQmap]
    have h := l2b2_eval_clearedPoly S P xM AM βM (Ha ℓ) hNcleared δB hβevalθ_ne
    simpa [vR, yR] using h
  have hgauss_le_eval : gaussNormMv Rpoly ≤ ‖MvPolynomial.aeval (R := 𝔽) vR P‖ := by
    refine hRint.1.trans ?_
    rw [← hQeval, hQeval_formula, norm_mul, norm_pow, hβevalθ, one_pow, one_mul]
  -- comparison of `vR` with `vG`
  have hθnorm : ‖δB 0‖ ≤ b := hδBn 0
  have hγdisc : IsDisc b γM := l2b2_isDisc_inv_poly hb0 βM hβeval γM hβγ
  have hβdisc_b : IsDisc b (βM : PowerSeries M) := isDisc_poly βM hb0
  have hβdisc_le : discNorm b (βM : PowerSeries M) ≤ b ^ Rfun ℓ := by
    have := l2b2_discNorm_poly_le (M := M) (b := b) hb1 βM (D := Rfun ℓ) hβdegR hβcoeff
    simpa using this
  have hAdisc : ∀ k, IsDisc b ((AM k : Polynomial M) : PowerSeries M) :=
    fun k => isDisc_poly (AM k) hb0
  have hAγdisc : ∀ k, IsDisc b (((AM k : Polynomial M) : PowerSeries M) * γM) :=
    fun k => (hAdisc k).mul hγdisc
  have hdiffdisc : ∀ k, IsDisc b (((AM k : Polynomial M) : PowerSeries M) * γM - G k) :=
    fun k => (hAγdisc k).sub (hGdisc k).1
  have hAγ_le : ∀ k, discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM) ≤
      C₀ + δapprox ℓ := by
    intro k
    have hsplit : ((AM k : Polynomial M) : PowerSeries M) * γM =
        G k + (((AM k : Polynomial M) : PowerSeries M) * γM - G k) := by ring
    rw [hsplit]
    have hle := discNorm_add_le hb0 (hGdisc k).1 (hdiffdisc k)
    have h1 := (hGdisc k).2
    have h2 := happrox k
    have hδ0 := hδapprox0 ℓ
    calc discNorm b (G k + (((AM k : Polynomial M) : PowerSeries M) * γM - G k))
        ≤ max (discNorm b (G k)) (discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := hle
      _ ≤ C₀ + δapprox ℓ := max_le (h1.trans (le_add_of_nonneg_right hδ0))
          (h2.trans (le_add_of_nonneg_left (by linarith : (0 : ℝ) ≤ C₀)))
  have hAdisc_le : ∀ k, discNorm b ((AM k : Polynomial M) : PowerSeries M) ≤
      b ^ Rfun ℓ * (C₀ + δapprox ℓ) := by
    intro k
    have hmul : ((AM k : Polynomial M) : PowerSeries M) =
        (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM) := by
      calc ((AM k : Polynomial M) : PowerSeries M)
          = ((AM k : Polynomial M) : PowerSeries M) * 1 := (mul_one _).symm
        _ = ((AM k : Polynomial M) : PowerSeries M) * ((βM : PowerSeries M) * γM) := by rw [hβγ]
        _ = (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM) := by ring
    rw [hmul, discNorm_mul hb0 hβdisc_b (hAγdisc k)]
    have hy0 : 0 ≤ discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM) :=
      l2b2_discNorm_nonneg _ b
    have hbpow0 : 0 ≤ b ^ Rfun ℓ := pow_nonneg hb0.le _
    have := mul_le_mul hβdisc_le (hAγ_le k) hy0 hbpow0
    simpa using this
  have hγeval : psEval γM (δB 0) = (βM.eval (δB 0))⁻¹ := by
    have hmul_eval := psEval_mul_poly_aux (M := M) βM γM (δB 0) hb0 hγdisc hθnorm
    have h1 : βM.eval (δB 0) * psEval γM (δB 0) = 1 := by
      have hps1 : psEval (1 : PowerSeries M) (δB 0) = 1 := by
        rw [← Polynomial.coe_one]
        rw [psEval_poly_coe_aux]
        simp
      rw [← hmul_eval, hβγ]
      exact hps1
    refine mul_left_cancel₀ hβevalθ_ne ?_
    rw [h1, mul_inv_cancel₀ hβevalθ_ne]
  have hRθ_close : ∀ k, ‖yR k - psEval (G k) (δB 0)‖ ≤ δapprox ℓ := by
    intro k
    have hAγ_eval : psEval (((AM k : Polynomial M) : PowerSeries M) * γM) (δB 0) =
        (AM k).eval (δB 0) / βM.eval (δB 0) := by
      rw [psEval_mul_poly_aux (AM k) γM (δB 0) hb0 hγdisc hθnorm, hγeval, div_eq_mul_inv]
    have hdiff_eval : psEval (((AM k : Polynomial M) : PowerSeries M) * γM - G k) (δB 0) =
        psEval (((AM k : Polynomial M) : PowerSeries M) * γM) (δB 0) -
          psEval (G k) (δB 0) := by
      have hsum := psEval_add_aux (M := M)
        (f := (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) (g := G k) (δB 0) hb0
        (hdiffdisc k) (hGdisc k).1 hθnorm
      have hval : (((AM k : Polynomial M) : PowerSeries M) * γM - G k) + G k =
          (((AM k : Polynomial M) : PowerSeries M) * γM) := by ring
      rw [hval] at hsum
      rw [hsum]; ring
    dsimp only [yR]
    rw [← hAγ_eval, ← hdiff_eval]
    exact (summable_eval_of_isDisc hb0 (hdiffdisc k) hθnorm).2.trans (happrox k)
  have hRθ_norm : ∀ k, ‖yR k‖ ≤ Rθb ℓ := by
    intro k
    have hAval : ‖(AM k).eval (δB 0)‖ ≤ discNorm b ((AM k : Polynomial M) : PowerSeries M) := by
      rw [← psEval_poly_coe_aux (AM k) (δB 0)]
      exact (summable_eval_of_isDisc hb0 (hAdisc k) hθnorm).2
    dsimp only [yR]
    rw [norm_div, hβevalθ, div_one]
    exact hAval.trans (hAdisc_le k)
  have hδapprox0l : 0 ≤ δapprox ℓ := hδapprox0 ℓ
  have hRbM1l : 1 ≤ RbM ℓ := hRbM1 ℓ
  have hbRbM : b ≤ RbM ℓ := by
    dsimp only [RbM]
    exact (le_max_left b _).trans (le_max_right 1 _)
  have hC0RbM : C₀ ≤ RbM ℓ := by
    dsimp only [RbM]
    exact ((le_max_left C₀ _).trans (le_max_right b _)).trans (le_max_right 1 _)
  have hxsupRbM : xsup ≤ RbM ℓ := by
    dsimp only [RbM]
    exact (((le_max_left xsup _).trans (le_max_right C₀ _)).trans (le_max_right b _)).trans
      (le_max_right 1 _)
  have hRθbRbM : Rθb ℓ ≤ RbM ℓ := by
    dsimp only [RbM]
    exact (((le_max_right xsup _).trans (le_max_right C₀ _)).trans (le_max_right b _)).trans
      (le_max_right 1 _)
  have hvR_norm : ∀ i : Fin S.NN, ‖vR i‖ ≤ RbM ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vR (S.ix j)‖ ≤ RbM ℓ
        rw [show vR (S.ix j) = xM j from l2b2_pt_ix xM δB yR j]
        exact (hxsup_bound j).trans hxsupRbM
      · change ‖vR (S.itz t)‖ ≤ RbM ℓ
        rw [show vR (S.itz t) = δB t from l2b2_pt_itz xM δB yR t]
        exact (hδBn t).trans hbRbM
    · change ‖vR (S.iY k)‖ ≤ RbM ℓ
      rw [show vR (S.iY k) = yR k from l2b2_pt_iY xM δB yR k]
      exact (hRθ_norm k).trans hRθbRbM
  have hvG_norm : ∀ i : Fin S.NN, ‖vG i‖ ≤ RbM ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vG (S.ix j)‖ ≤ RbM ℓ
        rw [show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j]
        exact (hxsup_bound j).trans hxsupRbM
      · change ‖vG (S.itz t)‖ ≤ RbM ℓ
        rw [show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t]
        exact (hδBn t).trans hbRbM
    · change ‖vG (S.iY k)‖ ≤ RbM ℓ
      rw [show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
      have hyG : ‖psEval (G k) (δB 0)‖ ≤ C₀ :=
        (summable_eval_of_isDisc hb0 (hGdisc k).1 hθnorm).2.trans (hGdisc k).2
      exact hyG.trans hC0RbM
  have hv_diff : ∀ i : Fin S.NN, ‖vR i - vG i‖ ≤ δapprox ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vR (S.ix j) - vG (S.ix j)‖ ≤ δapprox ℓ
        rw [show vR (S.ix j) = xM j from l2b2_pt_ix xM δB yR j,
          show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j, sub_self, norm_zero]
        exact hδapprox0l
      · change ‖vR (S.itz t) - vG (S.itz t)‖ ≤ δapprox ℓ
        rw [show vR (S.itz t) = δB t from l2b2_pt_itz xM δB yR t,
          show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t, sub_self, norm_zero]
        exact hδapprox0l
    · change ‖vR (S.iY k) - vG (S.iY k)‖ ≤ δapprox ℓ
      rw [show vR (S.iY k) = yR k from l2b2_pt_iY xM δB yR k,
        show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
      exact hRθ_close k
  have hlip := norm_aeval_sub_aeval_le (R := M) hF_M P vR vG
    (Rb := RbM ℓ) (δ := δapprox ℓ) hRbM1l hδapprox0l hvR_norm hvG_norm hv_diff (d := Ha ℓ) hPdeg
  have hvR_le_eta : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤ ηfun ℓ := by
    have hsplit : MvPolynomial.aeval (R := 𝔽) vR P =
        MvPolynomial.aeval (R := 𝔽) vG P +
          (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P) := by ring
    have htri : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤
        ‖MvPolynomial.aeval (R := 𝔽) vG P‖ + ‖MvPolynomial.aeval (R := 𝔽) vR P -
          MvPolynomial.aeval (R := 𝔽) vG P‖ := by
      have hstep := norm_add_le (MvPolynomial.aeval (R := 𝔽) vG P)
        (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P)
      exact (le_of_eq (congrArg (fun x => ‖x‖) hsplit)).trans hstep
    have hterm3nonneg : 0 ≤ (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ :=
      mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (hRbK1 ℓ)) _) (pow_nonneg hb0.le _))
        hδapprox0l
    have hcombined : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ +
        ‖MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P‖ ≤
        ηfun ℓ := by
      dsimp only [ηfun]
      have h1 : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ ≤ (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) := hroot_bound
      have h2 : ‖MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P‖ ≤
          RbM ℓ ^ Ha ℓ * δapprox ℓ := hlip
      linarith [h1, h2, hterm3nonneg]
    exact htri.trans hcombined
  have hgauss_le_eta : gaussNormMv Rpoly ≤ ηfun ℓ := hgauss_le_eval.trans hvR_le_eta
  -- bound `frobPointK` by the Gauss-completion comparison point
  let pt0 : Fin S.NN → GaussCompletion M (S.h + 1) := frobPointK S amb η Gk
  have hG1 : ∀ k, IsDisc 1 (G k) := fun k =>
    (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc k).1).1
  have hGk_eq : ∀ k, Gk k = κ ⟨G k, hG1 k⟩ := by
    intro k
    obtain ⟨hk, hGk⟩ := hκG k
    rw [hGk]
  let toR : Polynomial M → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun Q =>
    TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) Q
  let βK : GaussCompletion M (S.h + 1) := κ (toR βM)
  let AK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => κ (toR (AM k))
  let yK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => AK k / βK
  let vK : Fin S.NN → GaussCompletion M (S.h + 1) :=
    l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
      (fun j => gaussVar M (S.h + 1) j) yK
  have hκpoly : ∀ Q : Polynomial M,
      κ (toR Q) = gaussPoly M (S.h + 1) (l2b2_polyToMv S Q) :=
    fun Q => l2b2_kappa_poly S κ hκC hκt Q
  have hβK_norm1 : ‖βK‖ = 1 := by
    have hdisc_eq := l2b2_discNorm_one_poly_eq_one βM (R := Rfun ℓ) hβdegR hβcoeff hβ0
    have hβrestr : (βM : PowerSeries M) ∈ PowerSeries.IsRestricted.subring (R := M) 1 := by
      change PowerSeries.IsRestricted (1 : ℝ) (βM : PowerSeries M)
      exact (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1
        (isDisc_poly βM hb0)).1
    have helem_eq : (⟨(βM : PowerSeries M), hβrestr⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) = toR βM := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) βM).symm
    dsimp only [βK]
    rw [← helem_eq, hκnorm]
    change discNorm 1 (βM : PowerSeries M) = 1
    exact hdisc_eq
  have hβK_ne : βK ≠ 0 := by
    intro h0
    have : ‖βK‖ = 0 := by rw [h0, norm_zero]
    linarith
  let eβ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    ⟨(βM : PowerSeries M), by
      change PowerSeries.IsRestricted (1 : ℝ) (βM : PowerSeries M)
      exact (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1
        (isDisc_poly βM hb0)).1⟩
  let eγ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    ⟨γM, (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hγdisc).1⟩
  let eA : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun k =>
    ⟨((AM k : Polynomial M) : PowerSeries M), by
      change PowerSeries.IsRestricted (1 : ℝ) ((AM k : Polynomial M) : PowerSeries M)
      exact isDisc_poly (AM k) zero_lt_one⟩
  let eG : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun k => ⟨G k, hG1 k⟩
  have hκeβ : κ eβ = βK := by
    have h : eβ = toR βM := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) βM).symm
    rw [h]
  have hκeγ_mul : βK * κ eγ = 1 := by
    have hsub : eβ * eγ = 1 := by
      apply Subtype.ext
      change (βM : PowerSeries M) * γM = 1
      exact hβγ
    have h1 : κ (eβ * eγ) = κ 1 := by rw [hsub]
    rw [RingHom.map_mul κ eβ eγ, hκeβ] at h1
    simpa using h1
  have hκeA : ∀ k, κ (eA k) = AK k := by
    intro k
    have h : eA k = toR (AM k) := by
      apply Subtype.ext
      exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) (AM k)).symm
    rw [h]
  have hκeG : ∀ k, κ (eG k) = Gk k := by intro k; rw [hGk_eq k]
  have hprod1 : ∀ k, IsDisc 1 ((βM : PowerSeries M) *
      (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := by
    intro k
    have hAγ1 : IsDisc 1 (((AM k : Polynomial M) : PowerSeries M) * γM) :=
      (isDisc_poly (AM k) zero_lt_one).mul (isDisc_mono (M := M) (ρ := b) (ρ' := 1)
        zero_lt_one hb1 hγdisc).1
    exact (isDisc_poly βM zero_lt_one).mul (hAγ1.sub (hG1 k))
  have hκ_prod : ∀ k, κ ⟨(βM : PowerSeries M) *
      (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩ =
      AK k - βK * Gk k := by
    intro k
    let eD : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
      ⟨(βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩
    have hsub : eD = eβ * (eA k * eγ - eG k) := by
      apply Subtype.ext
      change (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k) =
        (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k)
      rfl
    have h1 : κ eD = κ eβ * (κ (eA k) * κ eγ - κ (eG k)) := by
      rw [hsub, RingHom.map_mul κ eβ _, RingHom.map_sub κ _ (eG k),
        RingHom.map_mul κ (eA k) eγ]
    rw [h1, hκeβ, hκeA k, hκeG k, mul_sub, ← mul_assoc, mul_comm βK (AK k), mul_assoc,
      hκeγ_mul, mul_one]
  have hδK0l : 0 ≤ δK ℓ := hδK0 ℓ
  have hδK_le_RbK : δK ℓ ≤ RbK ℓ := by
    dsimp only [RbK]
    exact ((le_max_right xsup _).trans (le_max_right C₀ _)).trans (le_max_right 1 _)
  have hC0RbK : C₀ ≤ RbK ℓ := by
    dsimp only [RbK]
    exact (le_max_left C₀ _).trans (le_max_right 1 _)
  have hxsupRbK : xsup ≤ RbK ℓ := by
    dsimp only [RbK]
    exact ((le_max_left xsup _).trans (le_max_right C₀ _)).trans (le_max_right 1 _)
  have hRbK1l : 1 ≤ RbK ℓ := hRbK1 ℓ
  have hGk_C0 : ∀ k, ‖Gk k‖ ≤ C₀ := by
    intro k
    rw [hGk_eq k, hκnorm]
    change discNorm 1 (G k) ≤ C₀
    have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc k).1
    exact hmono.2.trans (hGdisc k).2
  have hYdiff : ∀ k, ‖Gk k - yK k‖ ≤ δK ℓ := by
    intro k
    have hprodDdisc_b : IsDisc b ((βM : PowerSeries M) *
        (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) :=
      hβdisc_b.mul (hdiffdisc k)
    have hnorm_prod : ‖κ ⟨(βM : PowerSeries M) *
        (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩‖ ≤ δK ℓ := by
      rw [hκnorm]
      have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hprodDdisc_b
      calc discNorm 1 ((βM : PowerSeries M) *
            (((AM k : Polynomial M) : PowerSeries M) * γM - G k))
          ≤ discNorm b ((βM : PowerSeries M) *
            (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := hmono.2
        _ = discNorm b (βM : PowerSeries M) *
              discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM - G k) :=
            discNorm_mul hb0 hβdisc_b (hdiffdisc k)
        _ ≤ b ^ Rfun ℓ * δapprox ℓ :=
            mul_le_mul hβdisc_le (happrox k) (l2b2_discNorm_nonneg _ b)
              (pow_nonneg hb0.le (Rfun ℓ))
        _ = δK ℓ := rfl
    have hmulnorm : ‖Gk k - yK k‖ = ‖βK * (Gk k - yK k)‖ := by
      rw [norm_mul, hβK_norm1, one_mul]
    have hyK : βK * yK k = AK k := by
      dsimp only [yK]
      field_simp [hβK_ne]
    have hmul_eq : βK * (Gk k - yK k) =
        -κ ⟨(βM : PowerSeries M) *
          (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩ := by
      rw [mul_sub, hyK, hκ_prod k]
      ring
    rw [hmulnorm, hmul_eq, norm_neg]
    exact hnorm_prod
  have hY_norm : ∀ k, ‖yK k‖ ≤ RbK ℓ := by
    intro k
    have hsub : yK k = Gk k + (-(Gk k - yK k)) := by ring
    rw [hsub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (hGk_C0 k).trans hC0RbK
    · rw [norm_neg]
      exact (hYdiff k).trans hδK_le_RbK
  have hpt0_norm : ∀ i : Fin S.NN, ‖pt0 i‖ ≤ RbK ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖pt0 (S.ix j)‖ ≤ RbK ℓ
        rw [show pt0 (S.ix j) = gaussC M (S.h + 1) (xM j) by
          simp [pt0, frobPointK, FrobSystem.ix, xM]]
        rw [norm_gaussC]
        exact (hxsup_bound j).trans hxsupRbK
      · change ‖pt0 (S.itz t)‖ ≤ RbK ℓ
        rw [show pt0 (S.itz t) = gaussVar M (S.h + 1) t by
          simp [pt0, frobPointK, FrobSystem.itz]]
        rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRbK1l
    · change ‖pt0 (S.iY k)‖ ≤ RbK ℓ
      rw [show pt0 (S.iY k) = Gk k by simp [pt0, frobPointK, FrobSystem.iY]]
      exact (hGk_C0 k).trans hC0RbK
  have hvK_norm : ∀ i : Fin S.NN, ‖vK i‖ ≤ RbK ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖vK (S.ix j)‖ ≤ RbK ℓ
        rw [show vK (S.ix j) = gaussC M (S.h + 1) (xM j) by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.ix j) =
            gaussC M (S.h + 1) (xM j)
          exact l2b2_pt_ix _ _ _ j]
        rw [norm_gaussC]
        exact (hxsup_bound j).trans hxsupRbK
      · change ‖vK (S.itz t)‖ ≤ RbK ℓ
        rw [show vK (S.itz t) = gaussVar M (S.h + 1) t by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.itz t) =
            gaussVar M (S.h + 1) t
          exact l2b2_pt_itz _ _ _ t]
        rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRbK1l
    · change ‖vK (S.iY k)‖ ≤ RbK ℓ
      rw [show vK (S.iY k) = yK k by
        change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
          (fun j => gaussVar M (S.h + 1) j) yK (S.iY k) = yK k
        exact l2b2_pt_iY _ _ _ k]
      exact hY_norm k
  have hpt_diff : ∀ i : Fin S.NN, ‖pt0 i - vK i‖ ≤ δK ℓ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖pt0 (S.ix j) - vK (S.ix j)‖ ≤ δK ℓ
        have hp : pt0 (S.ix j) = gaussC M (S.h + 1) (xM j) := by
          simp [pt0, frobPointK, FrobSystem.ix, xM]
        have hv : vK (S.ix j) = gaussC M (S.h + 1) (xM j) := by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.ix j) =
            gaussC M (S.h + 1) (xM j)
          exact l2b2_pt_ix _ _ _ j
        rw [hp, hv, sub_self, norm_zero]
        exact hδK0l
      · change ‖pt0 (S.itz t) - vK (S.itz t)‖ ≤ δK ℓ
        have hp : pt0 (S.itz t) = gaussVar M (S.h + 1) t := by
          simp [pt0, frobPointK, FrobSystem.itz]
        have hv : vK (S.itz t) = gaussVar M (S.h + 1) t := by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.itz t) =
            gaussVar M (S.h + 1) t
          exact l2b2_pt_itz _ _ _ t
        rw [hp, hv, sub_self, norm_zero]
        exact hδK0l
    · change ‖pt0 (S.iY k) - vK (S.iY k)‖ ≤ δK ℓ
      have hp : pt0 (S.iY k) = Gk k := by simp [pt0, frobPointK, FrobSystem.iY]
      have hv : vK (S.iY k) = yK k := by
        change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
          (fun j => gaussVar M (S.h + 1) j) yK (S.iY k) = yK k
        exact l2b2_pt_iY _ _ _ k
      rw [hp, hv]
      exact hYdiff k
  have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
    intro c
    have h1 : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1, norm_gaussC]
    exact hF_M c
  have hβK_gauss : gaussPoly M (S.h + 1) (l2b2_polyToMv S βM) = βK := by
    rw [← hκpoly βM]
  have hβK_gauss_ne : gaussPoly M (S.h + 1) (l2b2_polyToMv S βM) ≠ 0 := by
    rw [hβK_gauss]; exact hβK_ne
  have hK_lip := norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1)) hF_K P pt0 vK
    (Rb := RbK ℓ) (δ := δK ℓ) hRbK1l hδK0l hpt0_norm hvK_norm hpt_diff (d := Ha ℓ) hPdeg
  have hQ_gauss0 := l2b2_gaussPoly_clearedPoly S P xM AM βM (Ha ℓ) hNcleared
    κ hκC hκt hβK_gauss_ne
  have hQ_gauss : gaussPoly M (S.h + 1) Qpoly =
      βK ^ (Ha ℓ) * MvPolynomial.aeval (R := 𝔽) vK P := by
    rw [hQmap]
    rw [hβK_gauss] at hQ_gauss0
    simpa [vK, βK, AK, yK, toR, xM] using hQ_gauss0
  have hQgnorm : ‖gaussPoly M (S.h + 1) Qpoly‖ =
      ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by
    rw [hQ_gauss, norm_mul, norm_pow, hβK_norm1, one_pow, one_mul]
  have hgnormQ : ‖gaussPoly M (S.h + 1) Qpoly‖ = gaussNormMv Rpoly := by
    rw [norm_gaussPoly]
    have hmapnorm : gaussNormMv Qpoly = gaussNormMv Rpoly := by
      dsimp only [Qpoly]
      exact l3c_gaussNormMv_map_eq amb.ι.toRingHom (l3c_injective_amb amb) amb.isometry Rpoly
    exact hmapnorm
  have hgauss_le_root2 : gaussNormMv Rpoly ≤
      (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) + RbM ℓ ^ Ha ℓ * δapprox ℓ := by
    refine hgauss_le_eval.trans ?_
    have htri : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤
        ‖MvPolynomial.aeval (R := 𝔽) vG P‖ +
          ‖MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P‖ := by
      have hsplit : MvPolynomial.aeval (R := 𝔽) vR P =
          MvPolynomial.aeval (R := 𝔽) vG P +
            (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P) := by ring
      have hstep := norm_add_le (MvPolynomial.aeval (R := 𝔽) vG P)
        (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P)
      exact (le_of_eq (congrArg (fun x => ‖x‖) hsplit)).trans hstep
    exact htri.trans (add_le_add hroot_bound hlip)
  have hpt0_le : ‖MvPolynomial.aeval (R := 𝔽) pt0 P‖ ≤ ηfun ℓ := by
    have hvK_le : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ ≤
        (εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) + RbM ℓ ^ Ha ℓ * δapprox ℓ := by
      rw [← hQgnorm, hgnormQ]
      exact hgauss_le_root2
    have hsplit : MvPolynomial.aeval (R := 𝔽) pt0 P =
        MvPolynomial.aeval (R := 𝔽) vK P +
          (MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P) := by ring
    have htri : ‖MvPolynomial.aeval (R := 𝔽) pt0 P‖ ≤
        ‖MvPolynomial.aeval (R := 𝔽) vK P‖ +
          ‖MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P‖ := by
      have hstep := norm_add_le (MvPolynomial.aeval (R := 𝔽) vK P)
        (MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P)
      exact (le_of_eq (congrArg (fun x => ‖x‖) hsplit)).trans hstep
    have hδeq : RbK ℓ ^ Ha ℓ * δK ℓ =
        (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ := by
      dsimp only [δK]; ring
    have hsum : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ +
        ‖MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P‖ ≤
        ((εfun ℓ) ^ ((B ℓ : ℝ)⁻¹) + RbM ℓ ^ Ha ℓ * δapprox ℓ) +
          (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ := by
      have h1 := hvK_le
      have h2 := hK_lip
      have h3 : RbK ℓ ^ Ha ℓ * δK ℓ = (RbK ℓ ^ Ha ℓ * b ^ Rfun ℓ) * δapprox ℓ := hδeq
      linarith [h1, h2, h3]
    refine htri.trans ?_
    simpa [ηfun] using hsum
  by_contra hnotW
  have hlow := hlargeWℓ P hPdeg hnotW
  have hlt := hηsmallℓ
  have hle := hpt0_le
  linarith

/-- L3 (c), paper proof of Proposition `prop:dimension`(c): polynomials of degree `≤ ℓ^a` whose
orbit substitution lies in `I(V ℓ)` lie in `I(W ℓ)`. The explicit definition below exposes the
degree bound `N ℓ, |𝔽|^{N ℓ} ≤ ℓ^{a+4}` from `l3_choose_N` for use in `dimension_d`. -/
theorem dimension_c (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) (a : ℕ) (ha : 1 ≤ a) :
    ∃ N : ℕ → ℕ, PolyBounded 𝒰 N ∧ PolyBounded 𝒰 (fun ℓ => Fintype.card 𝔽 ^ N ℓ) ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ P : MvPolynomial (Fin S.NN) 𝔽, P.totalDegree ≤ ℓ ^ a →
        aeval (S.orbitPoly (N ℓ)) P ∈ vanishingIdeal 𝔽 (V ℓ) → P ∈ vanishingIdeal 𝔽 (W ℓ) := by
  obtain ⟨N, hN, hB, hspec, -⟩ := dimension_c_explicit H a ha
  exact ⟨N, hN, hB, hspec⟩

/-- Helper: evaluating a polynomial after the `N`-th orbit substitution is evaluation at
`Φ^N (S x)`. -/
private lemma aeval_orbitPoly_iterate (S : FrobSystem 𝔽) {R : Type*} [CommRing R] [Algebra 𝔽 R]
    (N : ℕ) (x : Fin S.m → R) (P : MvPolynomial (Fin S.NN) 𝔽) :
    MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N) P) =
      MvPolynomial.aeval (R := 𝔽) (S.Phi^[N] (S.Sect x)) P := by
  classical
  have hcompN : ∀ (N : ℕ) (f : MvPolynomial (Fin S.NN) 𝔽),
      MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N) f) =
        MvPolynomial.aeval (R := 𝔽)
          (fun i => MvPolynomial.aeval (R := 𝔽) x (S.orbitPoly N i)) f := by
    intro N f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]
  have hfun : (fun i => MvPolynomial.aeval (R := 𝔽) x (S.orbitPoly N i)) =
      S.Phi^[N] (S.Sect x) := by
    induction N with
    | zero =>
        funext i
        rfl
    | succ N ih =>
        funext i
        change MvPolynomial.aeval (R := 𝔽) x
          (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N) (S.PhiPoly i)) = _
        rw [hcompN N (S.PhiPoly i), ih, Function.iterate_succ_apply']
        rfl
  rw [hcompN N P, hfun]

set_option maxHeartbeats 2000000 in
/-- Local criterion for the fixed-`ℓ` containment `I_𝔽(W ℓ) ⊆ ker(aeval 𝔞)`: for a fixed
polynomial `P` vanishing on `W ℓ`, the L3 approximants at level `j` (with `j → ∞`) and the
interpolation inequality at a large `Q^{N_j}`-th root of the marking give
`‖P(𝔞)‖ ≤ C_j b^{-λ^j} → 0`. The algebraic input is that the orbit points `Φ^N(S(η))` lie in
`W ℓ`, which holds whenever `η ∈ V ℓ` and `S(V ℓ) ⊆ W ℓ`, `Φ(W ℓ) ⊆ W ℓ`. -/
theorem aeval_frobPointK_eq_zero_of_mem_vanishingIdeal
    (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W)
    (P : MvPolynomial (Fin S.NN) 𝔽) {ℓ : ℕ}
    (hηV : (fun j => amb.ι (η j)) ∈ V ℓ)
    (hS : ∀ x ∈ V ℓ, S.Sect x ∈ W ℓ)
    (hPhi : ∀ w ∈ W ℓ, S.Phi w ∈ W ℓ)
    (hP : P ∈ vanishingIdeal 𝔽 (W ℓ)) :
    MvPolynomial.aeval (R := 𝔽) (frobPointK S amb η Gk) P = 0 := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) := isUltrametricDist_gaussCompletion
  haveI : Finite 𝔽 := Finite.of_fintype 𝔽
  haveI : PerfectField 𝔽 := PerfectField.ofFinite
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Fintype.card 𝔽 = p ^ s := by simpa [s] using hqcard
  have hp2 : 2 ≤ p := hp.two_le
  haveI : CharP L p := by
    have hinj : Function.Injective (algebraMap 𝔽 L) := RingHom.injective _
    exact charP_of_injective_algebraMap hinj p
  obtain ⟨eL, lL, heL, ⟨kL, hlLpow⟩, hinterp⟩ := Gf.interpolation p
  let hInterp := hinterp M amb.ι.toRingHom amb.isometry
  have hlL : 1 ≤ lL := by
    rw [hlLpow]
    exact Nat.one_le_pow kL p (by omega)
  obtain ⟨lam, cA, hlam, hcA, hL3⟩ := H.adm.L3
  let Cnat : ℕ := Nat.ceil cA
  have hcA_leC : cA ≤ (Cnat : ℝ) := Nat.le_ceil cA
  have hCnat1 : 1 ≤ Cnat := by
    have h : (1 : ℝ) ≤ (Cnat : ℝ) := hcA.trans hcA_leC
    exact_mod_cast h
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  obtain ⟨ρ₀, C₀, Gx, ϖ₀, hρ₀, hρle, hϖ₀, hC₀, hGxη, hGxDisc, hGxLip, hGxDiff,
    hGxInv, hGxTate⟩ := H.adm.L2
  have hηball : (fun j => amb.ι (η j)) ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨fun i => congrArg amb.ι (H.pt.marking i), fun j => ?_⟩
    simp [hρ₀.le]
  have hGdisc : ∀ k, IsDisc b (G k) ∧ discNorm b (G k) ≤ C₀ := by
    intro k
    have h := hGxDisc (fun j => amb.ι (η j)) hηball k
    have hGx_eq : Gx (fun j => amb.ι (η j)) = G := hGxη
    rw [hGx_eq] at h
    simpa [b] using h
  obtain ⟨κ, hκC, hκt, hκnorm, hκG⟩ := H.Gk_spec
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1 : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1, amb.isometry, Gf.norm_const c hc]
  let xM : Fin S.m → M := fun i => amb.ι (η i)
  have hxM_mem : xM ∈ V ℓ := hηV
  let xsup : ℝ := ∑ i : Fin S.m, ‖xM i‖
  have hxsup0 : 0 ≤ xsup := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hxsup_bound : ∀ i : Fin S.m, ‖xM i‖ ≤ xsup := by
    intro i
    dsimp only [xsup]
    exact Finset.single_le_sum (f := fun j : Fin S.m => ‖xM j‖)
      (fun j _ => norm_nonneg (xM j)) (Finset.mem_univ i)
  have hM0_ex : ∃ M0 : ℕ, max 2 (max C₀ (max xsup 1)) ≤ b ^ M0 := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hb
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (htend.eventually_ge_atTop (max 2 (max C₀ (max xsup 1))))
    exact ⟨k0, hk0 k0 le_rfl⟩
  obtain ⟨M0, hM0⟩ := hM0_ex
  have hM0_ge1 : 1 ≤ M0 := by
    by_contra h
    have h0 : M0 = 0 := by omega
    subst M0
    have h2 : (2 : ℝ) ≤ 1 := by
      calc (2 : ℝ) ≤ max 2 (max C₀ (max xsup 1)) := le_max_left _ _
        _ ≤ b ^ 0 := hM0
        _ = 1 := pow_zero b
    norm_num at h2
  have hM0_two : (2 : ℝ) ≤ b ^ M0 := le_trans (le_max_left _ _) hM0
  have hM0_C0 : C₀ ≤ b ^ M0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM0)
  have hM0_xsup : xsup ≤ b ^ M0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hM0))
  have hM0_one : (1 : ℝ) ≤ b ^ M0 := by linarith
  have hM0_b : b ≤ b ^ M0 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ M0 := pow_le_pow_right₀ hb1 hM0_ge1
  have hC0_add : C₀ + 1 ≤ b ^ (2 * M0) := by
    have h1 : C₀ + 1 ≤ b ^ M0 + b ^ M0 := add_le_add hM0_C0 hM0_one
    have h2 : b ^ M0 + b ^ M0 ≤ b ^ M0 * b ^ M0 := by
      have hpos : 0 ≤ b ^ M0 := pow_nonneg hb0.le _
      nlinarith
    calc C₀ + 1 ≤ b ^ M0 * b ^ M0 := h1.trans h2
      _ = b ^ (M0 + M0) := by rw [← pow_add]
      _ = b ^ (2 * M0) := by congr 1; omega
  let δ : ℕ → ℝ := fun j => b ^ (-(lam ^ (j : ℕ)))
  let Rf : ℕ → ℕ := fun j => Cnat * (j + 1)
  let RbKf : ℕ → ℝ := fun j => max 1 (max C₀ (max xsup (b ^ Rf j * δ j)))
  let RbMf : ℕ → ℝ := fun j => max 1 (max b (max C₀ (max xsup (b ^ Rf j * (C₀ + δ j)))))
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => Real.rpow_nonneg hb0.le _
  have hδle1 : ∀ j, δ j ≤ 1 := by
    intro j
    dsimp only [δ]
    have hle : -(lam ^ (j : ℕ)) ≤ 0 := neg_nonpos.mpr (pow_nonneg (by linarith) _)
    have hpow := Real.rpow_le_rpow_of_exponent_le hb.le hle
    simpa using hpow
  have hRbK_le : ∀ j, RbKf j ≤ b ^ (Rf j + 2 * M0) := by
    intro j
    have hpow1 : (1 : ℝ) ≤ b ^ (Rf j + 2 * M0) := one_le_pow₀ hb1
    have hm0 : M0 ≤ Rf j + 2 * M0 := by omega
    have hRpow : b ^ Rf j ≤ b ^ (Rf j + 2 * M0) :=
      pow_le_pow_right₀ hb1 (by omega)
    have hδK_le : b ^ Rf j * δ j ≤ b ^ Rf j := by
      have h := mul_le_mul_of_nonneg_left (hδle1 j) (pow_nonneg hb0.le (Rf j))
      simpa using h
    dsimp only [RbKf]
    refine max_le hpow1 (max_le ?_ (max_le ?_ ?_))
    · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hδK_le.trans hRpow
  have hRbM_le : ∀ j, RbMf j ≤ b ^ (Rf j + 2 * M0) := by
    intro j
    have hpow1 : (1 : ℝ) ≤ b ^ (Rf j + 2 * M0) := one_le_pow₀ hb1
    have hm0 : M0 ≤ Rf j + 2 * M0 := by omega
    have hRθ_le : b ^ Rf j * (C₀ + δ j) ≤ b ^ (Rf j + 2 * M0) := by
      have hδC : C₀ + δ j ≤ C₀ + 1 := by linarith [hδle1 j]
      have hmul := mul_le_mul_of_nonneg_left hC0_add (pow_nonneg hb0.le (Rf j))
      calc b ^ Rf j * (C₀ + δ j) ≤ b ^ Rf j * (C₀ + 1) :=
            mul_le_mul_of_nonneg_left hδC (pow_nonneg hb0.le _)
        _ ≤ b ^ Rf j * b ^ (2 * M0) := hmul
        _ = b ^ (Rf j + 2 * M0) := by rw [← pow_add]
    dsimp only [RbMf]
    refine max_le hpow1 (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · exact hM0_b.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_C0.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hM0_xsup.trans (pow_le_pow_right₀ hb1 hm0)
    · exact hRθ_le
  have hRbK1 : ∀ j, 1 ≤ RbKf j := fun j => le_max_left 1 _
  have hRbM1 : ∀ j, 1 ≤ RbMf j := fun j => le_max_left 1 _
  have hcore : ∀ j : ℕ,
      ‖MvPolynomial.aeval (R := 𝔽) (frobPointK S amb η Gk) P‖ ≤
        RbMf j ^ P.totalDegree * δ j + (RbKf j ^ P.totalDegree * b ^ Rf j) * δ j := by
    intro j
    -- unpack the L3 approximants at level j
    obtain ⟨Aj, βj, γj, hAjdeg, hβjdeg, hβsup, hβevalL, hβγL, happroxL⟩ := hL3 j
    let δa : ℝ := δ j
    let Rfun : ℕ := Rf j
    let Ha : ℕ := P.totalDegree
    let δK : ℝ := b ^ Rfun * δa
    let Rθb : ℝ := b ^ Rfun * (C₀ + δa)
    let RbK : ℝ := RbKf j
    let RbM : ℝ := RbMf j
    have hRbK_eq : RbK = max 1 (max C₀ (max xsup δK)) := by
      dsimp only [RbK, RbKf, δK, δa, Rfun]
    have hRbM_eq : RbM = max 1 (max b (max C₀ (max xsup Rθb))) := by
      dsimp only [RbM, RbMf, Rθb, δa, Rfun]
    have hRbK1l : 1 ≤ RbK := hRbK1 j
    have hRbM1l : 1 ≤ RbM := hRbM1 j
    have hδ0l : 0 ≤ δa := hδ0 j
    have hδle1l : δa ≤ 1 := hδle1 j
    have hRbK_lej : RbK ≤ b ^ (Rfun + 2 * M0) := by
      rw [hRbK_eq]; exact hRbK_le j
    have hRbM_lej : RbM ≤ b ^ (Rfun + 2 * M0) := by
      rw [hRbM_eq]; exact hRbM_le j
    let AM : Fin S.D → Polynomial M := fun k => (Aj k).map amb.ι.toRingHom
    let βM : Polynomial M := βj.map amb.ι.toRingHom
    let γM : PowerSeries M := γj
    have hRle : cA * ((j : ℝ) + 1) ≤ (Cnat : ℝ) * ((j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hcA_leC (by positivity)
    have hβdegR : βM.natDegree ≤ Rfun := by
      have hreal : (βj.natDegree : ℝ) ≤ (Rfun : ℝ) := by
        calc (βj.natDegree : ℝ) ≤ cA * ((j : ℝ) + 1) := hβjdeg
          _ ≤ (Cnat : ℝ) * ((j : ℝ) + 1) := hRle
          _ = (Rfun : ℝ) := by dsimp [Rfun, Rf]; push_cast; ring
      have hnat : βj.natDegree ≤ Rfun := by exact_mod_cast hreal
      exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := βj)).trans hnat
    have hAdegR : ∀ k, (AM k).natDegree ≤ Rfun := by
      intro k
      have hreal : ((Aj k).natDegree : ℝ) ≤ (Rfun : ℝ) := by
        calc ((Aj k).natDegree : ℝ) ≤ cA * ((j : ℝ) + 1) := hAjdeg k
          _ ≤ (Cnat : ℝ) * ((j : ℝ) + 1) := hRle
          _ = (Rfun : ℝ) := by dsimp [Rfun, Rf]; push_cast; ring
      have hnat : (Aj k).natDegree ≤ Rfun := by exact_mod_cast hreal
      exact (Polynomial.natDegree_map_le (f := amb.ι.toRingHom) (p := Aj k)).trans hnat
    have hβcoeffj : ∀ n, ‖βj.coeff n‖ ≤ 1 := by
      intro n
      by_cases hn : n ∈ βj.support
      · have hleNN : ‖βj.coeff n‖₊ ≤ βj.support.sup (fun m => ‖βj.coeff m‖₊) :=
          Finset.le_sup (f := fun m => ‖βj.coeff m‖₊) hn
        rw [hβsup] at hleNN
        exact_mod_cast hleNN
      · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]; norm_num
    have hβcoeff : ∀ n, ‖βM.coeff n‖ ≤ 1 := by
      intro n
      have hc : βM.coeff n = amb.ι (βj.coeff n) := by
        dsimp only [βM]; rw [Polynomial.coeff_map]
        rfl
      rw [hc, amb.isometry]
      exact hβcoeffj n
    have hβeval : ∀ τ : M, ‖τ‖ ≤ b → ‖βM.eval τ‖ = 1 := by
      intro τ hτ
      have h := hβevalL τ hτ
      simpa [βM] using h
    have hβ0 : ‖βM.coeff 0‖ = 1 := by
      have h := hβeval 0 (by rw [norm_zero]; exact hb0.le)
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact h
    have hβγ : (βM : PowerSeries M) * γM = 1 := by
      simpa [βM, γM] using hβγL
    have happrox : ∀ k, discNorm b
        (((AM k : Polynomial M) : PowerSeries M) * γM - G k) ≤ δa := by
      intro k
      have h := happroxL k
      simpa [b, AM, γM, δa, δ] using h
    let Rpoly : MvPolynomial (Fin (S.h + 1)) L :=
      l3c_clearedPoly S P η Aj βj Ha
    let Qpoly : MvPolynomial (Fin (S.h + 1)) M :=
      MvPolynomial.map amb.ι.toRingHom Rpoly
    have hQmap : Qpoly = l2b2_clearedPoly S P xM AM βM Ha := by
      dsimp only [Qpoly, Rpoly, xM, AM, βM]
      exact l3c_map_eq S amb η P Aj βj Ha
    have hNcleared : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ Ha := fun μ hμ =>
      l3c_degZ_le_totalDegree S hμ
    let Dtot : ℕ := Ha * (1 + Rfun)
    have hRtotal : Rpoly.totalDegree ≤ Dtot := by
      have h := l3c_clearedPoly_totalDegree_le S amb η P Aj βj Ha Rfun hNcleared
        (by simpa [βM] using hβdegR) (fun k => by simpa [AM] using hAdegR k)
      have h1 : P.totalDegree + Ha * Rfun ≤ Ha + Ha * Rfun := by
        dsimp only [Ha]; omega
      have h2 : Ha + Ha * Rfun = Dtot := by dsimp only [Dtot]; ring
      exact h.trans (h1.trans (le_of_eq h2))
    have hcoordDeg : ∀ μ ∈ Rpoly.support, μ 0 ≤ Dtot ∧ ∀ j : Fin S.h, μ j.succ ≤ Dtot := by
      intro μ hμ
      have hle : ∀ i : Fin (S.h + 1), μ i ≤ Rpoly.totalDegree := by
        intro i
        have hsingle : μ i ≤ ∑ j : Fin (S.h + 1), μ j := by
          simpa using Finset.single_le_sum (f := fun j : Fin (S.h + 1) => μ j)
            (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
        have hsum : (∑ j : Fin (S.h + 1), μ j) = μ.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype]
          intro j; rfl
        exact hsingle.trans (hsum.trans_le (MvPolynomial.le_totalDegree hμ))
      exact ⟨(hle 0).trans hRtotal, fun j => (hle j.succ).trans hRtotal⟩
    -- a power of `|𝔽|` large enough for the interpolation at level j
    let N0 : ℕ := eL * Dtot + lL * (Dtot + 1) + 1
    let B : ℕ := Fintype.card 𝔽 ^ N0
    have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
    have hBpos : 0 < B := pow_pos (by omega) N0
    have hMlt : eL * Dtot + lL * (Dtot + 1) < B := by
      have h := l3_qpow_ge_add_one hq2 N0
      have h' : N0 + 1 ≤ B := by simpa [B] using h
      dsimp only [N0] at h' ⊢
      omega
    have hDlt : eL * Dtot < B := by omega
    have hDle : lL * (Dtot + 1) ≤ B := by omega
    have hBpow : ∃ k, B = p ^ k := by
      refine ⟨s * N0, ?_⟩
      dsimp only [B]
      rw [hqcard', ← pow_mul]
    have hBNpow : B = p ^ (s * N0) := by
      dsimp only [B]
      rw [hqcard', ← pow_mul]
    -- roots of the marking and orbit identity
    have hrootEx : ∀ i : Fin (S.h + 1), ∃ r : M, r ^ B = amb.ι (Gf.marking i) :=
      fun i => IsAlgClosed.exists_pow_nat_eq _ hBpos
    let δB : Fin (S.h + 1) → M := fun i => Classical.choose (hrootEx i)
    have hδBroot : ∀ i, δB i ^ B = amb.ι (Gf.marking i) :=
      fun i => Classical.choose_spec (hrootEx i)
    have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hBpos)
    have hδBn : ∀ i, ‖δB i‖ ≤ b := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · have hroot0 := hδBroot 0
        have hmark0 : Gf.marking 0 = Gf.θ := by simp [GaussField.marking]
        have hpow : ‖δB 0‖ ^ B = b := by
          rw [← norm_pow, hroot0, hmark0, amb.isometry]
        by_cases hle : ‖δB 0‖ ≤ 1
        · exact hle.trans (le_of_lt hb)
        · push_neg at hle
          have hlepow : ‖δB 0‖ ≤ ‖δB 0‖ ^ B := by
            calc ‖δB 0‖ = ‖δB 0‖ ^ 1 := (pow_one _).symm
              _ ≤ ‖δB 0‖ ^ B := pow_le_pow_right₀ (le_of_lt hle) hB1
          rw [hpow] at hlepow
          exact hlepow
      · have hroot := hδBroot k.succ
        have hmark : Gf.marking k.succ = Gf.ζ k := by simp [GaussField.marking]
        have hnormpow : ‖δB k.succ‖ ^ B = 1 := by
          rw [← norm_pow, hroot, hmark]
          exact (amb.isometry (Gf.ζ k)).trans (Gf.norm_zeta k)
        have hBne : B ≠ 0 := Nat.ne_of_gt hBpos
        have hnorm1 : ‖δB k.succ‖ = 1 :=
          (pow_eq_one_iff_of_nonneg (norm_nonneg _) hBne).mp hnormpow
        rw [hnorm1]
        exact le_of_lt hb
    have hθNroot : (δB 0) ^ (Fintype.card 𝔽 ^ N0) = amb.ι Gf.θ := by
      simpa [B, GaussField.marking] using hδBroot 0
    have horbit := orbit_identity S Gf amb η G H.pt N0 (δB 0) hθNroot
    let yG : Fin S.D → M := fun k => psEval (G k) (δB 0)
    let vG : Fin S.NN → M := l2b2_pt xM δB yG
    -- the orbit at `N0` evaluates `P` to zero, hence `P(vG) = 0`
    let Qx : MvPolynomial (Fin S.m) 𝔽 := MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N0) P
    have hQx_zero : MvPolynomial.aeval (R := 𝔽) xM Qx = 0 := by
      dsimp only [Qx]
      rw [aeval_orbitPoly_iterate S N0 xM P]
      have h0 : S.Sect xM ∈ W ℓ := hS xM hxM_mem
      have hmem : S.Phi^[N0] (S.Sect xM) ∈ W ℓ := by
        induction N0 with
        | zero => simpa using h0
        | succ N0 ih =>
            rw [Function.iterate_succ_apply']
            exact hPhi _ ih
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hP) _ hmem
    haveI hCharM : CharP M p := by
      have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
      exact charP_of_injective_algebraMap hinj p
    have hfixBN : ∀ c : 𝔽, (algebraMap 𝔽 M c) ^ (p ^ (s * N0)) = algebraMap 𝔽 M c := by
      intro c
      have h : (algebraMap 𝔽 M c) ^ (Fintype.card 𝔽 ^ N0) = algebraMap 𝔽 M c := by
        rw [← map_pow]
        exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card_pow N0 c)
      have hcardp : Fintype.card 𝔽 ^ N0 = p ^ (s * N0) := by
        simpa [B] using hBNpow
      rw [← hcardp]
      exact h
    have hcomp1 : (MvPolynomial.aeval (R := 𝔽) xM).toRingHom.comp
        (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N0)).toRingHom =
        (MvPolynomial.aeval (R := 𝔽) (fun i => MvPolynomial.aeval (R := 𝔽) xM
          (S.orbitPoly N0 i))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have hx_orbit : ∀ i, MvPolynomial.aeval (R := 𝔽) xM (S.orbitPoly N0 i) =
        amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i)) := by
      intro i
      have hcomp : amb.ι.toRingHom.comp (MvPolynomial.aeval (R := 𝔽) η).toRingHom =
          (MvPolynomial.aeval (R := 𝔽) xM).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [amb.ι.commutes]
        · intro j; simp [xM]
      exact (DFunLike.congr_fun hcomp (S.orbitPoly N0 i)).symm
    have hQx_eq : MvPolynomial.aeval (R := 𝔽) xM Qx =
        MvPolynomial.aeval (R := 𝔽)
          (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i))) P := by
      dsimp only [Qx]
      have h1 : MvPolynomial.aeval (R := 𝔽) xM
          (MvPolynomial.aeval (R := 𝔽) (S.orbitPoly N0) P) =
          MvPolynomial.aeval (R := 𝔽) (fun i => MvPolynomial.aeval (R := 𝔽) xM
            (S.orbitPoly N0 i)) P := by
        simpa using DFunLike.congr_fun hcomp1 P
      rw [h1]
      rw [show (fun i => MvPolynomial.aeval (R := 𝔽) xM (S.orbitPoly N0 i)) =
          (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i))) from
        funext fun i => hx_orbit i]
    have hcoord : ∀ i, vG i ^ (p ^ (s * N0)) =
        amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i)) := by
      intro i
      have hpowcoord : vG i ^ B =
          amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i)) := by
        refine Fin.addCases (fun v => ?_) (fun k => ?_) i
        · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
          · change vG (S.ix j) ^ B = _
            rw [show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j]
            have hix := orbitPoly_ix S N0 j
            simp only [FrobSystem.ix] at hix
            rw [hix]
            rw [show (MvPolynomial.aeval (R := 𝔽) η
                (MvPolynomial.X j ^ Fintype.card 𝔽 ^ N0)) =
                (η j) ^ (Fintype.card 𝔽 ^ N0) by
              rw [map_pow, MvPolynomial.aeval_X]]
            simpa [xM, B] using (map_pow amb.ι (η j) (Fintype.card 𝔽 ^ N0)).symm
          · change vG (S.itz t) ^ B = _
            rw [show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t]
            rw [hδBroot t]
            exact (horbit.2.1 t).symm
        · change vG (S.iY k) ^ B = _
          rw [show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
          simpa [B, yG, FrobSystem.iY] using (horbit.2.2 k).symm
      simpa [hBNpow] using hpowcoord
    have hpow_eval : (MvPolynomial.aeval (R := 𝔽) vG P) ^ B =
        MvPolynomial.aeval (R := 𝔽) xM Qx := by
      rw [hBNpow, aeval_pow_char_mv P vG hfixBN]
      rw [show (fun i => vG i ^ (p ^ (s * N0))) =
          (fun i => amb.ι (MvPolynomial.aeval (R := 𝔽) η (S.orbitPoly N0 i))) from
        funext hcoord]
      exact hQx_eq.symm
    have hPvG0 : MvPolynomial.aeval (R := 𝔽) vG P = 0 := by
      have h := hpow_eval
      rw [hQx_zero] at h
      exact eq_zero_of_pow_eq_zero h
    -- the interpolated polynomial and its evaluations
    have hRint := hInterp Rpoly Dtot Dtot B hcoordDeg hBpow hDlt hDle δB hδBroot
    have hQeval : MvPolynomial.eval δB Qpoly =
        MvPolynomial.eval₂ amb.ι.toRingHom δB Rpoly := by
      dsimp only [Qpoly]
      simpa using (MvPolynomial.eval_map amb.ι.toRingHom δB Rpoly)
    have hβevalθ : ‖βM.eval (δB 0)‖ = 1 := hβeval (δB 0) (hδBn 0)
    have hβevalθ_ne : βM.eval (δB 0) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hβevalθ; norm_num at hβevalθ
    let yR : Fin S.D → M := fun k => (AM k).eval (δB 0) / βM.eval (δB 0)
    let vR : Fin S.NN → M := l2b2_pt xM δB yR
    have hQeval_formula : MvPolynomial.eval δB Qpoly =
        (βM.eval (δB 0)) ^ Ha * MvPolynomial.aeval (R := 𝔽) vR P := by
      rw [hQmap]
      have h := l2b2_eval_clearedPoly S P xM AM βM Ha hNcleared δB hβevalθ_ne
      simpa [vR, yR] using h
    have hgauss_le_eval : gaussNormMv Rpoly ≤ ‖MvPolynomial.aeval (R := 𝔽) vR P‖ := by
      refine hRint.1.trans ?_
      rw [← hQeval, hQeval_formula, norm_mul, norm_pow, hβevalθ, one_pow, one_mul]
    -- comparison of `vR` with `vG`
    have hθnorm : ‖δB 0‖ ≤ b := hδBn 0
    have hγdisc : IsDisc b γM := l2b2_isDisc_inv_poly hb0 βM hβeval γM hβγ
    have hβdisc_b : IsDisc b (βM : PowerSeries M) := isDisc_poly βM hb0
    have hβdisc_le : discNorm b (βM : PowerSeries M) ≤ b ^ Rfun := by
      have := l2b2_discNorm_poly_le (M := M) (b := b) hb1 βM (D := Rfun) hβdegR hβcoeff
      simpa using this
    have hAdisc : ∀ k, IsDisc b ((AM k : Polynomial M) : PowerSeries M) :=
      fun k => isDisc_poly (AM k) hb0
    have hAγdisc : ∀ k, IsDisc b (((AM k : Polynomial M) : PowerSeries M) * γM) :=
      fun k => (hAdisc k).mul hγdisc
    have hdiffdisc : ∀ k, IsDisc b (((AM k : Polynomial M) : PowerSeries M) * γM - G k) :=
      fun k => (hAγdisc k).sub (hGdisc k).1
    have hAγ_le : ∀ k, discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM) ≤
        C₀ + δa := by
      intro k
      have hsplit : ((AM k : Polynomial M) : PowerSeries M) * γM =
          G k + (((AM k : Polynomial M) : PowerSeries M) * γM - G k) := by ring
      rw [hsplit]
      have hle := discNorm_add_le hb0 (hGdisc k).1 (hdiffdisc k)
      have h1 := (hGdisc k).2
      have h2 := happrox k
      calc discNorm b (G k + (((AM k : Polynomial M) : PowerSeries M) * γM - G k))
          ≤ max (discNorm b (G k)) (discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := hle
        _ ≤ C₀ + δa := max_le (h1.trans (le_add_of_nonneg_right hδ0l))
            (h2.trans (le_add_of_nonneg_left (by linarith : (0 : ℝ) ≤ C₀)))
    have hAdisc_le : ∀ k, discNorm b ((AM k : Polynomial M) : PowerSeries M) ≤
        b ^ Rfun * (C₀ + δa) := by
      intro k
      have hmul : ((AM k : Polynomial M) : PowerSeries M) =
          (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM) := by
        calc ((AM k : Polynomial M) : PowerSeries M)
            = ((AM k : Polynomial M) : PowerSeries M) * 1 := (mul_one _).symm
          _ = ((AM k : Polynomial M) : PowerSeries M) * ((βM : PowerSeries M) * γM) := by rw [hβγ]
          _ = (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM) := by ring
      rw [hmul, discNorm_mul hb0 hβdisc_b (hAγdisc k)]
      have hy0 : 0 ≤ discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM) :=
        l2b2_discNorm_nonneg _ b
      have hbpow0 : 0 ≤ b ^ Rfun := pow_nonneg hb0.le _
      have := mul_le_mul hβdisc_le (hAγ_le k) hy0 hbpow0
      simpa using this
    have hγeval : psEval γM (δB 0) = (βM.eval (δB 0))⁻¹ := by
      have hmul_eval := psEval_mul_poly_aux (M := M) βM γM (δB 0) hb0 hγdisc hθnorm
      have h1 : βM.eval (δB 0) * psEval γM (δB 0) = 1 := by
        have hps1 : psEval (1 : PowerSeries M) (δB 0) = 1 := by
          rw [← Polynomial.coe_one]
          rw [psEval_poly_coe_aux]
          simp
        rw [← hmul_eval, hβγ]
        exact hps1
      refine mul_left_cancel₀ hβevalθ_ne ?_
      rw [h1, mul_inv_cancel₀ hβevalθ_ne]
    have hRθ_close : ∀ k, ‖yR k - psEval (G k) (δB 0)‖ ≤ δa := by
      intro k
      have hAγ_eval : psEval (((AM k : Polynomial M) : PowerSeries M) * γM) (δB 0) =
          (AM k).eval (δB 0) / βM.eval (δB 0) := by
        rw [psEval_mul_poly_aux (AM k) γM (δB 0) hb0 hγdisc hθnorm, hγeval, div_eq_mul_inv]
      have hdiff_eval : psEval (((AM k : Polynomial M) : PowerSeries M) * γM - G k) (δB 0) =
          psEval (((AM k : Polynomial M) : PowerSeries M) * γM) (δB 0) -
            psEval (G k) (δB 0) := by
        have hsum := psEval_add_aux (M := M)
          (f := (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) (g := G k) (δB 0) hb0
          (hdiffdisc k) (hGdisc k).1 hθnorm
        have hval : (((AM k : Polynomial M) : PowerSeries M) * γM - G k) + G k =
            (((AM k : Polynomial M) : PowerSeries M) * γM) := by ring
        rw [hval] at hsum
        rw [hsum]; ring
      dsimp only [yR]
      rw [← hAγ_eval, ← hdiff_eval]
      exact (summable_eval_of_isDisc hb0 (hdiffdisc k) hθnorm).2.trans (happrox k)
    have hRθ_norm : ∀ k, ‖yR k‖ ≤ Rθb := by
      intro k
      have hAval : ‖(AM k).eval (δB 0)‖ ≤ discNorm b ((AM k : Polynomial M) : PowerSeries M) := by
        rw [← psEval_poly_coe_aux (AM k) (δB 0)]
        exact (summable_eval_of_isDisc hb0 (hAdisc k) hθnorm).2
      dsimp only [yR]
      rw [norm_div, hβevalθ, div_one]
      exact hAval.trans (hAdisc_le k)
    have hRbM_ge1 : 1 ≤ RbM := hRbM1l
    have hbRbM : b ≤ RbM := by
      rw [hRbM_eq]; exact (le_max_left b _).trans (le_max_right 1 _)
    have hC0RbM : C₀ ≤ RbM := by
      rw [hRbM_eq]; exact ((le_max_left C₀ _).trans (le_max_right b _)).trans (le_max_right 1 _)
    have hxsupRbM : xsup ≤ RbM := by
      rw [hRbM_eq]
      exact (((le_max_left xsup _).trans (le_max_right C₀ _)).trans (le_max_right b _)).trans
        (le_max_right 1 _)
    have hRθbRbM : Rθb ≤ RbM := by
      rw [hRbM_eq]
      exact (((le_max_right xsup _).trans (le_max_right C₀ _)).trans (le_max_right b _)).trans
        (le_max_right 1 _)
    have hvR_norm : ∀ i : Fin S.NN, ‖vR i‖ ≤ RbM := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖vR (S.ix j)‖ ≤ RbM
          rw [show vR (S.ix j) = xM j from l2b2_pt_ix xM δB yR j]
          exact (hxsup_bound j).trans hxsupRbM
        · change ‖vR (S.itz t)‖ ≤ RbM
          rw [show vR (S.itz t) = δB t from l2b2_pt_itz xM δB yR t]
          exact (hδBn t).trans hbRbM
      · change ‖vR (S.iY k)‖ ≤ RbM
        rw [show vR (S.iY k) = yR k from l2b2_pt_iY xM δB yR k]
        exact (hRθ_norm k).trans hRθbRbM
    have hvG_norm : ∀ i : Fin S.NN, ‖vG i‖ ≤ RbM := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖vG (S.ix j)‖ ≤ RbM
          rw [show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j]
          exact (hxsup_bound j).trans hxsupRbM
        · change ‖vG (S.itz t)‖ ≤ RbM
          rw [show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t]
          exact (hδBn t).trans hbRbM
      · change ‖vG (S.iY k)‖ ≤ RbM
        rw [show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
        have hyG : ‖psEval (G k) (δB 0)‖ ≤ C₀ :=
          (summable_eval_of_isDisc hb0 (hGdisc k).1 hθnorm).2.trans (hGdisc k).2
        exact hyG.trans hC0RbM
    have hv_diff : ∀ i : Fin S.NN, ‖vR i - vG i‖ ≤ δa := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖vR (S.ix j) - vG (S.ix j)‖ ≤ δa
          rw [show vR (S.ix j) = xM j from l2b2_pt_ix xM δB yR j,
            show vG (S.ix j) = xM j from l2b2_pt_ix xM δB yG j, sub_self, norm_zero]
          exact hδ0l
        · change ‖vR (S.itz t) - vG (S.itz t)‖ ≤ δa
          rw [show vR (S.itz t) = δB t from l2b2_pt_itz xM δB yR t,
            show vG (S.itz t) = δB t from l2b2_pt_itz xM δB yG t, sub_self, norm_zero]
          exact hδ0l
      · change ‖vR (S.iY k) - vG (S.iY k)‖ ≤ δa
        rw [show vR (S.iY k) = yR k from l2b2_pt_iY xM δB yR k,
          show vG (S.iY k) = yG k from l2b2_pt_iY xM δB yG k]
        exact hRθ_close k
    have hlip := norm_aeval_sub_aeval_le (R := M) hF_M P vR vG
      (Rb := RbM) (δ := δa) hRbM1l hδ0l hvR_norm hvG_norm hv_diff (d := Ha) le_rfl
    have hvR_le : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤ RbM ^ Ha * δa := by
      have hsplit : MvPolynomial.aeval (R := 𝔽) vR P =
          MvPolynomial.aeval (R := 𝔽) vG P +
            (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P) := by ring
      have htri : ‖MvPolynomial.aeval (R := 𝔽) vR P‖ ≤
          ‖MvPolynomial.aeval (R := 𝔽) vG P‖ + ‖MvPolynomial.aeval (R := 𝔽) vR P -
            MvPolynomial.aeval (R := 𝔽) vG P‖ := by
        have hstep := norm_add_le (MvPolynomial.aeval (R := 𝔽) vG P)
          (MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P)
        exact (le_of_eq (congrArg (fun x => ‖x‖) hsplit)).trans hstep
      have hstep : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ +
          ‖MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P‖ ≤
          RbM ^ Ha * δa := by
        have hgv0 : ‖MvPolynomial.aeval (R := 𝔽) vG P‖ = 0 := by rw [hPvG0, norm_zero]
        calc ‖MvPolynomial.aeval (R := 𝔽) vG P‖ +
              ‖MvPolynomial.aeval (R := 𝔽) vR P - MvPolynomial.aeval (R := 𝔽) vG P‖
            ≤ 0 + RbM ^ Ha * δa := add_le_add (le_of_eq hgv0) hlip
          _ = RbM ^ Ha * δa := zero_add _
      exact htri.trans hstep
    have hgauss_le : gaussNormMv Rpoly ≤ RbM ^ Ha * δa := hgauss_le_eval.trans hvR_le
    -- bound `frobPointK` by the Gauss-completion comparison point
    let pt0 : Fin S.NN → GaussCompletion M (S.h + 1) := frobPointK S amb η Gk
    have hG1 : ∀ k, IsDisc 1 (G k) := fun k =>
      (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc k).1).1
    have hGk_eq : ∀ k, Gk k = κ ⟨G k, hG1 k⟩ := by
      intro k
      obtain ⟨hk, hGk⟩ := hκG k
      rw [hGk]
    let toR : Polynomial M → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun Q =>
      TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := 1) Q
    let βK : GaussCompletion M (S.h + 1) := κ (toR βM)
    let AK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => κ (toR (AM k))
    let yK : Fin S.D → GaussCompletion M (S.h + 1) := fun k => AK k / βK
    let vK : Fin S.NN → GaussCompletion M (S.h + 1) :=
      l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
        (fun j => gaussVar M (S.h + 1) j) yK
    have hκpoly : ∀ Q : Polynomial M,
        κ (toR Q) = gaussPoly M (S.h + 1) (l2b2_polyToMv S Q) :=
      fun Q => l2b2_kappa_poly S κ hκC hκt Q
    have hβK_norm1 : ‖βK‖ = 1 := by
      have hdisc_eq := l2b2_discNorm_one_poly_eq_one βM (R := Rfun) hβdegR hβcoeff hβ0
      have hβrestr : (βM : PowerSeries M) ∈ PowerSeries.IsRestricted.subring (R := M) 1 := by
        change PowerSeries.IsRestricted (1 : ℝ) (βM : PowerSeries M)
        exact (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1
          (isDisc_poly βM hb0)).1
      have helem_eq : (⟨(βM : PowerSeries M), hβrestr⟩ :
          ↥(PowerSeries.IsRestricted.subring (R := M) 1)) = toR βM := by
        apply Subtype.ext
        exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) βM).symm
      dsimp only [βK]
      rw [← helem_eq, hκnorm]
      change discNorm 1 (βM : PowerSeries M) = 1
      exact hdisc_eq
    have hβK_ne : βK ≠ 0 := by
      intro h0
      have : ‖βK‖ = 0 := by rw [h0, norm_zero]
      linarith
    let eβ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
      ⟨(βM : PowerSeries M), by
        change PowerSeries.IsRestricted (1 : ℝ) (βM : PowerSeries M)
        exact (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1
          (isDisc_poly βM hb0)).1⟩
    let eγ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
      ⟨γM, (isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hγdisc).1⟩
    let eA : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun k =>
      ⟨((AM k : Polynomial M) : PowerSeries M), by
        change PowerSeries.IsRestricted (1 : ℝ) ((AM k : Polynomial M) : PowerSeries M)
        exact isDisc_poly (AM k) zero_lt_one⟩
    let eG : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
      fun k => ⟨G k, hG1 k⟩
    have hκeβ : κ eβ = βK := by
      have h : eβ = toR βM := by
        apply Subtype.ext
        exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) βM).symm
      rw [h]
    have hκeγ_mul : βK * κ eγ = 1 := by
      have hsub : eβ * eγ = 1 := by
        apply Subtype.ext
        change (βM : PowerSeries M) * γM = 1
        exact hβγ
      have h1 : κ (eβ * eγ) = κ 1 := by rw [hsub]
      rw [RingHom.map_mul κ eβ eγ, hκeβ] at h1
      simpa using h1
    have hκeA : ∀ k, κ (eA k) = AK k := by
      intro k
      have h : eA k = toR (AM k) := by
        apply Subtype.ext
        exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) (AM k)).symm
      rw [h]
    have hκeG : ∀ k, κ (eG k) = Gk k := by intro k; rw [hGk_eq k]
    have hprod1 : ∀ k, IsDisc 1 ((βM : PowerSeries M) *
        (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := by
      intro k
      have hAγ1 : IsDisc 1 (((AM k : Polynomial M) : PowerSeries M) * γM) :=
        (isDisc_poly (AM k) zero_lt_one).mul (isDisc_mono (M := M) (ρ := b) (ρ' := 1)
          zero_lt_one hb1 hγdisc).1
      exact (isDisc_poly βM zero_lt_one).mul (hAγ1.sub (hG1 k))
    have hκ_prod : ∀ k, κ ⟨(βM : PowerSeries M) *
        (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩ =
        AK k - βK * Gk k := by
      intro k
      let eD : ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
        ⟨(βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩
      have hsub : eD = eβ * (eA k * eγ - eG k) := by
        apply Subtype.ext
        change (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k) =
          (βM : PowerSeries M) * (((AM k : Polynomial M) : PowerSeries M) * γM - G k)
        rfl
      have h1 : κ eD = κ eβ * (κ (eA k) * κ eγ - κ (eG k)) := by
        rw [hsub, RingHom.map_mul κ eβ _, RingHom.map_sub κ _ (eG k),
          RingHom.map_mul κ (eA k) eγ]
      rw [h1, hκeβ, hκeA k, hκeG k, mul_sub, ← mul_assoc, mul_comm βK (AK k), mul_assoc,
        hκeγ_mul, mul_one]
    have hδK0l : 0 ≤ δK := mul_nonneg (pow_nonneg hb0.le _) hδ0l
    have hδK_le_RbK : δK ≤ RbK := by
      rw [hRbK_eq]
      exact ((le_max_right xsup _).trans (le_max_right C₀ _)).trans (le_max_right 1 _)
    have hC0RbK : C₀ ≤ RbK := by
      rw [hRbK_eq]; exact (le_max_left C₀ _).trans (le_max_right 1 _)
    have hxsupRbK : xsup ≤ RbK := by
      rw [hRbK_eq]; exact ((le_max_left xsup _).trans (le_max_right C₀ _)).trans (le_max_right 1 _)
    have hGk_C0 : ∀ k, ‖Gk k‖ ≤ C₀ := by
      intro k
      rw [hGk_eq k, hκnorm]
      change discNorm 1 (G k) ≤ C₀
      have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 (hGdisc k).1
      exact hmono.2.trans (hGdisc k).2
    have hYdiff : ∀ k, ‖Gk k - yK k‖ ≤ δK := by
      intro k
      have hprodDdisc_b : IsDisc b ((βM : PowerSeries M) *
          (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) :=
        hβdisc_b.mul (hdiffdisc k)
      have hnorm_prod : ‖κ ⟨(βM : PowerSeries M) *
          (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩‖ ≤ δK := by
        rw [hκnorm]
        have hmono := isDisc_mono (M := M) (ρ := b) (ρ' := 1) zero_lt_one hb1 hprodDdisc_b
        calc discNorm 1 ((βM : PowerSeries M) *
              (((AM k : Polynomial M) : PowerSeries M) * γM - G k))
            ≤ discNorm b ((βM : PowerSeries M) *
              (((AM k : Polynomial M) : PowerSeries M) * γM - G k)) := hmono.2
          _ = discNorm b (βM : PowerSeries M) *
                discNorm b (((AM k : Polynomial M) : PowerSeries M) * γM - G k) :=
              discNorm_mul hb0 hβdisc_b (hdiffdisc k)
          _ ≤ b ^ Rfun * δa :=
              mul_le_mul hβdisc_le (happrox k) (l2b2_discNorm_nonneg _ b)
                (pow_nonneg hb0.le Rfun)
          _ = δK := rfl
      have hmulnorm : ‖Gk k - yK k‖ = ‖βK * (Gk k - yK k)‖ := by
        rw [norm_mul, hβK_norm1, one_mul]
      have hyK : βK * yK k = AK k := by
        dsimp only [yK]
        field_simp [hβK_ne]
      have hmul_eq : βK * (Gk k - yK k) =
          -κ ⟨(βM : PowerSeries M) *
            (((AM k : Polynomial M) : PowerSeries M) * γM - G k), hprod1 k⟩ := by
        rw [mul_sub, hyK, hκ_prod k]
        ring
      rw [hmulnorm, hmul_eq, norm_neg]
      exact hnorm_prod
    have hY_norm : ∀ k, ‖yK k‖ ≤ RbK := by
      intro k
      have hsub : yK k = Gk k + (-(Gk k - yK k)) := by ring
      rw [hsub]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (hGk_C0 k).trans hC0RbK
      · rw [norm_neg]
        exact (hYdiff k).trans hδK_le_RbK
    have hpt0_norm : ∀ i : Fin S.NN, ‖pt0 i‖ ≤ RbK := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖pt0 (S.ix j)‖ ≤ RbK
          rw [show pt0 (S.ix j) = gaussC M (S.h + 1) (xM j) by
            simp [pt0, frobPointK, FrobSystem.ix, xM]]
          rw [norm_gaussC]
          exact (hxsup_bound j).trans hxsupRbK
        · change ‖pt0 (S.itz t)‖ ≤ RbK
          rw [show pt0 (S.itz t) = gaussVar M (S.h + 1) t by
            simp [pt0, frobPointK, FrobSystem.itz]]
          rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
          exact hRbK1l
      · change ‖pt0 (S.iY k)‖ ≤ RbK
        rw [show pt0 (S.iY k) = Gk k by simp [pt0, frobPointK, FrobSystem.iY]]
        exact (hGk_C0 k).trans hC0RbK
    have hvK_norm : ∀ i : Fin S.NN, ‖vK i‖ ≤ RbK := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖vK (S.ix j)‖ ≤ RbK
          rw [show vK (S.ix j) = gaussC M (S.h + 1) (xM j) by
            change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
              (fun j => gaussVar M (S.h + 1) j) yK (S.ix j) =
              gaussC M (S.h + 1) (xM j)
            exact l2b2_pt_ix _ _ _ j]
          rw [norm_gaussC]
          exact (hxsup_bound j).trans hxsupRbK
        · change ‖vK (S.itz t)‖ ≤ RbK
          rw [show vK (S.itz t) = gaussVar M (S.h + 1) t by
            change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
              (fun j => gaussVar M (S.h + 1) j) yK (S.itz t) =
              gaussVar M (S.h + 1) t
            exact l2b2_pt_itz _ _ _ t]
          rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
          exact hRbK1l
      · change ‖vK (S.iY k)‖ ≤ RbK
        rw [show vK (S.iY k) = yK k by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.iY k) = yK k
          exact l2b2_pt_iY _ _ _ k]
        exact hY_norm k
    have hpt_diff : ∀ i : Fin S.NN, ‖pt0 i - vK i‖ ≤ δK := by
      intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ‖pt0 (S.ix j) - vK (S.ix j)‖ ≤ δK
          have hp : pt0 (S.ix j) = gaussC M (S.h + 1) (xM j) := by
            simp [pt0, frobPointK, FrobSystem.ix, xM]
          have hv : vK (S.ix j) = gaussC M (S.h + 1) (xM j) := by
            change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
              (fun j => gaussVar M (S.h + 1) j) yK (S.ix j) =
              gaussC M (S.h + 1) (xM j)
            exact l2b2_pt_ix _ _ _ j
          rw [hp, hv, sub_self, norm_zero]
          exact hδK0l
        · change ‖pt0 (S.itz t) - vK (S.itz t)‖ ≤ δK
          have hp : pt0 (S.itz t) = gaussVar M (S.h + 1) t := by
            simp [pt0, frobPointK, FrobSystem.itz]
          have hv : vK (S.itz t) = gaussVar M (S.h + 1) t := by
            change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
              (fun j => gaussVar M (S.h + 1) j) yK (S.itz t) =
              gaussVar M (S.h + 1) t
            exact l2b2_pt_itz _ _ _ t
          rw [hp, hv, sub_self, norm_zero]
          exact hδK0l
      · change ‖pt0 (S.iY k) - vK (S.iY k)‖ ≤ δK
        have hp : pt0 (S.iY k) = Gk k := by simp [pt0, frobPointK, FrobSystem.iY]
        have hv : vK (S.iY k) = yK k := by
          change l2b2_pt (fun i => gaussC M (S.h + 1) (xM i))
            (fun j => gaussVar M (S.h + 1) j) yK (S.iY k) = yK k
          exact l2b2_pt_iY _ _ _ k
        rw [hp, hv]
        exact hYdiff k
    have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
      intro c
      have h1 : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
          gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
      rw [h1, norm_gaussC]
      exact hF_M c
    have hβK_gauss : gaussPoly M (S.h + 1) (l2b2_polyToMv S βM) = βK := by
      rw [← hκpoly βM]
    have hβK_gauss_ne : gaussPoly M (S.h + 1) (l2b2_polyToMv S βM) ≠ 0 := by
      rw [hβK_gauss]; exact hβK_ne
    have hK_lip := norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1)) hF_K P pt0 vK
      (Rb := RbK) (δ := δK) hRbK1l hδK0l hpt0_norm hvK_norm hpt_diff (d := Ha) le_rfl
    have hQ_gauss0 := l2b2_gaussPoly_clearedPoly S P xM AM βM Ha hNcleared
      κ hκC hκt hβK_gauss_ne
    have hQ_gauss : gaussPoly M (S.h + 1) Qpoly =
        βK ^ Ha * MvPolynomial.aeval (R := 𝔽) vK P := by
      rw [hQmap]
      rw [hβK_gauss] at hQ_gauss0
      simpa [vK, βK, AK, yK, toR, xM] using hQ_gauss0
    have hQgnorm : ‖gaussPoly M (S.h + 1) Qpoly‖ =
        ‖MvPolynomial.aeval (R := 𝔽) vK P‖ := by
      rw [hQ_gauss, norm_mul, norm_pow, hβK_norm1, one_pow, one_mul]
    have hgnormQ : ‖gaussPoly M (S.h + 1) Qpoly‖ = gaussNormMv Rpoly := by
      rw [norm_gaussPoly]
      have hmapnorm : gaussNormMv Qpoly = gaussNormMv Rpoly := by
        dsimp only [Qpoly]
        exact l3c_gaussNormMv_map_eq amb.ι.toRingHom (l3c_injective_amb amb) amb.isometry Rpoly
      exact hmapnorm
    have hvK_le : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ ≤ RbM ^ Ha * δa := by
      rw [← hQgnorm, hgnormQ]
      exact hgauss_le
    have hδeq : RbK ^ Ha * δK = (RbK ^ Ha * b ^ Rfun) * δa := by
      dsimp only [δK]; ring
    have hpt0_le : ‖MvPolynomial.aeval (R := 𝔽) pt0 P‖ ≤
        RbM ^ Ha * δa + (RbK ^ Ha * b ^ Rfun) * δa := by
      have hsplit : MvPolynomial.aeval (R := 𝔽) pt0 P =
          MvPolynomial.aeval (R := 𝔽) vK P +
            (MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P) := by ring
      have htri : ‖MvPolynomial.aeval (R := 𝔽) pt0 P‖ ≤
          ‖MvPolynomial.aeval (R := 𝔽) vK P‖ +
            ‖MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P‖ := by
        have hstep := norm_add_le (MvPolynomial.aeval (R := 𝔽) vK P)
          (MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P)
        exact (le_of_eq (congrArg (fun x => ‖x‖) hsplit)).trans hstep
      refine htri.trans ?_
      have h1 : ‖MvPolynomial.aeval (R := 𝔽) vK P‖ ≤ RbM ^ Ha * δa := hvK_le
      have h2 : ‖MvPolynomial.aeval (R := 𝔽) pt0 P - MvPolynomial.aeval (R := 𝔽) vK P‖ ≤
          RbK ^ Ha * δK := hK_lip
      rw [hδeq] at h2
      linarith
    exact hpt0_le
  -- pass to the limit `j → ∞`
  have hnorm0 : ‖MvPolynomial.aeval (R := 𝔽) (frobPointK S amb η Gk) P‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    let Ha : ℕ := P.totalDegree
    let A : ℕ := (Cnat + 2 * M0) * Ha + Cnat
    have hBnd_le : ∀ j : ℕ,
        RbMf j ^ P.totalDegree * δ j + (RbKf j ^ P.totalDegree * b ^ Rf j) * δ j ≤
          2 * b ^ (A * (j + 1)) * δ j := by
      intro j
      have hRf_bound : Rf j + 2 * M0 ≤ (Cnat + 2 * M0) * (j + 1) := by
        dsimp only [Rf]
        have h2 : 2 * M0 ≤ 2 * M0 * (j + 1) := Nat.le_mul_of_pos_right (2 * M0) (Nat.succ_pos j)
        have h1 : Cnat * (j + 1) + 2 * M0 ≤ Cnat * (j + 1) + 2 * M0 * (j + 1) :=
          Nat.add_le_add_left h2 _
        calc Cnat * (j + 1) + 2 * M0
            ≤ Cnat * (j + 1) + 2 * M0 * (j + 1) := h1
          _ = (Cnat + 2 * M0) * (j + 1) := by ring
      have hexp1 : (Rf j + 2 * M0) * Ha ≤ ((Cnat + 2 * M0) * Ha) * (j + 1) := by
        calc (Rf j + 2 * M0) * Ha ≤ ((Cnat + 2 * M0) * (j + 1)) * Ha :=
              Nat.mul_le_mul_right Ha hRf_bound
          _ = ((Cnat + 2 * M0) * Ha) * (j + 1) := by ring
      have hexp2 : (Rf j + 2 * M0) * Ha + Rf j ≤ A * (j + 1) := by
        have hRf : Rf j ≤ Cnat * (j + 1) := le_rfl
        have hsum : ((Cnat + 2 * M0) * Ha) * (j + 1) + Cnat * (j + 1) = A * (j + 1) := by
          dsimp only [A]; ring
        calc (Rf j + 2 * M0) * Ha + Rf j
            ≤ ((Cnat + 2 * M0) * Ha) * (j + 1) + Cnat * (j + 1) :=
              Nat.add_le_add hexp1 hRf
          _ = A * (j + 1) := hsum
      have hexp1A : (Rf j + 2 * M0) * Ha ≤ A * (j + 1) := by
        have hle : ((Cnat + 2 * M0) * Ha) * (j + 1) ≤ A * (j + 1) := by
          apply Nat.mul_le_mul_right
          dsimp only [A]
          exact Nat.le_add_right _ _
        exact hexp1.trans hle
      have hpowK1 : RbKf j ^ P.totalDegree ≤ b ^ (A * (j + 1)) := by
        calc RbKf j ^ P.totalDegree ≤ (b ^ (Rf j + 2 * M0)) ^ Ha :=
              pow_le_pow_left₀ (le_trans zero_le_one (hRbK1 j)) (hRbK_le j) _
          _ = b ^ ((Rf j + 2 * M0) * Ha) := by rw [pow_mul]
          _ ≤ b ^ (A * (j + 1)) := pow_le_pow_right₀ hb1 hexp1A
      have hpowK2 : RbKf j ^ P.totalDegree * b ^ Rf j ≤ b ^ (A * (j + 1)) := by
        calc RbKf j ^ P.totalDegree * b ^ Rf j
            ≤ (b ^ (Rf j + 2 * M0)) ^ Ha * b ^ Rf j :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (le_trans zero_le_one (hRbK1 j)) (hRbK_le j) _)
                (pow_nonneg hb0.le _)
          _ = b ^ ((Rf j + 2 * M0) * Ha) * b ^ Rf j :=
              congrArg (fun z : ℝ => z * b ^ Rf j) (pow_mul b (Rf j + 2 * M0) Ha).symm
          _ = b ^ ((Rf j + 2 * M0) * Ha + Rf j) := by rw [← pow_add]
          _ ≤ b ^ (A * (j + 1)) := pow_le_pow_right₀ hb1 hexp2
      have hpowM1 : RbMf j ^ P.totalDegree ≤ b ^ (A * (j + 1)) := by
        calc RbMf j ^ P.totalDegree ≤ (b ^ (Rf j + 2 * M0)) ^ Ha :=
              pow_le_pow_left₀ (le_trans zero_le_one (hRbM1 j)) (hRbM_le j) _
          _ = b ^ ((Rf j + 2 * M0) * Ha) := by rw [pow_mul]
          _ ≤ b ^ (A * (j + 1)) := pow_le_pow_right₀ hb1 hexp1A
      have hδnn := hδ0 j
      have h1 : RbMf j ^ P.totalDegree * δ j ≤ b ^ (A * (j + 1)) * δ j :=
        mul_le_mul_of_nonneg_right hpowM1 hδnn
      have h2 : (RbKf j ^ P.totalDegree * b ^ Rf j) * δ j ≤ b ^ (A * (j + 1)) * δ j :=
        mul_le_mul_of_nonneg_right hpowK2 hδnn
      nlinarith [h1, h2]
    have hgeom : ∀ᶠ j : ℕ in Filter.atTop,
        (A : ℝ) * ((j : ℝ) + 1) + (j : ℝ) ^ 1 ≤ lam ^ (j : ℕ) :=
      l2b2_eventually_quadratic_le_geom (lam := lam) hlam A 1
    have hlim_base : Filter.Tendsto (fun j : ℕ => b ^ (-(j : ℝ))) Filter.atTop (nhds 0) := by
      have hlt : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
      have h0 : (0 : ℝ) ≤ b⁻¹ := (inv_pos.mpr hb0).le
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt
      refine ht.congr (fun j => ?_)
      rw [Real.rpow_neg hb0.le, Real.rpow_natCast, inv_pow]
    have hlim2 : Filter.Tendsto (fun j : ℕ => 2 * b ^ (-(j : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hlim_base.const_mul (2 : ℝ)
    have hsmall_ev : ∀ᶠ j : ℕ in Filter.atTop, 2 * b ^ (-(j : ℝ)) < ε :=
      hlim2.eventually (Iio_mem_nhds hε)
    obtain ⟨j, hjgeom, hjε⟩ := (hgeom.and hsmall_ev).exists
    have hsmall : 2 * b ^ (A * (j + 1)) * δ j ≤ 2 * b ^ (-(j : ℝ)) := by
      have hexp : ((A * (j + 1) : ℕ) : ℝ) + (-(lam ^ (j : ℕ))) ≤ -(j : ℝ) := by
        have hcast : ((A * (j + 1) : ℕ) : ℝ) = (A : ℝ) * ((j : ℝ) + 1) := by push_cast; ring
        have hj1 : (j : ℝ) ^ (1 : ℕ) = (j : ℝ) := by simp
        rw [hj1] at hjgeom
        rw [hcast]
        linarith
      have hrewrite : 2 * b ^ (A * (j + 1)) * δ j =
          2 * b ^ (((A * (j + 1) : ℕ) : ℝ) + (-(lam ^ (j : ℕ)))) := by
        have h1 : b ^ (A * (j + 1)) = b ^ (((A * (j + 1) : ℕ) : ℝ)) :=
          (Real.rpow_natCast b _).symm
        dsimp only [δ]
        rw [mul_assoc, h1, ← Real.rpow_add hb0]
      rw [hrewrite]
      have hle := Real.rpow_le_rpow_of_exponent_le hb.le hexp
      have hpos := Real.rpow_pos_of_pos hb0 (-(j : ℝ))
      nlinarith
    have hbnd := hcore j
    linarith [hBnd_le j, hsmall, hjε]
  exact norm_eq_zero.mp hnorm0

/-- L3-r helper (algebraic core): the coordinate ring of a cylinder over `K` surjects from the
polynomial ring over the coordinate ring of the base set, in the `k` extra variables `e j`.
Krull dimension then adds `k` (`MvPolynomial.ringKrullDim_of_isNoetherianRing`). -/
private theorem l3r_cyl_ringKrullDim_le {K : Type*} [Field K] {m N k : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) (J : Ideal (MvPolynomial (Fin N) K))
    (ix : Fin m → Fin N) (e : Fin k → Fin N)
    (hcover : ∀ t : Fin N, (∃ i, ix i = t) ∨ ∃ j, e j = t)
    (hJ : ∀ p ∈ I, aeval (fun i => X (ix i)) p ∈ J) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ J) ≤
      ringKrullDim (MvPolynomial (Fin m) K ⧸ I) + (k : WithBot ℕ∞) := by
  let π : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) K ⧸ J := Ideal.Quotient.mk J
  let f : MvPolynomial (Fin m) K →+* MvPolynomial (Fin N) K ⧸ J :=
    π.comp (aeval (fun i => X (ix i)) : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin N) K).toRingHom
  have hf : ∀ a ∈ I, f a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ a ha)
  let g : MvPolynomial (Fin m) K ⧸ I →+* MvPolynomial (Fin N) K ⧸ J :=
    Ideal.Quotient.lift I f hf
  let Ψ : MvPolynomial (Fin k) (MvPolynomial (Fin m) K ⧸ I) →+* MvPolynomial (Fin N) K ⧸ J :=
    MvPolynomial.eval₂Hom g (fun j => π (X (e j)))
  have hgen : ∀ n : Fin N, ∃ s, Ψ s = π (X n) := by
    intro n
    rcases hcover n with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨C (Ideal.Quotient.mk I (X i)), ?_⟩
      simp [Ψ, g, f, π]
    · exact ⟨X j, by simp [Ψ, π]⟩
  have hΨ : Function.Surjective Ψ := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have key : ∃ s, Ψ s = π p := by
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨C (Ideal.Quotient.mk I (C a)), by simp [Ψ, g, f, π]⟩
      | add p q hp hq =>
        obtain ⟨s1, h1⟩ := hp
        obtain ⟨s2, h2⟩ := hq
        exact ⟨s1 + s2, by rw [RingHom.map_add Ψ, h1, h2, RingHom.map_add π]⟩
      | mul_X p n hp =>
        obtain ⟨s1, h1⟩ := hp
        obtain ⟨s2, h2⟩ := hgen n
        exact ⟨s1 * s2, by rw [RingHom.map_mul Ψ, h1, h2, RingHom.map_mul π]⟩
    exact key
  have hle := ringKrullDim_le_of_surjective Ψ hΨ
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing] at hle
  simpa using hle

/-- L3-r helper: evaluating the cylinder substitution `x ↦ (x_{ix i})` at `w` is evaluating at
the restriction `w ∘ ix`. -/
private theorem l3r_aeval_comp {K : Type*} [Field K] {m N : ℕ} (ix : Fin m → Fin N)
    (p : MvPolynomial (Fin m) K) (w : Fin N → K) :
    aeval w (aeval (fun i => X (ix i)) p : MvPolynomial (Fin N) K) =
      aeval (fun i => w (ix i)) p := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  simp [MvPolynomial.aeval_X]

/-- L3-r helper (algebraic core). If every coordinate `t : Fin N` is `ix i` or `e j` for some
`i`, `j`, and `ix`-restriction of `W` lands in `V`, then the Krull dimension of the coordinate ring
of `W` is at most `dim V + k`. Proof: `W ⊆ Cyl := {w | w ∘ ix ∈ V}` gives a surjection from
`K[x]/I(Cyl)` onto `K[x]/I(W)`; the coordinate ring `K[x_1..x_m]/I(V)` extended by the `k`
variables `e j` surjects onto `K[x]/I(Cyl)`; the Krull dimension of a polynomial ring over a
Noetherian ring adds the number of variables (`MvPolynomial.ringKrullDim_of_isNoetherianRing`). -/
private theorem l3r_dim_le_of_cover {K : Type*} [Field K] {m N k : ℕ}
    (ix : Fin m → Fin N) (e : Fin k → Fin N)
    (hcover : ∀ t : Fin N, (∃ i, ix i = t) ∨ ∃ j, e j = t)
    {V : Set (Fin m → K)} {W : Set (Fin N → K)}
    (hsub : ∀ w ∈ W, (fun i => w (ix i)) ∈ V) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ vanishingIdeal K W) ≤
      ringKrullDim (MvPolynomial (Fin m) K ⧸ vanishingIdeal K V) + (k : WithBot ℕ∞) := by
  let Cyl : Set (Fin N → K) := {w | (fun i => w (ix i)) ∈ V}
  have hWC : W ⊆ Cyl := fun w hw => hsub w hw
  have h1 : ringKrullDim (MvPolynomial (Fin N) K ⧸ vanishingIdeal K W) ≤
      ringKrullDim (MvPolynomial (Fin N) K ⧸ vanishingIdeal K Cyl) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor (vanishingIdeal_anti_mono hWC)) (Ideal.Quotient.factor_surjective _)
  have hJ : ∀ p ∈ vanishingIdeal K V,
      aeval (fun i => X (ix i)) p ∈ vanishingIdeal K Cyl := by
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    rw [l3r_aeval_comp]
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hp) _ hw
  exact h1.trans (l3r_cyl_ringKrullDim_le (vanishingIdeal K V) (vanishingIdeal K Cyl) ix e hcover hJ)

private lemma dimension_d_forms_card_le_dim {m k : ℕ} {Z : Set (Fin m → M)}
    (y : Fin k → MvPolynomial (Fin m) M)
    (h : ∀ p : MvPolynomial (Fin k) M,
      MvPolynomial.aeval y p ∈ vanishingIdeal M Z → p = 0) :
    ((k : ℕ) : WithBot ℕ∞) ≤ Var.dim Z := by
  classical
  let R := MvPolynomial (Fin m) M
  let Msub : Submonoid R :=
    { carrier := {x | ∃ p : MvPolynomial (Fin k) M, p ≠ 0 ∧ MvPolynomial.aeval y p = x}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, mul_ne_zero hp hq, by simp⟩
      one_mem' := ⟨1, one_ne_zero, by simp⟩ }
  have hdisj : Disjoint ((vanishingIdeal M Z : Ideal R) : Set R) (Msub : Set R) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, hp, rfl⟩
    exact hp (h p hx)
  obtain ⟨Q, hQprime, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint
    (vanishingIdeal M Z) Msub hdisj
  haveI : Q.IsPrime := hQprime
  let A := R ⧸ Q
  have hdimD : ringKrullDim A ≤ Var.dim Z :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIQ) (Ideal.Quotient.factor_surjective hIQ)
  have hlt : Algebra.trdeg M A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hD : ringKrullDim A = n := (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := A) n).mpr hn
  have hind : AlgebraicIndependent M
      (fun i : Fin k => (Ideal.Quotient.mk Q (y i) : A)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (MvPolynomial.aeval (fun i : Fin k =>
        (Ideal.Quotient.mk Q (y i) : A)) :
        MvPolynomial (Fin k) M →ₐ[M] A) = (Ideal.Quotient.mkₐ M Q).comp (MvPolynomial.aeval y) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [hcomp, injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hmem : MvPolynomial.aeval y p ∈ (Q : Set R) := by
      simpa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] using hp
    exact Set.disjoint_left.mp hQdisj hmem ⟨p, hp0, rfl⟩
  have hle := hind.lift_cardinalMk_le_trdeg
  rw [hn, Cardinal.mk_fin] at hle
  have hk : k ≤ n := by simpa using hle
  calc ((k : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast hk
    _ = ringKrullDim A := hD.symm
    _ ≤ Var.dim Z := hdimD

private lemma dimension_d_noether_append {m k d : ℕ} {V' : Set (Fin m → M)}
    (y : Fin k → MvPolynomial (Fin m) M)
    (hind : ∀ Q : MvPolynomial (Fin k) M,
      (∀ x ∈ V', MvPolynomial.eval (fun i => MvPolynomial.eval x (y i)) Q = 0) → Q = 0)
    (P : MvPolynomial (Fin (k + d)) M)
    (hP : ∀ x ∈ V', ∀ z : Fin d → M,
      MvPolynomial.eval (Fin.addCases (fun i => MvPolynomial.eval x (y i)) z) P = 0) :
    P = 0 := by
  classical
  apply MvPolynomial.funext
  intro u
  have hu : (MvPolynomial.aeval u P) = 0 := by
    -- For each fixed `z`, Noether independence kills the polynomial in the `y` variables.
    let xv : Fin k → M := fun i => u (Fin.castAdd d i)
    let zv : Fin d → M := fun j => u (Fin.natAdd k j)
    let Qz : MvPolynomial (Fin k) M :=
      MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.X i)
        (fun j => MvPolynomial.C (zv j))) P
    have hQ : ∀ x ∈ V', MvPolynomial.eval (fun i => MvPolynomial.eval x (y i)) Qz = 0 := by
      intro x hx
      have hcomp : (MvPolynomial.aeval (fun i => MvPolynomial.eval x (y i))).comp
          (MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.X i)
            (fun j => MvPolynomial.C (zv j)))) =
          MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.eval x (y i)) zv) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      have h := DFunLike.congr_fun hcomp P
      change MvPolynomial.aeval (fun i => MvPolynomial.eval x (y i)) Qz = _ at h
      change MvPolynomial.eval (fun i => MvPolynomial.eval x (y i)) Qz =
        MvPolynomial.eval (Fin.addCases (fun i => MvPolynomial.eval x (y i)) zv) P at h
      rw [h]
      exact hP x hx zv
    have hQzero' : Qz = 0 := hind Qz hQ
    have hcomp : (MvPolynomial.aeval xv).comp
        (MvPolynomial.aeval (Fin.addCases (fun i => MvPolynomial.X i)
          (fun j => MvPolynomial.C (zv j)))) = MvPolynomial.aeval (Fin.addCases xv zv) := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [xv, zv]
    have hcompP := DFunLike.congr_fun hcomp P
    change MvPolynomial.aeval xv Qz = MvPolynomial.aeval (Fin.addCases xv zv) P at hcompP
    have htuple : Fin.addCases xv zv = u := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [xv, zv]
    have hzero : MvPolynomial.aeval xv Qz = 0 := by
      have hz := congrArg (MvPolynomial.aeval xv) hQzero'
      simpa using hz
    have hPzero : MvPolynomial.aeval (Fin.addCases xv zv) P = 0 := by
      rw [← hcompP]
      exact hzero
    simpa [htuple] using hPzero
  simpa using hu

private lemma dimension_d_projection_closure_product {V' : Set (Fin S.m → M)}
    {W' : Set (Fin S.NN → M)} (hWcl : Var.IsClosedOver 𝔽 M W')
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      (∀ w ∈ W', MvPolynomial.aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
      ∀ x ∈ V', ∀ tz : Fin (S.h + 1) → M,
        MvPolynomial.aeval (Fin.append x tz) P = 0) :
    ∀ x ∈ V', ∀ tz : Fin (S.h + 1) → M,
      Fin.append x tz ∈ zeroLocus M
        (vanishingIdeal M ((projectXT S).toFun '' W')) := by
  classical
  let Y : Set (Fin (S.m + (S.h + 1)) → M) :=
    zeroLocus M (vanishingIdeal M ((projectXT S).toFun '' W'))
  have hYcl : Var.IsClosedOver 𝔽 M Y := projectXT_closure_isClosedOver hWcl
  have hYfin : Var.deg Y ≠ ⊤ := Var.deg_ne_top (markBaseChange hYcl)
  have hYcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) hYcl hYfin
  intro x hx tz
  change Fin.append x tz ∈ Y
  rw [hYcut, MvPolynomial.zeroLocus_span]
  intro f hf
  apply hdom f
  · intro w hw
    have hwY : (projectXT S).toFun w ∈ Y :=
      MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨w, hw, rfl⟩
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hf.1 _ hwY
  · exact hx

private lemma dimension_d_HF_subst_le {n : ℕ} {V' : Set (Fin S.m → M)}
    {W' : Set (Fin n → M)} (φ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.m) 𝔽)
    (H₀ D₀ : ℕ)
    (hker : ∀ P, P.totalDegree ≤ H₀ → φ P ∈ vanishingIdeal 𝔽 V' →
      P ∈ vanishingIdeal 𝔽 W')
    (hdeg : ∀ P, P.totalDegree ≤ H₀ → (φ P).totalDegree ≤ D₀) :
    Var.HF 𝔽 W' H₀ ≤ Var.HF 𝔽 V' D₀ := by
  classical
  let IW : Ideal (MvPolynomial (Fin n) 𝔽) := vanishingIdeal 𝔽 W'
  let IV : Ideal (MvPolynomial (Fin S.m) 𝔽) := vanishingIdeal 𝔽 V'
  let U : Submodule 𝔽 (MvPolynomial (Fin n) 𝔽) := restrictTotalDegree (Fin n) 𝔽 H₀
  let qW : U →ₗ[𝔽] (MvPolynomial (Fin n) 𝔽 ⧸ IW) :=
    (Ideal.Quotient.mkₐ 𝔽 IW).toLinearMap.comp U.subtype
  let qV : U →ₗ[𝔽] (MvPolynomial (Fin S.m) 𝔽 ⧸ IV) :=
    ((Ideal.Quotient.mkₐ 𝔽 IV).toLinearMap.comp φ.toLinearMap).comp U.subtype
  let L_V : Submodule 𝔽 (MvPolynomial (Fin S.m) 𝔽 ⧸ IV) :=
    (restrictTotalDegree (Fin S.m) 𝔽 D₀).map (Ideal.Quotient.mkₐ 𝔽 IV).toLinearMap
  let L_W : Submodule 𝔽 (MvPolynomial (Fin n) 𝔽 ⧸ IW) :=
    (restrictTotalDegree (Fin n) 𝔽 H₀).map (Ideal.Quotient.mkₐ 𝔽 IW).toLinearMap
  have hqW : LinearMap.range qW = L_W := by
    simp [qW, L_W, U, LinearMap.range_comp]
  have hker_le : LinearMap.ker qV ≤ LinearMap.ker qW := by
    intro x hx
    have hxV : qV x = 0 := LinearMap.mem_ker.mp hx
    have hφmem : φ (x : MvPolynomial (Fin n) 𝔽) ∈ IV := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mk IV (φ (x : MvPolynomial (Fin n) 𝔽)) = 0
      simpa [qV] using hxV
    have hPmem : (x : MvPolynomial (Fin n) 𝔽) ∈ IW := by
      exact hker _ ((MvPolynomial.mem_restrictTotalDegree
        (m := H₀) (σ := Fin n) (R := 𝔽) _).mp x.2) (by simpa [IV] using hφmem)
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk IW (x : MvPolynomial (Fin n) 𝔽) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hPmem
  have hrange : LinearMap.range qV ≤ L_V := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_map]
    refine ⟨φ (x : MvPolynomial (Fin n) 𝔽), ?_, ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      exact hdeg _ ((MvPolynomial.mem_restrictTotalDegree
        (m := H₀) (σ := Fin n) (R := 𝔽) _).mp x.2)
    · simp [qV, L_V, Ideal.Quotient.mkₐ_eq_mk]
  have hdimU : Module.Finite 𝔽 U := by infer_instance
  have hrW := LinearMap.finrank_range_add_finrank_ker qW
  have hrV := LinearMap.finrank_range_add_finrank_ker qV
  have hker_fin : Module.finrank 𝔽 (LinearMap.ker qV) ≤
      Module.finrank 𝔽 (LinearMap.ker qW) := Submodule.finrank_mono hker_le
  have hrank : Module.finrank 𝔽 (LinearMap.range qW) ≤
      Module.finrank 𝔽 (LinearMap.range qV) := by omega
  unfold Var.HF
  change Module.finrank 𝔽 L_W ≤ Module.finrank 𝔽 L_V
  rw [← hqW]
  exact hrank.trans (Submodule.finrank_mono hrange)

private lemma dimension_d_marked_dim_lower {V' : Set (Fin S.m → M)}
    (hV' : Var.IsClosedOver 𝔽 M V') (hmark : S.MarkDominant V') :
    ∀ p : MvPolynomial (Fin (S.h + 1)) M,
      MvPolynomial.rename S.mark p ∈ vanishingIdeal M V' → p = 0 := by
  classical
  let Z : Set (Fin (S.h + 1) → M) :=
    zeroLocus M (vanishingIdeal M ((markProj S).toFun '' V'))
  have hZcl : Var.IsClosedOver 𝔽 M Z := markProj_closure_isClosedOver hV'
  intro p hp
  by_contra hp0
  have hpimg : p ∈ vanishingIdeal M ((markProj S).toFun '' V') := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro y ⟨x, hx, rfl⟩
    have hpx := MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx
    rw [MvPolynomial.aeval_rename] at hpx
    exact hpx
  have hZne : Z ≠ Set.univ := by
    intro hZu
    have hex : ∃ y, MvPolynomial.eval y p ≠ 0 := by
      by_contra h
      push_neg at h
      exact hp0 (MvPolynomial.funext (p := p) (q := 0) fun y => by simp [h y])
    obtain ⟨y, hy⟩ := hex
    have hyZ : y ∈ Z := by rw [hZu]; exact Set.mem_univ _
    have hz := (MvPolynomial.mem_zeroLocus_iff.mp hyZ) p hpimg
    exact hy hz
  have hfin : Var.deg Z ≠ ⊤ := Var.deg_ne_top (markBaseChange hZcl)
  have hcut := Var.eq_zeroLocus_deg_le_over (F := 𝔽) (Ω := M) hZcl hfin
  obtain ⟨q, hqZ, hqdeg, hq0⟩ : ∃ q : MvPolynomial (Fin (S.h + 1)) 𝔽,
      q ∈ vanishingIdeal 𝔽 Z ∧ (q.totalDegree : ℕ∞) ≤ Var.deg Z ∧ q ≠ 0 := by
    by_contra hnone
    apply hZne
    rw [hcut, MvPolynomial.zeroLocus_span]
    apply Set.eq_univ_of_forall
    intro y
    rw [Set.mem_setOf_eq]
    intro f hf
    have hf0 : f = 0 := by
      by_contra hf0
      exact hnone ⟨f, hf.1, hf.2, hf0⟩
    simp [hf0]
  apply hq0
  apply hmark q
  intro x hx
  have hxZ : (markProj S).toFun x ∈ Z := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) _ ⟨x, hx, rfl⟩
  exact MvPolynomial.mem_vanishingIdeal_iff.mp hqZ _ hxZ

private lemma dimension_d_eventual_v_lower (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∃ v : ℕ, (∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (V ℓ) = v) ∧ S.h + 1 ≤ v := by
  classical
  obtain ⟨v, hv⟩ := H.V_loci.dim
  have hmark := dimension_a_mark H
  have hle_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), S.h + 1 ≤ v := by
    filter_upwards [hv, hmark, H.V_loci.irred] with ℓ hdim hdom hirr
    have hle := Var.v5cw_card_le_dim (Z := V ℓ) S.mark
      (dimension_d_marked_dim_lower hirr.1 hdom)
    rw [hdim] at hle
    exact_mod_cast hle
  have hle : S.h + 1 ≤ v := by
    obtain ⟨ℓ, hℓ⟩ := hle_ev.exists
    exact hℓ
  exact ⟨v, hv, hle⟩

private lemma dimension_d_aeval_append {m d k : ℕ}
    (y : Fin k → MvPolynomial (Fin m) M) (x : Fin m → M) (tz : Fin d → M)
    (P : MvPolynomial (Fin (k + d)) M) :
    MvPolynomial.aeval (Fin.append x tz)
        (MvPolynomial.aeval
          (Fin.addCases (fun j => MvPolynomial.rename (Fin.castAdd d) (y j))
            (fun j => MvPolynomial.X (Fin.natAdd m j))) P) =
      MvPolynomial.eval
        (Fin.addCases (fun j => MvPolynomial.eval x (y j)) tz) P := by
  classical
  have hcomp : (MvPolynomial.aeval (Fin.append x tz)).comp
      (MvPolynomial.aeval
        (Fin.addCases (fun j => MvPolynomial.rename (Fin.castAdd d) (y j))
          (fun j => MvPolynomial.X (Fin.natAdd m j)))) =
      MvPolynomial.aeval (Fin.addCases (fun j => MvPolynomial.eval x (y j)) tz) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      simp only [Fin.addCases_left]
      change MvPolynomial.eval (Fin.append x tz)
        (MvPolynomial.rename (Fin.castAdd d) (y j)) = MvPolynomial.eval x (y j)
      rw [MvPolynomial.eval_rename]
      have hfun : Fin.append x tz ∘ Fin.castAdd d = x := by
        funext i
        exact Fin.append_left x tz i
      exact congrArg (fun f => MvPolynomial.eval f (y j)) hfun
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      simp only [Fin.addCases_right]
      simp [Fin.append_right]
  have h := DFunLike.congr_fun hcomp P
  change MvPolynomial.aeval (Fin.append x tz)
      (MvPolynomial.aeval
        (Fin.addCases (fun j => MvPolynomial.rename (Fin.castAdd d) (y j))
          (fun j => MvPolynomial.X (Fin.natAdd m j))) P) =
    MvPolynomial.aeval (Fin.addCases (fun j => MvPolynomial.eval x (y j)) tz) P at h
  simpa only [MvPolynomial.aeval_eq_eval] using h

set_option maxHeartbeats 1000000 in
private lemma dimension_d_projection_independent {v : ℕ}
    {V' : Set (Fin S.m → M)} {W' : Set (Fin S.NN → M)}
    (hV : Var.IsIrredOver 𝔽 M V') (hW : Var.IsIrredOver 𝔽 M W')
    (he : Var.dim V' = v)
    (hdom : ∀ P : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      (∀ w ∈ W', MvPolynomial.aeval (fun i => w (Fin.castAdd S.D i)) P = 0) →
      ∀ x ∈ V', ∀ tz : Fin (S.h + 1) → M,
        MvPolynomial.aeval (Fin.append x tz) P = 0) :
    (v + (S.h + 1) : ℕ) ≤ Var.dim W' := by
  classical
  let d := S.h + 1
  obtain ⟨C, hC, hCdim⟩ := Var.exists_component_dim_eq (markBaseChange hV.1) hV.2.1
  have hCirr : Var.IsIrredOver M M C := hC.2.1
  have hCsub : C ⊆ V' := hC.1
  have hCdim' : Var.dim C = v := hCdim.trans he
  obtain ⟨y, k, hyhom, hind, hrel⟩ := Var.exists_linear_noether_position hCirr hCdim'
  let yProj : Fin (v + d) → MvPolynomial (Fin (S.m + d)) M :=
    Fin.addCases (fun j => MvPolynomial.rename (Fin.castAdd d) (y j))
      (fun j => MvPolynomial.X (Fin.natAdd S.m j))
  let yFull : Fin (v + d) → MvPolynomial (Fin S.NN) M :=
    Fin.addCases (fun j => MvPolynomial.rename S.ix (y j))
      (fun j => MvPolynomial.X (S.itz j))
  have hnoRel : ∀ P : MvPolynomial (Fin (v + d)) M,
      MvPolynomial.aeval yFull P ∈ vanishingIdeal M W' → P = 0 := by
    intro P hP
    have hprojRel : MvPolynomial.aeval yProj P ∈
        vanishingIdeal M ((projectXT S).toFun '' W') := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro u ⟨w, hw, rfl⟩
      have hzero := MvPolynomial.mem_vanishingIdeal_iff.mp hP w hw
      have hcomp : (MvPolynomial.aeval w).comp (MvPolynomial.aeval yFull) =
          (MvPolynomial.aeval ((projectXT S).toFun w)).comp (MvPolynomial.aeval yProj) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          simp only [yFull, yProj, Fin.addCases_left]
          change MvPolynomial.aeval w (MvPolynomial.rename S.ix (y j)) =
            MvPolynomial.aeval ((projectXT S).toFun w)
              (MvPolynomial.rename (Fin.castAdd d) (y j))
          change MvPolynomial.eval w (MvPolynomial.rename S.ix (y j)) =
            MvPolynomial.eval ((projectXT S).toFun w)
              (MvPolynomial.rename (Fin.castAdd d) (y j))
          rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
          have hfun : (fun i => w (S.ix i)) =
              (projectXT S).toFun w ∘ Fin.castAdd d := by
            funext i
            change w (Fin.castAdd S.D (Fin.castAdd d i)) =
              w (Fin.castAdd S.D (Fin.castAdd d i))
            rfl
          exact congrArg (fun f => MvPolynomial.eval f (y j)) hfun
        · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
          simp only [yFull, yProj, Fin.addCases_right]
          simp [projectXT, FrobSystem.itz]
      have heq := DFunLike.congr_fun hcomp P
      change MvPolynomial.aeval w (MvPolynomial.aeval yFull P) =
        MvPolynomial.aeval ((projectXT S).toFun w) (MvPolynomial.aeval yProj P) at heq
      rw [hzero] at heq
      exact heq.symm
    have hclosed := dimension_d_projection_closure_product hW.1 hdom
    have hPvan : ∀ x ∈ C, ∀ tz : Fin d → M,
        MvPolynomial.eval (Fin.addCases (fun j => MvPolynomial.eval x (y j)) tz) P = 0 := by
      intro x hx tz
      have hpt := hclosed x (hCsub hx) tz
      have hzero := (MvPolynomial.mem_zeroLocus_iff.mp hpt) _ hprojRel
      exact (dimension_d_aeval_append y x tz P).symm.trans hzero
    exact dimension_d_noether_append y hind P hPvan
  refine dimension_d_forms_card_le_dim (k := v + d) (Z := W') yFull ?_
  intro P hP
  exact hnoRel P hP

/-- Choose `w` ambient coordinate classes that form a transcendence basis on a maximal
irreducible component. This supplies the lower Hilbert growth input in the proof of
`prop:dimension`(d). -/
private lemma dimension_d_coordinate_independent {w : ℕ} {W' : Set (Fin S.NN → M)}
    (hW : Var.IsIrredOver 𝔽 M W') (he : Var.dim W' = w) :
    ∃ C ∈ Var.components W', ∃ coord : Fin w → Fin S.NN,
      AlgebraicIndependent M
        (fun j => (Ideal.Quotient.mk (vanishingIdeal M C)
          (MvPolynomial.X (coord j)) :
            MvPolynomial (Fin S.NN) M ⧸ vanishingIdeal M C)) := by
  classical
  obtain ⟨C, hC, hCdim⟩ :=
    Var.exists_component_dim_eq (markBaseChange hW.1) hW.2.1
  have hCirr : Var.IsIrredOver M M C := hC.2.1
  have hCdim' : Var.dim C = w := hCdim.trans he
  let I : Ideal (MvPolynomial (Fin S.NN) M) := vanishingIdeal M C
  haveI : I.IsPrime := hCirr.2.2
  let A := MvPolynomial (Fin S.NN) M ⧸ I
  haveI : IsDomain A := Ideal.Quotient.isDomain I
  have hdim : ringKrullDim A = (w : WithBot ℕ∞) := by
    simpa [Var.dim, I, A] using hCdim'
  have htrdeg : Algebra.trdeg M A = (w : Cardinal) :=
    (Var.ringKrullDim_eq_trdeg_of_fg (F := M) (A := A) w).mp hdim
  let qm : MvPolynomial (Fin S.NN) M →ₐ[M] A := Ideal.Quotient.mkₐ M I
  let Xbar : Fin S.NN → A := fun i => qm (MvPolynomial.X i)
  have hspan : Algebra.adjoin M (Set.range Xbar) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have hqae : MvPolynomial.aeval Xbar = qm := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [Xbar]
    rw [hqae]
    refine (AlgHom.range_eq_top qm).mpr ?_
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    exact ⟨p, rfl⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range Xbar)) A :=
    ⟨fun x => by
      let S := Algebra.adjoin M (Set.range Xbar)
      have hS : S = ⊤ := hspan
      let x' : S := ⟨x, by change x ∈ S; rw [hS]; exact Set.mem_univ _⟩
      refine ⟨Polynomial.X - Polynomial.C x', ?_, ?_⟩
      · exact Polynomial.X_sub_C_ne_zero x'
      · simp [x']⟩
  letI : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range Xbar)) A := hAlg
  obtain ⟨t, htSub, htBasis⟩ :=
    exists_isTranscendenceBasis_subset (R := M) (s := Set.range Xbar)
  have htFinite : t.Finite := (Set.finite_range Xbar).subset htSub
  letI : Finite t := htFinite
  letI : Fintype t := Fintype.ofFinite t
  have htcard : Fintype.card t = w := by
    simpa [htrdeg] using htBasis.cardinalMk_eq_trdeg
  let e : Fin w ≃ t := (Fintype.equivFinOfCardEq htcard).symm
  have hmem : ∀ z : t, ∃ i : Fin S.NN, Xbar i = z.1 := by
    intro z
    obtain ⟨i, hi⟩ := htSub z.2
    exact ⟨i, hi⟩
  let coord : Fin w → Fin S.NN := fun j => Classical.choose (hmem (e j))
  have hcoord : ∀ j, Xbar (coord j) = (e j).1 := fun j => Classical.choose_spec (hmem (e j))
  refine ⟨C, hC, coord, ?_⟩
  have hbasis : AlgebraicIndependent M (fun j : Fin w => Xbar (coord j)) := by
    have hrepr : (fun j : Fin w => Xbar (coord j)) = fun j => (e j).1 := by
      funext j
      exact hcoord j
    rw [hrepr]
    exact htBasis.1.comp e e.injective
  change AlgebraicIndependent M (fun j : Fin w => qm (MvPolynomial.X (coord j)))
  simpa [qm, Ideal.Quotient.mkₐ_eq_mk] using hbasis
/-- Lower bound on `HF_𝔽 W'` from the coordinate transcendence basis obtained from a geometric
component (used for `w ≤ 2v` in `dimension_d`): `binom(H + w, w) ≤ HF_𝔽 W' H`. -/
private lemma dimension_d_HF_lower {w H : ℕ} {W' : Set (Fin S.NN → M)}
    (hW : Var.IsIrredOver 𝔽 M W') (he : Var.dim W' = w) :
    (H + w).choose w ≤ Var.HF 𝔽 W' H := by
  classical
  obtain ⟨C, hC, coord, hind⟩ := dimension_d_coordinate_independent hW he
  have hCsub : C ⊆ W' := hC.1
  let IC : Ideal (MvPolynomial (Fin S.NN) M) := vanishingIdeal M C
  have hrel : ∀ Q : MvPolynomial (Fin w) M,
      MvPolynomial.aeval (fun j => (Ideal.Quotient.mk IC (MvPolynomial.X (coord j)) :
        MvPolynomial (Fin S.NN) M ⧸ IC)) Q = 0 → Q = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    intro Q hQ
    exact (injective_iff_map_eq_zero _).mp hind Q hQ
  let y : Fin w → MvPolynomial (Fin S.NN) 𝔽 := fun j => MvPolynomial.X (coord j)
  let IW : Ideal (MvPolynomial (Fin S.NN) 𝔽) := vanishingIdeal 𝔽 W'
  let mk := (Ideal.Quotient.mkₐ 𝔽 IW).toLinearMap
  let Msub := (restrictTotalDegree (Fin S.NN) 𝔽 H).map mk
  let L0 : MvPolynomial (Fin w) 𝔽 →ₗ[𝔽] (MvPolynomial (Fin S.NN) 𝔽 ⧸ IW) :=
    mk.comp (MvPolynomial.aeval y).toLinearMap
  let L1 : restrictTotalDegree (Fin w) 𝔽 H →ₗ[𝔽] (MvPolynomial (Fin S.NN) 𝔽 ⧸ IW) :=
    L0.comp (restrictTotalDegree (Fin w) 𝔽 H).subtype
  have hydeg : ∀ j, (y j).totalDegree ≤ 1 := fun j => by simp [y]
  have hmaps : ∀ q, L1 q ∈ Msub := by
    intro q
    refine Submodule.mem_map.mpr ⟨MvPolynomial.aeval y q.1, ?_, rfl⟩
    rw [MvPolynomial.mem_restrictTotalDegree]
    calc (MvPolynomial.aeval y q.1).totalDegree ≤ q.1.totalDegree :=
          Var.totalDegree_aeval_le_one y hydeg q.1
      _ ≤ H := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.2
  let L : restrictTotalDegree (Fin w) 𝔽 H →ₗ[𝔽] Msub := L1.codRestrict Msub hmaps
  have hquot_eq : ∀ Q : MvPolynomial (Fin w) M,
      MvPolynomial.aeval (fun j => (Ideal.Quotient.mk IC (MvPolynomial.X (coord j)) :
        MvPolynomial (Fin S.NN) M ⧸ IC)) Q =
      Ideal.Quotient.mk IC (MvPolynomial.aeval (fun j => MvPolynomial.X (coord j)) Q) := by
    intro Q
    let f : MvPolynomial (Fin w) M →ₐ[M] MvPolynomial (Fin S.NN) M ⧸ IC :=
      MvPolynomial.aeval (fun j => (Ideal.Quotient.mk IC (MvPolynomial.X (coord j)) :
        MvPolynomial (Fin S.NN) M ⧸ IC))
    let g : MvPolynomial (Fin w) M →+* MvPolynomial (Fin S.NN) M ⧸ IC :=
      (Ideal.Quotient.mk IC).comp
        (MvPolynomial.aeval (fun j => (MvPolynomial.X (coord j) : MvPolynomial (Fin S.NN) M))).toRingHom
    change f Q = g Q
    have hfg : f.toRingHom = g := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change (MvPolynomial.aeval (fun j => (Ideal.Quotient.mk IC (MvPolynomial.X (coord j)) :
            MvPolynomial (Fin S.NN) M ⧸ IC)) (MvPolynomial.C a)) =
          (Ideal.Quotient.mk IC) (MvPolynomial.aeval (fun j => (MvPolynomial.X (coord j) :
            MvPolynomial (Fin S.NN) M)) (MvPolynomial.C a))
        simp only [MvPolynomial.aeval_C]
        exact (Ideal.Quotient.mk_algebraMap (I := IC) (x := a)).symm
      · intro j
        simp [f, g]
    exact DFunLike.congr_fun hfg Q
  have hsubst_eval : ∀ (x : Fin S.NN → M) (Q : MvPolynomial (Fin w) M),
      MvPolynomial.aeval (R := M) x
          (MvPolynomial.aeval (fun j => MvPolynomial.X (coord j)) Q) =
        MvPolynomial.eval (fun j => x (coord j)) Q := by
    intro x Q
    have hcomp : (MvPolynomial.aeval (R := M) x).toRingHom.comp
        (MvPolynomial.aeval (fun j => (MvPolynomial.X (coord j) : MvPolynomial (Fin S.NN) M))).toRingHom =
        MvPolynomial.eval (fun j => x (coord j)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp
      · intro j
        simp
    exact DFunLike.congr_fun hcomp Q
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have h1 : L1 q = 0 := by
      simpa [L] using congrArg Subtype.val hq
    have hmem : MvPolynomial.aeval y q.1 ∈ IW := by
      have : Ideal.Quotient.mk IW (MvPolynomial.aeval y q.1) = 0 := h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    apply Subtype.ext
    let qM : MvPolynomial (Fin w) M := MvPolynomial.map (algebraMap 𝔽 M) q.1
    have hqM0 : qM = 0 := by
      apply hrel qM
      rw [hquot_eq]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [hsubst_eval x]
      have hxW : x ∈ W' := hCsub hx
      have hz := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) x hxW
      have hcompXM : ((MvPolynomial.aeval (R := 𝔽) x).toRingHom.comp
          (MvPolynomial.aeval y).toRingHom) =
          (MvPolynomial.eval (fun j : Fin w => x (coord j))).comp
            (MvPolynomial.map (algebraMap 𝔽 M)) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [y]
        · intro j
          simp [y]
      have hz' := DFunLike.congr_fun hcompXM q.1
      have hz'' : MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.aeval y q.1) =
          MvPolynomial.eval (fun j : Fin w => x (coord j)) qM := by
        simpa [qM, RingHom.comp_apply] using hz'
      rw [hz] at hz''
      exact hz''.symm
    exact (MvPolynomial.map_injective (algebraMap 𝔽 M) (RingHom.injective _)) (by simpa [qM] using hqM0)
  have hfin : Module.Finite 𝔽 Msub := inferInstance
  calc (H + w).choose w = Module.finrank 𝔽 (restrictTotalDegree (Fin w) 𝔽 H) :=
        (Var.finrank_restrictTotalDegree w H).symm
    _ ≤ Module.finrank 𝔽 Msub := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Var.HF 𝔽 W' H := rfl

/-- L3-r (relative dimension bound, needed by L9 for `μ ≤ D`). A set `W` whose points project
into an `𝔽`-closed `V` along the first `m` coordinates has `dim W ≤ dim V + (h + 1 + D)`. Route:
`W ⊆ V × 𝔸^{h+1+D}`; monotonicity of `Var.dim` under inclusion of closures; the coordinate ring of
the cylinder is a polynomial ring over that of `V` in `h + 1 + D` variables, so its Krull
dimension is `dim V + (h + 1 + D)` (`ringKrullDim` of `MvPolynomial` over a Noetherian ring of
finite dimension, or transcendence degree additivity, as in Varieties/Basic `dim_locus`). -/
theorem dim_le_of_sub_cylinder (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    {W : Set (Fin S.NN → M)} (hV : Var.IsClosedOver 𝔽 M V)
    (hsub : ∀ w ∈ W, (fun i => w (S.ix i)) ∈ V) :
    Var.dim W ≤ Var.dim V + ((S.h + 1 + S.D : ℕ) : WithBot ℕ∞) := by
  have hNN : S.NN = S.m + (S.h + 1) + S.D := rfl
  let e : Fin (S.h + 1 + S.D) → Fin S.NN := fun j => ⟨S.m + j.val, by
    have := j.isLt
    omega⟩
  have hcover : ∀ t : Fin S.NN, (∃ i, S.ix i = t) ∨ ∃ j, e j = t := by
    intro t
    by_cases ht : t.val < S.m
    · exact Or.inl ⟨⟨t.val, ht⟩, Fin.ext (by simp [FrobSystem.ix])⟩
    · refine Or.inr ⟨⟨t.val - S.m, ?_⟩, Fin.ext ?_⟩
      · have := t.isLt
        omega
      · simp only [e]
        omega
  exact l3r_dim_le_of_cover S.ix e hcover hsub

/-- L3b (`prop:dimension`(d) and the final inequality). With `v`, `w` the eventual dimensions of
`V ℓ`, `W ℓ`: `v ≥ d`, `w ≥ v + d` and `w ≤ 2v`; hence `0 ≤ μ ≤ ν`. -/
theorem dimension_d (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W) :
    ∃ v w : ℕ, (∀ᶠ ℓ in (𝒰 : Filter ℕ), Var.dim (V ℓ) = v ∧ Var.dim (W ℓ) = w) ∧
      S.h + 1 ≤ v ∧ v + (S.h + 1) ≤ w ∧ w ≤ 2 * v := by
  classical
  obtain ⟨v, hv⟩ := H.V_loci.dim
  obtain ⟨w, hw⟩ := H.W_loci.dim
  obtain ⟨v₀, hv₀, hvlo₀⟩ := dimension_d_eventual_v_lower H
  have hvlo : S.h + 1 ≤ v := by
    obtain ⟨ℓ, hℓ⟩ := (hv.and hv₀).exists
    have heq : v₀ = v := by exact_mod_cast (hℓ.2).symm.trans hℓ.1
    simpa [heq] using hvlo₀
  have hwl_ev : ∀ᶠ ℓ in (𝒰 : Filter ℕ), v + (S.h + 1) ≤ w := by
    filter_upwards [hv, hw, dimension_a_dominant H, H.V_loci.irred, H.W_loci.irred]
      with ℓ hVdim hWdim hdom hV hW
    have hdimle := dimension_d_projection_independent hV hW hVdim hdom
    rw [hWdim] at hdimle
    exact_mod_cast hdimle
  have hwl : v + (S.h + 1) ≤ w := by
    obtain ⟨ℓ, hℓ⟩ := hwl_ev.exists
    exact_mod_cast hℓ
  have hwu : w ≤ 2 * v := by
    by_contra hnot
    have hw2v : 2 * v < w := by omega
    haveI : PerfectField 𝔽 := PerfectField.ofFinite
    obtain ⟨Cv, hdegV⟩ := H.V_loci.deg
    let cA0 : ℕ := Finset.univ.sup fun i : Fin S.D =>
      Finset.univ.sup fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree
    let cB0 : ℕ := Finset.univ.sup fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree
    let cY0 : ℕ := Finset.univ.sup fun i : Fin S.D => (S.y i).totalDegree
    let cS : ℕ := max 1 (max cA0 (max cB0 cY0))
    have hcS1 : 1 ≤ cS := le_max_left _ _
    have hAcS : ∀ i k, (S.liftXT (S.A i k)).totalDegree ≤ cS := by
      intro i k
      have h1 : (S.liftXT (S.A i k)).totalDegree ≤
          Finset.univ.sup (fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree) :=
        Finset.le_sup (f := fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree)
          (Finset.mem_univ k)
      have h2 : _ ≤ cA0 :=
        Finset.le_sup (f := fun i : Fin S.D =>
          Finset.univ.sup fun k : Fin S.D => (S.liftXT (S.A i k)).totalDegree)
          (Finset.mem_univ i)
      exact (h1.trans h2).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hbcS : ∀ i, (S.liftXT (S.b i)).totalDegree ≤ cS := by
      intro i
      have h1 : (S.liftXT (S.b i)).totalDegree ≤ cB0 :=
        Finset.le_sup (f := fun i : Fin S.D => (S.liftXT (S.b i)).totalDegree)
          (Finset.mem_univ i)
      exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hycS : ∀ i, (S.y i).totalDegree ≤ cS := by
      intro i
      have h1 : (S.y i).totalDegree ≤ cY0 :=
        Finset.le_sup (f := fun i : Fin S.D => (S.y i).totalDegree) (Finset.mem_univ i)
      exact h1.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    let a : ℕ := S.m * Cv + 4 * v + 10
    have ha : 1 ≤ a := by dsimp [a]; omega
    obtain ⟨N, hNpoly, hBpoly, hNspec, hNbound⟩ := dimension_c_explicit H a ha
    let C0 : ℕ := 4 * cS ^ 2 + 1
    let C : ℕ := 2 ^ S.m * C0 ^ v
    let E : ℕ := Cv * S.m + (2 * a + 4) * v
    let N0 : ℕ := C * w.factorial + 2
    have hgap : E + 1 ≤ a * w := by
      have hw1 : 2 * v + 1 ≤ w := by omega
      have h1 : a * (2 * v + 1) ≤ a * w := Nat.mul_le_mul_left a hw1
      have h2 : a * (2 * v + 1) = 2 * a * v + a := by ring
      have h3 : E + 1 = Cv * S.m + 2 * a * v + 4 * v + 1 := by
        dsimp [E]
        rw [show (2 * a + 4) * v = 2 * a * v + 4 * v by ring]
        omega
      rw [h3]
      have h4 : 2 * a * v = 2 * v * a := by ring
      rw [h2] at h1
      have h5 : a = Cv * S.m + 4 * v + 10 := by
        dsimp [a]
        rw [Nat.mul_comm S.m Cv]
      rw [h4]
      omega
    have hev_ge : ∀ D : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), D ≤ ℓ := by
      intro D
      apply H.free
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop D
    have hAll : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
        N0 ≤ ℓ ∧ 1 ≤ ℓ ∧ Var.IsIrredOver 𝔽 M (V ℓ) ∧ Var.IsIrredOver 𝔽 M (W ℓ) ∧
        Var.dim (V ℓ) = v ∧ Var.dim (W ℓ) = w ∧
        Var.deg (V ℓ) ≤ ((ℓ ^ Cv : ℕ) : ℕ∞) ∧
        (∀ P : MvPolynomial (Fin S.NN) 𝔽, P.totalDegree ≤ ℓ ^ a →
          aeval (S.orbitPoly (N ℓ)) P ∈ vanishingIdeal 𝔽 (V ℓ) →
            P ∈ vanishingIdeal 𝔽 (W ℓ)) ∧
        N ℓ ≤ ℓ ^ (a + 4) ∧ Fintype.card 𝔽 ^ N ℓ ≤ ℓ ^ (a + 4) := by
      filter_upwards [hev_ge N0, hev_ge 1, H.V_loci.irred, H.W_loci.irred,
        hv, hw, hdegV, hNspec, hNbound] with ℓ hℓN0 hℓ1 hVirr hWirr hVdim hWdim
        hdegVℓ hspecℓ hNBℓ
      exact ⟨hℓN0, hℓ1, hVirr, hWirr, hVdim, hWdim, hdegVℓ, hspecℓ, hNBℓ.1, hNBℓ.2⟩
    obtain ⟨ℓ, hℓN0, hℓ1, hVirr, hWirr, hVdim, hWdim, hdegVℓ, hspecℓ, hNle, hBle⟩ :=
      hAll.exists
    let B : ℕ := Fintype.card 𝔽 ^ N ℓ
    let D0 : ℕ := 4 * cS ^ 2 * B * ℓ ^ a
    have hHFsub : Var.HF 𝔽 (W ℓ) (ℓ ^ a) ≤ Var.HF 𝔽 (V ℓ) D0 := by
      refine dimension_d_HF_subst_le (V' := V ℓ) (W' := W ℓ)
        (φ := MvPolynomial.aeval (R := 𝔽) (S.orbitPoly (N ℓ)))
        (H₀ := ℓ ^ a) (D₀ := D0) ?_ ?_
      · intro P hP hmem
        exact hspecℓ P hP hmem
      · intro P hP
        have hdeg0 := S.totalDegree_aeval_orbitPoly_le cS hcS1 hAcS hbcS hycS (N ℓ) P
        dsimp [D0, B]
        exact hdeg0.trans (Nat.mul_le_mul_left (4 * cS ^ 2 * Fintype.card 𝔽 ^ N ℓ) hP)
    have hHFWlow : (ℓ ^ a + w).choose w ≤ Var.HF 𝔽 (W ℓ) (ℓ ^ a) := by
      refine dimension_d_HF_lower hWirr ?_
      exact hWdim
    obtain ⟨δ, hδeq⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (ℓ ^ Cv)) hdegVℓ)
    have hδeq' : Var.deg (V ℓ) = (δ : ℕ∞) := hδeq.symm
    have hδle : δ ≤ ℓ ^ Cv := by
      have h := hdegVℓ
      rw [hδeq'] at h
      exact_mod_cast h
    have hHFLV := Var.HF_le (Z := V ℓ) hVirr.1 hVirr.2.1 hVdim hδeq' D0
    have hmaxδ : max 1 δ ≤ ℓ ^ Cv := by
      refine max_le ?_ hδle
      exact Nat.one_le_pow _ _ (by omega)
    have hD0le : D0 + 1 ≤ C0 * ℓ ^ (2 * a + 4) := by
      have hP : ℓ ^ (a + 4) * ℓ ^ a = ℓ ^ (2 * a + 4) := by
        rw [← pow_add]
        congr 1
        omega
      have hD0 : D0 ≤ 4 * cS ^ 2 * ℓ ^ (2 * a + 4) := by
        dsimp [D0, B]
        calc 4 * cS ^ 2 * Fintype.card 𝔽 ^ N ℓ * ℓ ^ a
            = 4 * cS ^ 2 * (Fintype.card 𝔽 ^ N ℓ * ℓ ^ a) := by ring
          _ ≤ 4 * cS ^ 2 * (ℓ ^ (a + 4) * ℓ ^ a) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBle)
          _ = 4 * cS ^ 2 * ℓ ^ (2 * a + 4) := by rw [hP]
      have h1 : (1 : ℕ) ≤ ℓ ^ (2 * a + 4) := Nat.one_le_pow _ _ (by omega)
      dsimp [C0]
      calc D0 + 1 ≤ 4 * cS ^ 2 * ℓ ^ (2 * a + 4) + ℓ ^ (2 * a + 4) :=
            Nat.add_le_add hD0 h1
        _ = (4 * cS ^ 2 + 1) * ℓ ^ (2 * a + 4) := by ring
    have hHFVupper : Var.HF 𝔽 (V ℓ) D0 ≤ C * ℓ ^ E := by
      refine hHFLV.trans ?_
      have h1 : (max 1 δ) ^ S.m ≤ (ℓ ^ Cv) ^ S.m := Nat.pow_le_pow_left hmaxδ _
      have h2 : (D0 + 1) ^ v ≤ (C0 * ℓ ^ (2 * a + 4)) ^ v :=
        Nat.pow_le_pow_left hD0le _
      calc 2 ^ S.m * (max 1 δ) ^ S.m * (D0 + 1) ^ v
          ≤ 2 ^ S.m * (ℓ ^ Cv) ^ S.m * (C0 * ℓ ^ (2 * a + 4)) ^ v :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = C * ℓ ^ E := by
            dsimp [C, E]
            rw [mul_pow]
            rw [← pow_mul, ← pow_mul]
            rw [pow_add]
            ring
    have hupper_nat : (ℓ ^ a + w).choose w ≤ C * ℓ ^ E :=
      hHFWlow.trans (hHFsub.trans hHFVupper)
    let H0 : ℕ := ℓ ^ a
    have hE_le : E ≤ a * w := by omega
    have hℓ2 : 2 ≤ ℓ := by
      have hnone : 0 ≤ C * w.factorial := Nat.zero_le _
      dsimp [N0] at hℓN0
      omega
    have hchooseLower := (Nat.pow_le_choose (r := w) (n := H0 + w) (α := ℝ))
    have hsub : H0 + w + 1 - w = H0 + 1 := by omega
    rw [hsub] at hchooseLower
    have hH0cast : (H0 : ℝ) = (ℓ : ℝ) ^ a := by
      dsimp [H0]
      push_cast
      ring
    have hpow_lower : (ℓ : ℝ) ^ (a * w) ≤ ((H0 + 1 : ℕ) ^ w : ℝ) := by
      have hcast : ((H0 + 1 : ℕ) ^ w : ℝ) = ((H0 : ℝ) + 1) ^ w := by
        push_cast
        ring
      rw [hcast]
      have hHle : (H0 : ℝ) ≤ (H0 : ℝ) + 1 := by linarith
      have hHnonneg : (0 : ℝ) ≤ H0 := by positivity
      calc (ℓ : ℝ) ^ (a * w) = ((ℓ : ℝ) ^ a) ^ w := by rw [pow_mul]
        _ = (H0 : ℝ) ^ w := by rw [hH0cast]
        _ ≤ ((H0 : ℝ) + 1) ^ w := pow_le_pow_left₀ hHnonneg hHle w
    have hfpos : (0 : ℝ) < (w.factorial : ℝ) := by positivity
    have hchoose_real : (ℓ : ℝ) ^ (a * w) / (w.factorial : ℝ) ≤ ((H0 + w).choose w : ℝ) := by
      refine le_trans ?_ hchooseLower
      exact div_le_div_of_nonneg_right hpow_lower (le_of_lt hfpos)
    have hCf : (C : ℝ) * (w.factorial : ℝ) < (ℓ : ℝ) ^ (a * w - E) := by
      have hgap1 : 1 ≤ a * w - E := by omega
      have hℓpos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
      have hpow_ge : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (a * w - E) := by
        simpa using pow_le_pow_right₀ hℓpos hgap1
      have hCf_nat : C * w.factorial + 2 ≤ ℓ := by
        dsimp [N0] at hℓN0
        exact hℓN0
      have hCf_real : (C : ℝ) * (w.factorial : ℝ) + 2 ≤ (ℓ : ℝ) := by
        exact_mod_cast hCf_nat
      linarith
    have hlow_real : (C : ℝ) * (ℓ : ℝ) ^ E < (ℓ : ℝ) ^ (a * w) / (w.factorial : ℝ) := by
      have hlrpos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hEpos : (0 : ℝ) < (ℓ : ℝ) ^ E := pow_pos hlrpos E
      have hdecomp : (ℓ : ℝ) ^ (a * w) = (ℓ : ℝ) ^ E * (ℓ : ℝ) ^ (a * w - E) := by
        rw [← pow_add, Nat.add_sub_of_le hE_le]
      rw [hdecomp, lt_div_iff₀ hfpos]
      calc (C : ℝ) * (ℓ : ℝ) ^ E * (w.factorial : ℝ)
          = (ℓ : ℝ) ^ E * ((C : ℝ) * (w.factorial : ℝ)) := by ring
        _ < (ℓ : ℝ) ^ E * (ℓ : ℝ) ^ (a * w - E) :=
            mul_lt_mul_of_pos_left hCf hEpos
    have hstrict : (C : ℝ) * (ℓ : ℝ) ^ E < ((H0 + w).choose w : ℝ) :=
      lt_of_lt_of_le hlow_real hchoose_real
    have hupper_real : ((H0 + w).choose w : ℝ) ≤ (C : ℝ) * (ℓ : ℝ) ^ E := by
      have h := hupper_nat
      have hcast : (((H0 + w).choose w : ℕ) : ℝ) ≤ ((C * ℓ ^ E : ℕ) : ℝ) := by
        exact_mod_cast h
      simpa [H0, Nat.cast_mul, Nat.cast_pow] using hcast
    linarith
  refine ⟨v, w, ?_, hvlo, hwl, hwu⟩
  filter_upwards [hv, hw] with ℓ hVdim hWdim
  exact ⟨hVdim, hWdim⟩

/-- Helper for L8: if `‖c‖ ≤ 1`, then `‖∏ c ^ d i‖ ≤ 1`. -/
private theorem norm_finsupp_prod_pow_le_one {M : Type*} [NormedField M] {n : ℕ}
    (c : M) (hc : ‖c‖ ≤ 1) (d : Fin n →₀ ℕ) :
    ‖d.prod fun _ k => c ^ k‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, norm_pow]
    have h1 : ‖c‖ ^ d i ≤ 1 := pow_le_one₀ (norm_nonneg c) hc
    have h2 : 0 ≤ ‖c‖ ^ d i := pow_nonneg (norm_nonneg c) _
    have h3 : 0 ≤ ∏ j ∈ s, ‖c ^ d j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    nlinarith

/-- Helper for L8: evaluating a rescaled Tate series `f(c·u)` at `u` equals evaluating `f` at `c·u`. -/
private theorem tateEval_rescale_eq {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] {n : ℕ} (c : M) (hc : ‖c‖ ≤ 1) (f : TateAlg M n)
    (u : Fin n → M) (hu : ∀ k, ‖u k‖ ≤ 1)
    (hf : MvPowerSeries.IsRestricted (fun _ : Fin n => (1 : ℝ))
      (MvPowerSeries.rescale (fun _ : Fin n => c) f.1)) :
    tateEval u hu ⟨MvPowerSeries.rescale (fun _ : Fin n => c) f.1, hf⟩ =
      tateEval (fun k => c * u k)
        (fun k => by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hu k)) f := by
  let res : TateAlg M n →+* TateAlg M n :=
    { toFun := fun g => ⟨MvPowerSeries.rescale (fun _ : Fin n => c) g.1, by
        refine squeeze_zero_norm' (Filter.Eventually.of_forall fun d => ?_) g.2
        change ‖‖(MvPowerSeries.rescale (fun _ : Fin n => c) g.1).coeff d‖ *
          (d.prod fun _ k => (1 : ℝ) ^ k)‖ ≤ _
        rw [MvPowerSeries.coeff_rescale]
        simp only [one_pow, Finsupp.prod_fun_one, norm_one, mul_one, norm_norm, norm_mul]
        have hprod : ‖d.prod fun _ k => c ^ k‖ ≤ 1 := norm_finsupp_prod_pow_le_one c hc d
        calc ‖d.prod fun _ k => c ^ k‖ * ‖MvPowerSeries.coeff d g.1‖
            ≤ 1 * ‖MvPowerSeries.coeff d g.1‖ :=
              mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
          _ = ‖MvPowerSeries.coeff d g.1‖ := one_mul _⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hcont_res : Continuous res := by
    refine (AddMonoidHomClass.lipschitz_of_bound res.toAddMonoidHom 1 fun g => ?_).continuous
    simp only [one_mul]
    refine (MvPowerSeries.norm_le_iff).mpr fun d => ?_
    change ‖MvPowerSeries.coeff d (MvPowerSeries.rescale (fun _ : Fin n => c) g.1)‖ *
      (d.prod fun _ k => (1 : ℝ) ^ k) ≤ ‖g‖
    rw [MvPowerSeries.coeff_rescale, norm_mul]
    simp only [one_pow, Finsupp.prod_fun_one, mul_one]
    have hprod : ‖d.prod fun _ k => c ^ k‖ ≤ 1 := norm_finsupp_prod_pow_le_one c hc d
    calc ‖d.prod fun _ k => c ^ k‖ * ‖MvPowerSeries.coeff d g.1‖
        ≤ 1 * ‖MvPowerSeries.coeff d g.1‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = ‖MvPowerSeries.coeff d g.1‖ := one_mul _
      _ ≤ ‖g‖ := MvPowerSeries.norm_coeff_le_norm g d
  let φ1 : TateAlg M n →+* M := (tateEval u hu).comp res
  have hcont1 : Continuous φ1 :=
    (MvPowerSeries.continuous_restrictedEval₂ (RingHom.id M) u (fun _ => le_rfl) hu).comp hcont_res
  have hcont2 : Continuous (tateEval (fun k => c * u k)
      (fun k => by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hu k))) :=
    MvPowerSeries.continuous_restrictedEval₂ (RingHom.id M) (fun k => c * u k) (fun _ => le_rfl) _
  have hEq : φ1 = tateEval (fun k => c * u k)
      (fun k => by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hu k)) := by
    refine TauCeti.MvPowerSeries.isRestricted_subring_ringHom_ext_of_continuous hcont1 hcont2 ?_ ?_
    · intro r
      have hresC : MvPowerSeries.rescale (fun _ : Fin n => c) (MvPowerSeries.C r) =
          MvPowerSeries.C r := by
        ext d
        rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
        split_ifs with h
        · simp [h]
        · simp
      show tateEval u hu (res (algebraMap M (TateAlg M n) r)) =
        tateEval (fun k => c * u k) _ (algebraMap M (TateAlg M n) r)
      have h1 : res (algebraMap M (TateAlg M n) r) = algebraMap M (TateAlg M n) r :=
        Subtype.ext hresC
      rw [h1]
      simp [tateEval, MvPowerSeries.restrictedEval₂_algebraMap]
    · intro k
      have hresX : MvPowerSeries.rescale (fun _ : Fin n => c) (MvPowerSeries.X k) =
          MvPowerSeries.C c * MvPowerSeries.X k := by
        ext d
        rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        split_ifs with h
        · simp [h]
        · simp
      show tateEval u hu (res ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩) =
        tateEval (fun k => c * u k) _ ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩
      have h1 : res ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩ =
          algebraMap M (TateAlg M n) c * ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩ :=
        Subtype.ext hresX
      rw [h1, map_mul, tateEval, MvPowerSeries.restrictedEval₂_algebraMap,
        MvPowerSeries.restrictedEval₂_X]
      simp [tateEval, MvPowerSeries.restrictedEval₂_X]
  exact DFunLike.congr_fun hEq f

/-- L8 (`eq:loja`). Łojasiewicz bound from (L4) and the affinoid Nullstellensatz (T2b): with
`E(x) = y(x) - G_x(θ)` for a family `Gx` as in (L2), there are `ρ > 0`, `B₀ ≥ 1`, `C₄` with
`‖x - η‖^{B₀} ≤ C₄ ‖E(x)‖` on `X ∩` fibre ball of radius `ρ`. -/
theorem loja (H : LiftChainHyp S Gf amb η G 𝒰 Gk V W)
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hGη : Gx (fun j => amb.ι (η j)) = G)
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (hTate : ∃ (ϖ₀ : M) (g : Fin S.D → TateAlg M (S.m - (S.h + 1))), ‖ϖ₀‖ = ρ₀ ∧
      ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      ∃ hy : ∀ k : Fin (S.m - (S.h + 1)),
          ‖(x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)) -
            amb.ι (η (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)))) / ϖ₀‖ ≤ 1,
        tateEval _ hy (g i) = psEval (Gx x i) (amb.ι Gf.θ)) :
    ∃ (ρ C₄ : ℝ) (B₀ : ℕ), 0 < ρ ∧ ρ ≤ ρ₀ ∧ 1 ≤ B₀ ∧
      ∀ x ∈ S.fibreBall Gf amb η ρ, x ∈ S.X amb η →
        (⨆ j, ‖x j - amb.ι (η j)‖) ^ B₀ ≤
          C₄ * ⨆ i, ‖aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ := by
  classical
  obtain ⟨ρ₁, hρ₁, hL4⟩ := H.adm.L4 Gx hGη ρ₀ C₀ hρ₀ hdisc hLip hDiff
  obtain ⟨ϖ₀, g, hϖ₀, hg⟩ := hTate
  have hϖ₀_ne : ϖ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hϖ₀; linarith
  -- Choose `ϖ ∈ M` with `0 < ‖ϖ‖ ≤ min ρ₀ ρ₁`.
  obtain ⟨a, ha_pos, ha_lt⟩ := NormedField.exists_norm_lt M one_pos
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
  have htend : Filter.Tendsto (fun m : ℕ => ‖a‖ ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha_lt
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (lt_min hρ₀ hρ₁)))
  let ϖ : M := a ^ m₀
  let ρ : ℝ := ‖ϖ‖
  have hρ_pos : 0 < ρ := by simp [ρ, ϖ, norm_pow, pow_pos ha_pos]
  have hρ_le_min : ρ ≤ min ρ₀ ρ₁ := (by simpa [ρ, ϖ, norm_pow] using (hm₀ m₀ le_rfl).le)
  have hρ_le₀ : ρ ≤ ρ₀ := hρ_le_min.trans (min_le_left _ _)
  have hρ_le₁ : ρ ≤ ρ₁ := hρ_le_min.trans (min_le_right _ _)
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hρ_pos
  let n : ℕ := S.m - (S.h + 1)
  let hidx : Fin n → Fin S.m := fun k => Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)
  -- Coordinate parameterization `coord u` of the fibre ball of radius `ρ`.
  let coord (u : Fin n → M) : Fin S.m → M := fun j =>
    if hj : j.1 < S.h + 1 then amb.ι (η j)
    else amb.ι (η j) + ϖ * u ⟨j.1 - (S.h + 1), by have := j.2; have := S.hm; dsimp [n]; omega⟩
  have hcoord_mark (u : Fin n → M) (i : Fin (S.h + 1)) :
      coord u (S.mark i) = amb.ι (Gf.marking i) := by
    have hi : (S.mark i).1 < S.h + 1 := i.2
    simp only [coord, dif_pos hi]
    rw [H.pt.marking i]
  have hcoord_hidx (u : Fin n → M) (k : Fin n) :
      coord u (hidx k) = amb.ι (η (hidx k)) + ϖ * u k := by
    have hk : ¬ (hidx k).1 < S.h + 1 := by
      simp only [hidx, Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [coord, dif_neg hk]
    congr 1
    congr 1
    congr 1
    ext
    simp [hidx]
  have hcoord_mem (u : Fin n → M) (hu : ∀ k, ‖u k‖ ≤ 1) :
      coord u ∈ S.fibreBall Gf amb η ρ := by
    refine ⟨hcoord_mark u, fun j => ?_⟩
    by_cases hj : j.1 < S.h + 1
    · simp only [coord, dif_pos hj, sub_self, norm_zero, hρ_pos.le]
    · simp only [coord, dif_neg hj, add_sub_cancel_left, norm_mul]
      exact mul_le_of_le_one_right hρ_pos.le (hu _)
  -- Polynomial substitution `x ↦ coord u` from `𝔽[x]` to `M⟨u⟩`.
  let substPoly : MvPolynomial (Fin S.m) 𝔽 →ₐ[𝔽] TateAlg M n :=
    MvPolynomial.aeval fun j =>
      if hj : j.1 < S.h + 1 then
        algebraMap M (TateAlg M n) (amb.ι (η j))
      else
        algebraMap M (TateAlg M n) (amb.ι (η j)) +
          algebraMap M (TateAlg M n) ϖ *
            tateX ⟨j.1 - (S.h + 1), by have := j.2; have := S.hm; dsimp [n]; omega⟩
  have hsubst_eval (u : Fin n → M) (hu : ∀ k, ‖u k‖ ≤ 1) (P : MvPolynomial (Fin S.m) 𝔽) :
      tateEval u hu (substPoly P) = MvPolynomial.aeval (coord u) P := by
    let ev : TateAlg M n →ₐ[𝔽] M :=
      { tateEval u hu with
        commutes' := fun r => by
          change tateEval u hu (algebraMap M (TateAlg M n) (algebraMap 𝔽 M r)) = algebraMap 𝔽 M r
          exact MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ _ }
    change (ev.comp substPoly) P = MvPolynomial.aeval (coord u) P
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun j => ?_) P
    simp only [AlgHom.comp_apply, substPoly, MvPolynomial.aeval_X]
    by_cases hj : j.1 < S.h + 1
    · simp only [dif_pos hj, coord]
      exact MvPowerSeries.restrictedEval₂_algebraMap (RingHom.id M) u (fun _ => le_rfl) hu _
    · simp only [dif_neg hj, coord, map_add, map_mul]
      have hX : (tateX (K := M) (n := n) ⟨j.1 - (S.h + 1), by have := j.2; have := S.hm; dsimp [n]; omega⟩) =
          ⟨MvPowerSeries.X ⟨j.1 - (S.h + 1), by have := j.2; have := S.hm; dsimp [n]; omega⟩,
            MvPowerSeries.isRestricted_X _ _⟩ := by
        ext t; simp [tateX, polyToTate]
      change tateEval u hu (algebraMap M _ (amb.ι (η j))) +
        tateEval u hu (algebraMap M _ ϖ) * tateEval u hu (tateX _) = _
      rw [hX, tateEval, MvPowerSeries.restrictedEval₂_algebraMap,
        MvPowerSeries.restrictedEval₂_algebraMap, MvPowerSeries.restrictedEval₂_X]
      rfl
  -- Rescale `g i` from radius `ρ₀ = ‖ϖ₀‖` to radius `ρ = ‖ϖ‖`.
  let c : M := ϖ / ϖ₀
  have hc_le : ‖c‖ ≤ 1 := by
    rw [norm_div, hϖ₀]
    exact (div_le_one hρ₀).mpr hρ_le₀
  have hgres_mem (i : Fin S.D) :
      MvPowerSeries.IsRestricted (fun _ : Fin n => (1 : ℝ))
        (MvPowerSeries.rescale (fun _ : Fin n => c) (g i).1) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun d => ?_) (g i).2
    change ‖‖(MvPowerSeries.rescale (fun _ : Fin n => c) (g i).1).coeff d‖ *
      (d.prod fun _ k => (1 : ℝ) ^ k)‖ ≤ _
    rw [MvPowerSeries.coeff_rescale]
    simp only [one_pow, Finsupp.prod_fun_one, norm_one, mul_one, norm_norm, norm_mul]
    have hprod : ‖d.prod fun _ k => c ^ k‖ ≤ 1 := norm_finsupp_prod_pow_le_one c hc_le d
    calc ‖d.prod fun _ k => c ^ k‖ * ‖MvPowerSeries.coeff d (g i).1‖
        ≤ 1 * ‖MvPowerSeries.coeff d (g i).1‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = ‖MvPowerSeries.coeff d (g i).1‖ := one_mul _
  let gres (i : Fin S.D) : TateAlg M n :=
    ⟨MvPowerSeries.rescale (fun _ : Fin n => c) (g i).1, hgres_mem i⟩
  have hgres_eval (u : Fin n → M) (hu : ∀ k, ‖u k‖ ≤ 1) (i : Fin S.D) :
      tateEval u hu (gres i) = psEval (Gx (coord u) i) (amb.ι Gf.θ) := by
    have h1 := tateEval_rescale_eq c hc_le (g i) u hu (hgres_mem i)
    have hmem0 : coord u ∈ S.fibreBall Gf amb η ρ₀ :=
      ⟨(hcoord_mem u hu).1, fun j => ((hcoord_mem u hu).2 j).trans hρ_le₀⟩
    obtain ⟨hy, hgy⟩ := hg (coord u) hmem0 i
    have heq_arg : (fun k => c * u k) =
        fun k => (coord u (hidx k) - amb.ι (η (hidx k))) / ϖ₀ := by
      ext k
      rw [hcoord_hidx]
      simp [c, mul_comm, add_sub_cancel_left]
      ring
    have hev_congr : ∀ (v₁ v₂ : Fin n → M) (hv₁ : ∀ k, ‖v₁ k‖ ≤ 1) (hv₂ : ∀ k, ‖v₂ k‖ ≤ 1),
        v₁ = v₂ → tateEval v₁ hv₁ (g i) = tateEval v₂ hv₂ (g i) := by
      rintro v _ hv₁ hv₂ rfl; rfl
    exact h1.trans ((hev_congr _ _ _ hy heq_arg).trans hgy)
  -- Define `E_i := substPoly (S.y i) - gres i` and the ideal `I` generated by `I(X)` and `E`.
  let E (i : Fin S.D) : TateAlg M n := substPoly (S.y i) - gres i
  let IX : Ideal (TateAlg M n) :=
    Ideal.span {f : TateAlg M n | ∃ P : MvPolynomial (Fin S.m) 𝔽,
      MvPolynomial.aeval (fun j => amb.ι (η j)) P = 0 ∧ f = substPoly P}
  let IE : Ideal (TateAlg M n) := Ideal.span (Set.range E)
  let I : Ideal (TateAlg M n) := IX ⊔ IE
  -- Every common zero `u` of `I` in the closed unit polydisc is `0`, by (L4).
  have hrad : ∀ k : Fin n, tateX (K := M) k ∈ I.radical := by
    intro k
    refine mem_radical_of_forall_eval I (tateX k) fun u hu hzero => ?_
    have hX_mem : coord u ∈ S.X amb η := by
      intro P hP
      have hfI : substPoly P ∈ I :=
        Ideal.mem_sup_left (Ideal.subset_span ⟨P, hP, rfl⟩)
      have := hzero (substPoly P) hfI
      rwa [hsubst_eval u hu P] at this
    have hE_zero : ∀ i : Fin S.D,
        MvPolynomial.aeval (coord u) (S.y i) = psEval (Gx (coord u) i) (amb.ι Gf.θ) := by
      intro i
      have hiI : E i ∈ I := Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
      have := hzero (E i) hiI
      rw [map_sub, hsubst_eval u hu (S.y i), hgres_eval u hu i, sub_eq_zero] at this
      exact this
    have hmem1 : coord u ∈ S.fibreBall Gf amb η ρ₁ :=
      ⟨(hcoord_mem u hu).1, fun j => ((hcoord_mem u hu).2 j).trans hρ_le₁⟩
    have hcu : coord u = fun j => amb.ι (η j) := hL4 (coord u) hmem1 hX_mem hE_zero
    have huk : u k = 0 := by
      have hk := congrFun hcu (hidx k)
      rw [hcoord_hidx] at hk
      exact mul_eq_zero.mp (add_eq_left.mp hk) |>.resolve_left hϖ_ne
    have hX : (tateX (K := M) k) = ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩ := by
      ext t; simp [tateX, polyToTate]
    rw [hX, tateEval, MvPowerSeries.restrictedEval₂_X, huk]
  -- Pick a uniform exponent `B₀ ≥ 1` with `tateX k ^ B₀ ∈ I` for every `k : Fin n`.
  choose bk hbk using fun k : Fin n => hrad k
  let B₀ : ℕ := max 1 (Finset.univ.sup bk)
  have hB₀_pos : 1 ≤ B₀ := le_max_left _ _
  have hpow_mem (k : Fin n) : tateX (K := M) k ^ B₀ ∈ I := by
    have hle : bk k ≤ B₀ := (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)
    have : tateX (K := M) k ^ B₀ = tateX k ^ bk k * tateX k ^ (B₀ - bk k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [this]
    exact I.mul_mem_right _ (hbk k)
  -- Express each `tateX k ^ B₀ = p_k + ∑_i a_{k,i} * E_i` with `p_k ∈ IX`.
  have hrep : ∀ k : Fin n, ∃ (pk : TateAlg M n) (ak : Fin S.D → TateAlg M n),
      pk ∈ IX ∧ tateX (K := M) k ^ B₀ = pk + ∑ i : Fin S.D, ak i * E i := by
    intro k
    obtain ⟨pk, hpk, qk, hqk, hsum⟩ := Submodule.mem_sup.mp (hpow_mem k)
    have hq_rep : ∃ ak : Fin S.D → TateAlg M n, qk = ∑ i : Fin S.D, ak i * E i := by
      have hq' : qk ∈ Submodule.span (TateAlg M n) (Set.range E) := hqk
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq'
      obtain ⟨c, hc⟩ := hq'
      refine ⟨fun i => c i, ?_⟩
      simpa [Finsupp.sum_fintype, smul_eq_mul] using hc.symm
    obtain ⟨ak, hak⟩ := hq_rep
    exact ⟨pk, ak, hpk, hsum.symm.trans (by rw [hak])⟩
  choose pk ak hpk_mem hrep_eq using hrep
  -- Bound the multipliers `‖ak k i‖` uniformly by `C'`.
  let C' : ℝ := ∑ k : Fin n, ∑ i : Fin S.D, ‖ak k i‖
  have hC'_nonneg : 0 ≤ C' :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => norm_nonneg _
  let C₄ : ℝ := ρ ^ B₀ * C'
  refine ⟨ρ, C₄, B₀, hρ_pos, hρ_le₀, hB₀_pos, fun x hx hxX => ?_⟩
  -- Define `u` with `coord u = x` and `‖u k‖ ≤ 1`.
  let u : Fin n → M := fun k => (x (hidx k) - amb.ι (η (hidx k))) / ϖ
  have hu : ∀ k : Fin n, ‖u k‖ ≤ 1 := fun k => by
    rw [norm_div]
    exact (div_le_one hρ_pos).mpr (hx.2 (hidx k))
  have hcu : coord u = x := by
    ext j
    by_cases hj : j.1 < S.h + 1
    · simp only [coord, dif_pos hj]
      have hmark : S.mark ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [← hmark, hx.1 ⟨j.1, hj⟩, H.pt.marking ⟨j.1, hj⟩]
    · simp only [coord, dif_neg hj]
      have hidx_eq : hidx ⟨j.1 - (S.h + 1), by have := j.2; omega⟩ = j := by
        ext; simp [hidx]; omega
      simp only [u, hidx_eq]
      rw [mul_div_cancel₀ _ hϖ_ne, add_sub_cancel]
  -- Every element of `IX` vanishes at `u`.
  have hIX_zero : ∀ p ∈ IX, tateEval u hu p = 0 := by
    intro p hp
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    obtain ⟨P, hP, rfl⟩ := hq
    rw [hsubst_eval u hu P, hcu]
    exact hxX P hP
  -- Evaluate the Bezout identity at `u` and bound each `‖u k‖ ^ B₀`.
  have hE_sup_nonneg : 0 ≤ ⨆ i : Fin S.D, ‖MvPolynomial.aeval x (S.y i) -
      psEval (Gx x i) (amb.ι Gf.θ)‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hE_bdd : BddAbove (Set.range fun i : Fin S.D =>
      ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have huk_bound : ∀ k : Fin n, ‖u k‖ ^ B₀ ≤
      C' * ⨆ i : Fin S.D, ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ := by
    intro k
    have hev := congrArg (tateEval u hu) (hrep_eq k)
    have hX : (tateX (K := M) k) = ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_X _ k⟩ := by
      ext t; simp [tateX, polyToTate]
    rw [map_pow, hX, tateEval, MvPowerSeries.restrictedEval₂_X, map_add] at hev
    rw [show MvPowerSeries.restrictedEval₂ (RingHom.id M) u (fun _ => le_rfl) hu (pk k) =
        tateEval u hu (pk k) from rfl, hIX_zero (pk k) (hpk_mem k), zero_add, map_sum] at hev
    rw [← norm_pow, hev]
    calc ‖∑ i : Fin S.D, tateEval u hu (ak k i * E i)‖
        ≤ ∑ i : Fin S.D, ‖tateEval u hu (ak k i * E i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin S.D, ‖ak k i‖ *
            (⨆ j : Fin S.D, ‖MvPolynomial.aeval x (S.y j) - psEval (Gx x j) (amb.ι Gf.θ)‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_mul, norm_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
          · exact MvPowerSeries.norm_restrictedEval₂_le (RingHom.id M) u
              (fun _ => le_rfl) hu (ak k i)
          · rw [map_sub, hsubst_eval u hu (S.y i), hgres_eval u hu i, hcu]
            exact le_ciSup hE_bdd i
      _ = (∑ i : Fin S.D, ‖ak k i‖) *
            (⨆ j : Fin S.D, ‖MvPolynomial.aeval x (S.y j) - psEval (Gx x j) (amb.ι Gf.θ)‖) := by
          rw [← Finset.sum_mul]
      _ ≤ C' * ⨆ j : Fin S.D, ‖MvPolynomial.aeval x (S.y j) - psEval (Gx x j) (amb.ι Gf.θ)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hE_sup_nonneg
          exact Finset.single_le_sum (f := fun k => ∑ i : Fin S.D, ‖ak k i‖)
            (fun k' _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ k)
  -- Translate from `‖u k‖` back to `‖x j - η j‖ = ρ * ‖u k‖`.
  have hj_bound : ∀ j : Fin S.m,
      ‖x j - amb.ι (η j)‖ ^ B₀ ≤
        C₄ * ⨆ i : Fin S.D, ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ := by
    intro j
    by_cases hj : j.1 < S.h + 1
    · have hmark : S.mark ⟨j.1, hj⟩ = j := Fin.ext rfl
      rw [← hmark, hx.1 ⟨j.1, hj⟩, H.pt.marking ⟨j.1, hj⟩, sub_self, norm_zero,
        zero_pow (by omega : B₀ ≠ 0)]
      exact mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) hC'_nonneg) hE_sup_nonneg
    · let k : Fin n := ⟨j.1 - (S.h + 1), by have := j.2; omega⟩
      have hidx_eq : hidx k = j := by ext; simp [hidx, k]; omega
      have hnorm_eq : ‖x j - amb.ι (η j)‖ = ρ * ‖u k‖ := by
        rw [← hidx_eq]
        simp only [u, norm_div, ρ]
        exact (mul_div_cancel₀ _ hρ_pos.ne').symm
      rw [hnorm_eq, mul_pow]
      calc ρ ^ B₀ * ‖u k‖ ^ B₀
          ≤ ρ ^ B₀ * (C' * ⨆ i : Fin S.D,
              ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖) :=
            mul_le_mul_of_nonneg_left (huk_bound k) (pow_nonneg hρ_pos.le _)
        _ = C₄ * ⨆ i : Fin S.D,
              ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ := by
            simp [C₄, mul_assoc]
  have hsup_le : ⨆ j : Fin S.m, ‖x j - amb.ι (η j)‖ ≤
      (C₄ * ⨆ i : Fin S.D, ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖) ^
        (1 / (B₀ : ℝ)) := by
    have : Nonempty (Fin S.m) := ⟨⟨0, by have := S.hm; omega⟩⟩
    refine ciSup_le fun j => ?_
    have hnonneg : 0 ≤ C₄ * ⨆ i : Fin S.D,
        ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ :=
      mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) hC'_nonneg) hE_sup_nonneg
    have := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hj_bound j)
      (by positivity : 0 ≤ 1 / (B₀ : ℝ))
    simpa [Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega : B₀ ≠ 0), one_div] using this
  have hnonneg_rhs : 0 ≤ C₄ * ⨆ i : Fin S.D,
      ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ :=
    mul_nonneg (mul_nonneg (pow_nonneg hρ_pos.le _) hC'_nonneg) hE_sup_nonneg
  calc (⨆ j : Fin S.m, ‖x j - amb.ι (η j)‖) ^ B₀
      ≤ ((C₄ * ⨆ i : Fin S.D,
            ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖) ^
          (1 / (B₀ : ℝ))) ^ B₀ :=
        pow_le_pow_left₀ (Real.iSup_nonneg fun _ => norm_nonneg _) hsup_le B₀
    _ = C₄ * ⨆ i : Fin S.D,
          ‖MvPolynomial.aeval x (S.y i) - psEval (Gx x i) (amb.ι Gf.θ)‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg_rhs,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : B₀ ≠ 0)), Real.rpow_one]

end DenisAxSchanuel
