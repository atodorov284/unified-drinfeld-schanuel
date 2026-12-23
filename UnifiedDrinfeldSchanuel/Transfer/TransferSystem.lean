module

public import UnifiedDrinfeldSchanuel.Transfer.Germ
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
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
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Transfer, part 2: X5 generic helpers and the transfer system (X5-X6)

Second part of the transfer development, split from `Transfer/Main.lean`: the generic analytic
helpers over a complete ultrametric field (X5b, X5c) and the `TransferSystem` section with the
lemmas `transferSystem_L1`-`transferSystem_L4` and `transferSystem_funIndep`. Continued in
`Transfer/Main.lean`.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped RatFunc
open scoped IntermediateField.algebraAdjoinAdjoin

universe u

variable {Fq : Type*} [Field Fq] [Fintype Fq]


/-! ### X5b/X5c generic analytic helpers (complete ultrametric field `M`, no Drinfeld data)

Statement-first split of X5b `transferSystem_L2` and X5c `transferSystem_L4`
(sonnet-x5). The helpers in this block hold over an arbitrary complete ultrametric field and
are the `M`-level counterparts of E3, E4b, E4c and of the evaluated-column identity. -/

section X5Generic

/-- Index of `θ` in `Fin S.m` (cast of `tIdxθ`). -/
def x5ThIdx {𝔽 : Type} [Field 𝔽] (S : FrobSystem 𝔽) {H g n m' : ℕ}
    (hm : S.m = 1 + (0 + H) + g + n + m') : Fin S.m := Fin.cast hm.symm (tIdxθ H g n m')

/-- Index of `γ_l` in `Fin S.m`. -/
def x5GaIdx {𝔽 : Type} [Field 𝔽] (S : FrobSystem 𝔽) {H g n m' : ℕ}
    (hm : S.m = 1 + (0 + H) + g + n + m') (l : Fin g) : Fin S.m :=
  Fin.cast hm.symm (tIdxγ H g n m' l)

/-- Index of the input coordinate `u_i` in `Fin S.m`. -/
def x5UIdx {𝔽 : Type} [Field 𝔽] (S : FrobSystem 𝔽) {H g n m' : ℕ}
    (hm : S.m = 1 + (0 + H) + g + n + m') (i : Fin n) : Fin S.m :=
  Fin.cast hm.symm (tIdxU H g n m' i)

/-- Index of the observation coordinate `k` in `Fin S.m`. -/
def x5ObsIdx {𝔽 : Type} [Field 𝔽] (S : FrobSystem 𝔽) {H g n m' : ℕ}
    (hm : S.m = 1 + (0 + H) + g + n + m') (k : Fin m') : Fin S.m :=
  Fin.cast hm.symm (tIdxObs H g n m' k)

variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]

/-- The functional series `b ↦ binom(b+a, a) · (∑ₘ c (b+a) m u^{Q^m})^N` (the shape of
`Family.funColM`). -/
noncomputable def x5Fun (Q N a : ℕ) (c : ℕ → ℕ → M) (u : M) : PowerSeries M :=
  PowerSeries.mk fun b => (((b + a).choose a : ℕ) : M) * addConst Q (c (b + a)) u ^ N

/-- Additivity of an entire additive series in characteristic `p` (`Q = p^s`). -/
theorem x5_addConst_add (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (a : ℕ → M)
    (hent : ∀ R : ℝ, Summable fun m => ‖a m‖ * R ^ (Q ^ m)) (x y : M) :
    addConst Q a (x + y) = addConst Q a x + addConst Q a y := by
  obtain ⟨s, -, rfl⟩ := hQp
  have hsum : ∀ z : M, Summable fun m => a m * z ^ ((p ^ s) ^ m) := by
    intro z
    refine Summable.of_norm ?_
    refine (hent ‖z‖).congr fun m => ?_
    simp [norm_mul, norm_pow]
  have hpow : ∀ m, (x + y) ^ ((p ^ s) ^ m) = x ^ ((p ^ s) ^ m) + y ^ ((p ^ s) ^ m) := by
    intro m
    rw [← pow_mul, add_pow_char_pow x y p (s * m), pow_mul]
  unfold addConst
  simp only [hpow, mul_add]
  exact Summable.tsum_add (hsum x) (hsum y)

section X5bLogHelpers
open Finset

/-- Helpers for `x5b_log_exists` (sonnet-x5b). -/
theorem x5_pow_sub_pow_le {x y : M} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hR : 0 ≤ R) (N : ℕ) : ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * R ^ (N - 1) := by
  have hfactor : x ^ N - y ^ N =
      (x - y) * ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) :=
    ((Commute.all x y).mul_geom_sum₂ N).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact pow_nonneg hR 0
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR _) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow]
    have hxi : ‖x‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
    have hyi : ‖y‖ ^ (N - 1 - i) ≤ R ^ (N - 1 - i) :=
      pow_le_pow_left₀ (norm_nonneg _) hy (N - 1 - i)
    refine (mul_le_mul hxi hyi (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)).trans ?_
    rw [← pow_add]
    have hexp : i + (N - 1 - i) = N - 1 := by omega
    rw [hexp]

theorem x5_frob_hasSum (p : ℕ) [Fact p.Prime] [CharP M p] (s : ℕ) {ι : Type*} {f : ι → M} {S : M}
    (h : HasSum f S) : HasSum (fun i => f i ^ (p ^ s)) (S ^ (p ^ s)) := by
  have hfe : (⇑(iterateFrobenius M p s)) = fun x : M => x ^ (p ^ s) :=
    funext fun x => by simp [iterateFrobenius_def]
  have hc : Continuous (iterateFrobenius M p s) := by
    rw [hfe]; exact continuous_pow _
  have := h.map (iterateFrobenius M p s : M →+ M) hc
  have h2 : ((iterateFrobenius M p s : M →+ M) ∘ f) = fun i => f i ^ (p ^ s) := by
    funext i; exact by simp [iterateFrobenius_def]
  rw [show ((iterateFrobenius M p s : M →+ M)) S = S ^ (p ^ s) from by simp [iterateFrobenius_def]] at this
  rwa [h2] at this

theorem x5_antidiag_tsum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : ℕ × ℕ → E) (hT : Summable T) :
    Summable (fun k => ∑ x ∈ antidiagonal k, T x) ∧
      ∑' k, ∑ x ∈ antidiagonal k, T x = ∑' x, T x := by
  have h1 : Summable (fun x : (Σ n : ℕ, antidiagonal n) => T (x.2 : ℕ × ℕ)) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff (f := T)).mpr hT
  have h2 : ∀ k, Summable (fun x : (antidiagonal k : Finset (ℕ × ℕ)) => T x.1) :=
    fun k => (hasSum_fintype _).summable
  have e : ∀ k, ∑ x ∈ antidiagonal k, T x = ∑' x : (antidiagonal k : Finset (ℕ × ℕ)), T x.1 := fun k => by
    rw [tsum_fintype]; exact (Finset.sum_coe_sort (antidiagonal k) T).symm
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    exact h1.sigma' h2
  · simp_rw [e]
    rw [← h1.tsum_sigma' h2]
    exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (f := T))


theorem x5_tsum_norm_le {f : ℕ → M} (hf : Summable f) {B : ℝ} (h : ∀ m, ‖f m‖ ≤ B) :
    ‖∑' m, f m‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  have ht := (continuous_norm.tendsto _).comp hf.hasSum.tendsto_sum_nat
  refine le_of_tendsto' ht fun n => ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => h i

theorem x5_norm_add_eq {x y : M} (h : ‖y‖ ≤ (1 / 2) * ‖x‖) : ‖x + y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    have : ‖y‖ ≤ 0 := by simpa using h
    have : y = 0 := norm_le_zero_iff.mp this
    simp [this]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlt : ‖y‖ < ‖x‖ := by linarith
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt)]
    exact max_eq_left hlt.le

/-- The inverse coefficients: `ℓ₀ = 1`, `ℓ_{k+1} = -∑_{i ≤ k} a_{i+1} ℓ_{k-i}^{Q^{i+1}}`. -/
noncomputable def x5LogCoeff (Q : ℕ) (a : ℕ → M) : ℕ → M
  | 0 => 1
  | (k + 1) => -∑ i ∈ Finset.range (k + 1), a (i + 1) * x5LogCoeff Q a (k - i) ^ (Q ^ (i + 1))
decreasing_by omega

theorem x5LogCoeff_antidiag (Q : ℕ) (a : ℕ → M) (ha0 : a 0 = 1) (k : ℕ) :
    ∑ x ∈ antidiagonal k, a x.1 * x5LogCoeff Q a x.2 ^ (Q ^ x.1) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [x5LogCoeff, ha0]
  | succ k =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [pow_zero, pow_one, ha0, one_mul, Nat.succ_ne_zero, if_false]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [x5LogCoeff]
    simp

theorem x5LogCoeff_bound (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → M) (ha0 : a 0 = 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ : ∀ m, ∑ i ∈ Finset.range m, ‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1) ≤ 1) :
    ∀ k, ‖x5LogCoeff Q a k‖ * ρ ^ (Q ^ k - 1) ≤ (1 / 2) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [x5LogCoeff]
    | succ k =>
      have hrec : ‖x5LogCoeff Q a (k + 1)‖ ≤
          ∑ i ∈ Finset.range (k + 1), ‖a (i + 1)‖ * ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1)) := by
        rw [x5LogCoeff, norm_neg]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_pow]
      have hQpos : 0 < Q := by omega
      have hterm : ∀ i ∈ Finset.range (k + 1),
          ‖a (i + 1)‖ * ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1)) * ρ ^ (Q ^ (k + 1) - 1) ≤
            (‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1)) * (1 / 2) ^ (k + 1) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hA : 1 ≤ Q ^ (i + 1) := Nat.one_le_pow _ _ hQpos
        have hB : 1 ≤ Q ^ (k - i) := Nat.one_le_pow _ _ hQpos
        have hAB : Q ^ (k + 1) = Q ^ (i + 1) * Q ^ (k - i) := by
          rw [← pow_add]; congr 1; omega
        have hexp : Q ^ (k + 1) - 1 = (Q ^ (i + 1) - 1) + (Q ^ (k - i) - 1) * Q ^ (i + 1) := by
          rw [hAB]
          obtain ⟨A, hA'⟩ : ∃ A, Q ^ (i + 1) = A + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hA).symm⟩
          obtain ⟨B, hB'⟩ : ∃ B, Q ^ (k - i) = B + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hB).symm⟩
          rw [hA', hB']
          simp only [Nat.add_sub_cancel]
          have : (A + 1) * (B + 1) = A + B * (A + 1) + 1 := by ring
          omega
        have hih := ih (k - i) (by omega)
        set t : ℝ := ‖x5LogCoeff Q a (k - i)‖ * ρ ^ (Q ^ (k - i) - 1) with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ (1 / 2) ^ (k - i) := hih
        have h1 : (1 / 2 : ℝ) ^ (k - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have htN : t ^ (Q ^ (i + 1)) ≤ t :=
          pow_le_of_le_one ht0 (ht1.trans h1) (by omega)
        have e1 : ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1)) * ρ ^ (Q ^ (k + 1) - 1) =
            ρ ^ (Q ^ (i + 1) - 1) * t ^ (Q ^ (i + 1)) := by
          rw [hexp, pow_add, ht, mul_pow, ← pow_mul]
          ring
        have e2 : (1 / 2 : ℝ) ^ (k - i) = 2 ^ (i + 1) * (1 / 2) ^ (k + 1) := by
          have : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ (k - i) * (1 / 2) ^ (i + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this, mul_comm ((1 / 2 : ℝ) ^ (k - i)), ← mul_assoc, ← mul_pow]
          norm_num
        calc ‖a (i + 1)‖ * ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1)) * ρ ^ (Q ^ (k + 1) - 1)
            = ‖a (i + 1)‖ * (ρ ^ (Q ^ (i + 1) - 1) * t ^ (Q ^ (i + 1))) := by
              rw [mul_assoc, e1]
          _ ≤ ‖a (i + 1)‖ * (ρ ^ (Q ^ (i + 1) - 1) * (1 / 2) ^ (k - i)) := by
              gcongr
              exact htN.trans ht1
          _ = (‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1)) * (1 / 2) ^ (k + 1) := by
              rw [e2]; ring
      calc ‖x5LogCoeff Q a (k + 1)‖ * ρ ^ (Q ^ (k + 1) - 1)
          ≤ (∑ i ∈ Finset.range (k + 1), ‖a (i + 1)‖ * ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1))) *
              ρ ^ (Q ^ (k + 1) - 1) :=
            mul_le_mul_of_nonneg_right hrec (by positivity)
        _ = ∑ i ∈ Finset.range (k + 1),
              ‖a (i + 1)‖ * ‖x5LogCoeff Q a (k - i)‖ ^ (Q ^ (i + 1)) * ρ ^ (Q ^ (k + 1) - 1) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1)) * (1 / 2) ^ (k + 1) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (k + 1), ‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1)) *
              (1 / 2) ^ (k + 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 / 2) ^ (k + 1) := mul_le_mul_of_nonneg_right (hρ _) (by positivity)
        _ = (1 / 2) ^ (k + 1) := one_mul _

theorem x5b_comp_formula (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (c ℓ : ℕ → M)
    (hc : ∀ R : ℝ, Summable fun m => ‖c m‖ * R ^ (Q ^ m)) (ρ : ℝ) (hρ : 0 < ρ)
    (hℓ : Summable fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) :
    Summable (fun k => ‖∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ (Q ^ x.1)‖ * ρ ^ (Q ^ k)) ∧
    ∀ w, ‖w‖ ≤ ρ → addConst Q c (addConst Q ℓ w) =
      addConst Q (fun k => ∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ (Q ^ x.1)) w := by
  obtain ⟨s, hs, rfl⟩ := hQp
  have hQpos : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  set sm : ℕ → ℝ := fun m => ‖ℓ m‖ * ρ ^ ((p ^ s) ^ m) with hsm
  have hsm0 : ∀ m, 0 ≤ sm m := fun m => by positivity
  set S' : ℝ := (∑' m, sm m) + 1 with hS'
  have hS'pos : 0 < S' := by
    have : 0 ≤ ∑' m, sm m := tsum_nonneg hsm0
    linarith
  have hsmle : ∀ m, sm m ≤ S' := fun m => by
    have := hℓ.le_tsum m (fun j _ => hsm0 j)
    linarith
  have hQnpos : ∀ n, 0 < (p ^ s) ^ n := fun n => pow_pos hQpos n
  set F : ℕ × ℕ → ℝ := fun x => ‖c x.1‖ * (sm x.2) ^ ((p ^ s) ^ x.1) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by simp only [hF]; have := hsm0 x.2; positivity
  have hG : Summable (fun n => ‖c n‖ * S' ^ ((p ^ s) ^ n - 1)) := by
    refine ((hc S').mul_right S'⁻¹).congr fun n => ?_
    have : S' ^ ((p ^ s) ^ n) = S' ^ ((p ^ s) ^ n - 1) * S' := by
      rw [← pow_succ]; congr 1; have := hQnpos n; omega
    rw [this]; field_simp
  have hFb : ∀ x : ℕ × ℕ, F x ≤ (‖c x.1‖ * S' ^ ((p ^ s) ^ x.1 - 1)) * sm x.2 := by
    intro x
    simp only [hF]
    have hN := hQnpos x.1
    have e : (sm x.2) ^ ((p ^ s) ^ x.1) = (sm x.2) ^ ((p ^ s) ^ x.1 - 1) * sm x.2 := by
      rw [← pow_succ]; congr 1; omega
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hsm0 _)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact pow_le_pow_left₀ (hsm0 _) (hsmle _) _
  have hFs : Summable F :=
    Summable.of_nonneg_of_le hF0 hFb
      (Summable.mul_of_nonneg (f := fun n => ‖c n‖ * S' ^ ((p ^ s) ^ n - 1)) (g := sm) hG hℓ
        (fun n => by positivity) hsm0)
  have gen : ∀ (a r : ℝ) (N K : ℕ), (a * r ^ K) ^ N = a ^ N * r ^ (N * K) := by
    intro a r N K; rw [mul_pow, ← pow_mul, mul_comm K N]
  have hFeq : ∀ x : ℕ × ℕ, F x = ‖c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)‖ * ρ ^ ((p ^ s) ^ (x.1 + x.2)) := by
    intro x
    simp only [hF, hsm, norm_mul, norm_pow]
    rw [gen, pow_add, ← mul_assoc]
  have hTb : ∀ (w : M), ‖w‖ ≤ ρ → ∀ x : ℕ × ℕ,
      ‖c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1) * w ^ ((p ^ s) ^ (x.1 + x.2))‖ ≤ F x := by
    intro w hw x
    rw [hFeq, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have hd : ∀ k, ‖∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)‖ * ρ ^ ((p ^ s) ^ k) ≤
      ∑ x ∈ antidiagonal k, F x := by
    intro k
    calc ‖∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)‖ * ρ ^ ((p ^ s) ^ k)
        ≤ (∑ x ∈ antidiagonal k, ‖c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)‖) * ρ ^ ((p ^ s) ^ k) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ x ∈ antidiagonal k, ‖c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)‖ * ρ ^ ((p ^ s) ^ k) :=
          Finset.sum_mul _ _ _
      _ = ∑ x ∈ antidiagonal k, F x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hFeq, (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => by positivity) hd ?_
    exact (x5_antidiag_tsum F hFs).1
  · intro w hw
    have hTs : Summable (fun x : ℕ × ℕ => c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1) * w ^ ((p ^ s) ^ (x.1 + x.2))) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hTb w hw x) hFs)
    have hlsum : Summable (fun m => ℓ m * w ^ ((p ^ s) ^ m)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hℓ)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
    have hinner : ∀ n, HasSum (fun m => c n * ℓ m ^ ((p ^ s) ^ n) * w ^ ((p ^ s) ^ (n + m)))
        (c n * (addConst (p ^ s) ℓ w) ^ ((p ^ s) ^ n)) := by
      intro n
      have h0 := hlsum.hasSum
      have h1 := x5_frob_hasSum p (s * n) h0
      have e1 : (p ^ s) ^ n = p ^ (s * n) := by rw [pow_mul]
      have h2 := h1.mul_left (c n)
      rw [← e1] at h2
      have key : ∀ m, c n * ℓ m ^ ((p ^ s) ^ n) * w ^ ((p ^ s) ^ (n + m)) =
          c n * (ℓ m * w ^ ((p ^ s) ^ m)) ^ ((p ^ s) ^ n) := by
        intro m
        have : w ^ ((p ^ s) ^ (n + m)) = (w ^ ((p ^ s) ^ m)) ^ ((p ^ s) ^ n) := by
          rw [pow_add]; exact pow_mul' w _ _
        rw [this, mul_pow]; ring
      simp only [key]
      exact h2
    calc addConst (p ^ s) c (addConst (p ^ s) ℓ w)
        = ∑' n, c n * (addConst (p ^ s) ℓ w) ^ ((p ^ s) ^ n) := rfl
      _ = ∑' n, ∑' m, c n * ℓ m ^ ((p ^ s) ^ n) * w ^ ((p ^ s) ^ (n + m)) :=
          tsum_congr fun n => ((hinner n).tsum_eq).symm
      _ = ∑' x : ℕ × ℕ, c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1) * w ^ ((p ^ s) ^ (x.1 + x.2)) :=
          (hTs.tsum_prod' (fun n => hTs.prod_factor n)).symm
      _ = ∑' k, ∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1) * w ^ ((p ^ s) ^ (x.1 + x.2)) :=
          (x5_antidiag_tsum _ hTs).2.symm
      _ = addConst (p ^ s) (fun k => ∑ x ∈ antidiagonal k, c x.1 * ℓ x.2 ^ ((p ^ s) ^ x.1)) w := by
          unfold addConst
          refine tsum_congr fun k => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

theorem x5b_comp_addConst_aux (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (c ℓ : ℕ → M)
    (hc : ∀ R : ℝ, Summable fun m => ‖c m‖ * R ^ (Q ^ m)) (ρ : ℝ) (hρ : 0 < ρ)
    (hℓ : Summable fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) :
    ∃ d : ℕ → M, Summable (fun m => ‖d m‖ * ρ ^ (Q ^ m)) ∧
      ∀ w, ‖w‖ ≤ ρ → addConst Q c (addConst Q ℓ w) = addConst Q d w :=
  ⟨_, (x5b_comp_formula p Q hQp c ℓ hc ρ hρ hℓ).1, (x5b_comp_formula p Q hQp c ℓ hc ρ hρ hℓ).2⟩

theorem x5b_log_exists_aux (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (a : ℕ → M) (ha0 : a 0 = 1)
    (hent : ∀ R : ℝ, Summable fun m => ‖a m‖ * R ^ (Q ^ m)) :
    ∃ (ρ : ℝ) (ℓ : ℕ → M), 0 < ρ ∧ ρ ≤ 1 ∧ ℓ 0 = 1 ∧
      Summable (fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) ∧
      (∀ w, ‖w‖ ≤ ρ → ‖addConst Q ℓ w‖ = ‖w‖ ∧ addConst Q a (addConst Q ℓ w) = w) ∧
      (∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖addConst Q ℓ w - addConst Q ℓ w'‖ = ‖w - w'‖) := by
  have hQp' := hQp
  obtain ⟨s, hs, hQ⟩ := hQp
  have hQ2 : 2 ≤ Q := by
    have hp := (Fact.out : p.Prime).one_lt
    have : 1 < p ^ s := Nat.one_lt_pow (by omega) hp
    omega
  have hQpos : 0 < Q := by omega
  have hsa : Summable fun n => ‖a n‖ := by simpa using hent 1
  set C : ℝ := ∑' n, ‖a n‖ with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun n => norm_nonneg _
  set ρ : ℝ := 1 / (2 * (C + 1)) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : 2 * ρ * (C + 1) = 1 := by rw [hρdef]; field_simp
  have hρh : ρ ≤ 1 / 2 := by
    rw [hρdef]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hsum : ∀ m, ∑ i ∈ Finset.range m, ‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1) ≤ 1 := by
    intro m
    have hterm : ∀ i ∈ Finset.range m,
        ‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1) ≤ (2 * ρ) * ‖a (i + 1)‖ := by
      intro i _
      have hlt : i + 1 < Q ^ (i + 1) := Nat.lt_pow_self (by omega)
      have h1 : ρ ^ (Q ^ (i + 1) - 1) ≤ ρ ^ (i + 1) :=
        pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      have h2 : (2 * ρ) ^ (i + 1) ≤ 2 * ρ :=
        pow_le_of_le_one (by positivity) (by linarith) (by omega)
      calc ‖a (i + 1)‖ * ρ ^ (Q ^ (i + 1) - 1) * 2 ^ (i + 1)
          ≤ ‖a (i + 1)‖ * ρ ^ (i + 1) * 2 ^ (i + 1) := by gcongr
        _ = ‖a (i + 1)‖ * (2 * ρ) ^ (i + 1) := by rw [mul_pow]; ring
        _ ≤ ‖a (i + 1)‖ * (2 * ρ) := by gcongr
        _ = (2 * ρ) * ‖a (i + 1)‖ := mul_comm _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsh : ∑ i ∈ Finset.range m, ‖a (i + 1)‖ ≤ C := by
      have h1 : ∑ i ∈ Finset.range (m + 1), ‖a i‖ ≤ C :=
        hsa.sum_le_tsum _ (fun i _ => norm_nonneg _)
      rw [Finset.sum_range_succ'] at h1
      have := norm_nonneg (a 0)
      linarith
    calc 2 * ρ * ∑ i ∈ Finset.range m, ‖a (i + 1)‖ ≤ 2 * ρ * C :=
          mul_le_mul_of_nonneg_left hsh (by positivity)
      _ ≤ 2 * ρ * (C + 1) := by nlinarith
      _ = 1 := hρ2
  have hb := x5LogCoeff_bound Q hQ2 a ha0 ρ hρ0 hsum
  set ℓ := x5LogCoeff Q a with hℓdef
  have hℓ0 : ℓ 0 = 1 := by simp [hℓdef, x5LogCoeff]
  -- key pointwise bound
  have hpowQ : ∀ m, 1 ≤ Q ^ m := fun m => Nat.one_le_pow _ _ hQpos
  have hℓρ : ∀ m, ‖ℓ m‖ * ρ ^ (Q ^ m) = ρ * (‖ℓ m‖ * ρ ^ (Q ^ m - 1)) := by
    intro m
    have : ρ ^ (Q ^ m) = ρ * ρ ^ (Q ^ m - 1) := by
      rw [← pow_succ']; congr 1; have := hpowQ m; omega
    rw [this]; ring
  have hsumℓ : Summable fun m => ‖ℓ m‖ * ρ ^ (Q ^ m) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((summable_geometric_two.mul_left ρ))
    rw [hℓρ]
    exact mul_le_mul_of_nonneg_left (by simpa using hb m) hρ0.le
  have hwN : ∀ (w : M), ‖w‖ ≤ ρ → ∀ N : ℕ, 1 ≤ N → ‖w‖ ^ N ≤ ρ ^ (N - 1) * ‖w‖ := by
    intro w hw N hN
    have : ‖w‖ ^ N = ‖w‖ ^ (N - 1) * ‖w‖ := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have hlsum : ∀ w : M, ‖w‖ ≤ ρ → Summable fun m => ℓ m * w ^ (Q ^ m) := by
    intro w hw
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsumℓ)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have htail : ∀ w : M, ‖w‖ ≤ ρ → Summable fun m => ℓ (m + 1) * w ^ (Q ^ (m + 1)) :=
    fun w hw => (summable_nat_add_iff 1).mpr (hlsum w hw)
  have hsplit : ∀ w : M, ‖w‖ ≤ ρ →
      addConst Q ℓ w = w + ∑' m, ℓ (m + 1) * w ^ (Q ^ (m + 1)) := by
    intro w hw
    unfold addConst
    rw [(hlsum w hw).tsum_eq_zero_add]
    simp [hℓ0]
  have htb : ∀ m, ‖ℓ (m + 1)‖ * ρ ^ (Q ^ (m + 1) - 1) ≤ 1 / 2 := by
    intro m
    have := hb (m + 1)
    refine this.trans ?_
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  refine ⟨ρ, ℓ, hρ0, hρ1, hℓ0, hsumℓ, ?_, ?_⟩
  · intro w hw
    have hnorm : ‖addConst Q ℓ w‖ = ‖w‖ := by
      rw [hsplit w hw]
      refine x5_norm_add_eq ?_
      refine (x5_tsum_norm_le (htail w hw) (B := (1 / 2) * ‖w‖) fun m => ?_)
      rw [norm_mul, norm_pow]
      calc ‖ℓ (m + 1)‖ * ‖w‖ ^ (Q ^ (m + 1))
          ≤ ‖ℓ (m + 1)‖ * (ρ ^ (Q ^ (m + 1) - 1) * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hwN w hw _ (hpowQ _)) (norm_nonneg _)
        _ = (‖ℓ (m + 1)‖ * ρ ^ (Q ^ (m + 1) - 1)) * ‖w‖ := by ring
        _ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right (htb m) (norm_nonneg _)
    refine ⟨hnorm, ?_⟩
    have hform := x5b_comp_formula p Q hQp' a ℓ hent ρ hρ0 hsumℓ
    rw [hform.2 w hw]
    unfold addConst
    rw [tsum_eq_single 0]
    · have := x5LogCoeff_antidiag Q a ha0 0
      simp only [hℓdef]
      simp at this ⊢
      rw [this]; simp
    · intro k hk
      have := x5LogCoeff_antidiag Q a ha0 k
      simp only [hℓdef]
      rw [this, if_neg hk]; simp
  · intro w w' hw hw'
    have hs1 := htail w hw
    have hs2 := htail w' hw'
    have heq : addConst Q ℓ w - addConst Q ℓ w' =
        (w - w') + ∑' m, ℓ (m + 1) * (w ^ (Q ^ (m + 1)) - w' ^ (Q ^ (m + 1))) := by
      rw [hsplit w hw, hsplit w' hw']
      have : ∑' m, ℓ (m + 1) * (w ^ (Q ^ (m + 1)) - w' ^ (Q ^ (m + 1))) =
          (∑' m, ℓ (m + 1) * w ^ (Q ^ (m + 1))) - ∑' m, ℓ (m + 1) * w' ^ (Q ^ (m + 1)) := by
        rw [← hs1.tsum_sub hs2]
        exact tsum_congr fun m => by ring
      rw [this]; ring
    rw [heq]
    refine x5_norm_add_eq ?_
    refine x5_tsum_norm_le ((hs1.sub hs2).congr fun m => by ring) (B := (1 / 2) * ‖w - w'‖) fun m => ?_
    rw [norm_mul]
    calc ‖ℓ (m + 1)‖ * ‖w ^ (Q ^ (m + 1)) - w' ^ (Q ^ (m + 1))‖
        ≤ ‖ℓ (m + 1)‖ * (‖w - w'‖ * ρ ^ (Q ^ (m + 1) - 1)) :=
          mul_le_mul_of_nonneg_left (x5_pow_sub_pow_le hw hw' hρ0.le _) (norm_nonneg _)
      _ = (‖ℓ (m + 1)‖ * ρ ^ (Q ^ (m + 1) - 1)) * ‖w - w'‖ := by ring
      _ ≤ (1 / 2) * ‖w - w'‖ := mul_le_mul_of_nonneg_right (htb m) (norm_nonneg _)

end X5bLogHelpers

/-- **X5b-G1** (E3 transported to `M`, plus additivity of the inverse). For an entire additive
series `e(z) = ∑ aₘ z^{Q^m}` with `a₀ = 1` over a complete ultrametric field of characteristic `p`,
`Q = p^s`, there is a small radius `ρ` and an additive series `ℓ` (`log`, summable at `ρ`) with
`e (ℓ w) = w`, both `e` and `ℓ` isometric on the closed `ρ`-disc.
Proof route: E3 `exists_local_isometry` (the proof uses only `∑‖aₘ‖ < ∞`, `a₀ = 1`, ultrametric
estimate `‖x^N - y^N‖ ≤ ‖x - y‖ ρ^{N-1}`), the inverse of the formal additive series is again an
additive series obtained by the Banach fixed point `ℓ = id - ∑_{m ≥ 1} aₘ ℓ^{Q^m}` (twisted
convolution coefficients, summable for small `ρ`). -/
theorem x5b_log_exists (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (a : ℕ → M) (ha0 : a 0 = 1)
    (hent : ∀ R : ℝ, Summable fun m => ‖a m‖ * R ^ (Q ^ m)) :
    ∃ (ρ : ℝ) (ℓ : ℕ → M), 0 < ρ ∧ ρ ≤ 1 ∧ ℓ 0 = 1 ∧
      Summable (fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) ∧
      (∀ w, ‖w‖ ≤ ρ → ‖addConst Q ℓ w‖ = ‖w‖ ∧ addConst Q a (addConst Q ℓ w) = w) ∧
      (∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖addConst Q ℓ w - addConst Q ℓ w'‖ = ‖w - w'‖) := by
  exact x5b_log_exists_aux p Q hQp a ha0 hent

section X5bFunHelpers

/-- Bounds for one additive series with coefficients `c m` decaying like `aa m * qi^{(b+1)Q^m}`. -/
theorem x5_funA_bounds (Q : ℕ) (hQ : 2 ≤ Q) (qi : ℝ) (hqi0 : 0 ≤ qi) (hqi1 : qi ≤ 1)
    (aa : ℕ → ℝ) (haa0 : ∀ m, 0 ≤ aa m) (haa : ∀ R : ℝ, Summable fun m => aa m * R ^ (Q ^ m))
    (R : ℝ) (hR : 0 ≤ R) (c : ℕ → M) (b : ℕ)
    (hc : ∀ m, ‖c m‖ ≤ aa m * qi ^ ((b + 1) * Q ^ m)) :
    (∀ u : M, ‖u‖ ≤ R →
      ‖addConst Q c u‖ ≤ (∑' m, aa m * (max R 1) ^ (Q ^ m)) * qi ^ (b + 1)) ∧
    (∀ u v : M, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖addConst Q c u - addConst Q c v‖ ≤
        (∑' m, aa m * (max R 1) ^ (Q ^ m)) * qi ^ (b + 1) * ‖u - v‖) := by
  have hQpos : 0 < Q := by omega
  set S : ℝ := max R 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := by linarith
  have hRS : R ≤ S := le_max_left _ _
  set C : ℝ := ∑' m, aa m * S ^ (Q ^ m) with hC
  have hsumS := haa S
  have hqle : ∀ m, qi ^ ((b + 1) * Q ^ m) ≤ qi ^ (b + 1) := fun m =>
    pow_le_pow_of_le_one hqi0 hqi1 (Nat.le_mul_of_pos_right _ (pow_pos hQpos _))
  have hg : HasSum (fun m => aa m * S ^ (Q ^ m) * qi ^ (b + 1)) (C * qi ^ (b + 1)) :=
    hsumS.hasSum.mul_right _
  have hterm : ∀ (u : M), ‖u‖ ≤ R → ∀ m, ‖c m * u ^ (Q ^ m)‖ ≤ aa m * S ^ (Q ^ m) * qi ^ (b + 1) := by
    intro u hu m
    rw [norm_mul, norm_pow]
    have h1 : ‖u‖ ^ (Q ^ m) ≤ S ^ (Q ^ m) := pow_le_pow_left₀ (norm_nonneg _) (hu.trans hRS) _
    calc ‖c m‖ * ‖u‖ ^ (Q ^ m) ≤ (aa m * qi ^ ((b + 1) * Q ^ m)) * S ^ (Q ^ m) :=
          mul_le_mul (hc m) h1 (by positivity) (by have := haa0 m; positivity)
      _ ≤ (aa m * qi ^ (b + 1)) * S ^ (Q ^ m) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqle m) (haa0 m)) (by positivity)
      _ = aa m * S ^ (Q ^ m) * qi ^ (b + 1) := by ring
  refine ⟨fun u hu => ?_, fun u v hu hv => ?_⟩
  · exact tsum_of_norm_bounded hg (hterm u hu)
  · have hsu : Summable fun m => c m * u ^ (Q ^ m) :=
      Summable.of_norm_bounded hg.summable (hterm u hu)
    have hsv : Summable fun m => c m * v ^ (Q ^ m) :=
      Summable.of_norm_bounded hg.summable (hterm v hv)
    unfold addConst
    rw [← hsu.tsum_sub hsv]
    have hg2 : HasSum (fun m => aa m * S ^ (Q ^ m) * qi ^ (b + 1) * ‖u - v‖)
        (C * qi ^ (b + 1) * ‖u - v‖) := hg.mul_right _
    refine tsum_of_norm_bounded hg2 fun m => ?_
    rw [← mul_sub, norm_mul]
    have hp := x5_pow_sub_pow_le (x := u) (y := v) (R := S) (hu.trans hRS) (hv.trans hRS) hS0 (Q ^ m)
    have hSp : S ^ (Q ^ m - 1) ≤ S ^ (Q ^ m) := pow_le_pow_right₀ hS1 (Nat.sub_le _ _)
    calc ‖c m‖ * ‖u ^ (Q ^ m) - v ^ (Q ^ m)‖
        ≤ (aa m * qi ^ ((b + 1) * Q ^ m)) * (‖u - v‖ * S ^ (Q ^ m - 1)) :=
          mul_le_mul (hc m) hp (norm_nonneg _) (by have := haa0 m; positivity)
      _ ≤ (aa m * qi ^ (b + 1)) * (‖u - v‖ * S ^ (Q ^ m)) := by
          have := haa0 m
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hqle m) (haa0 m))
            (mul_le_mul_of_nonneg_left hSp (norm_nonneg _)) (by positivity) (by positivity)
      _ = aa m * S ^ (Q ^ m) * qi ^ (b + 1) * ‖u - v‖ := by ring

theorem x5_qpow_le (q : ℝ) (hq : 1 < q) (N : ℕ) (hN : 2 ≤ N) (b : ℕ) :
    (q⁻¹) ^ ((b + 1) * N) * q ^ b ≤ (q⁻¹) ^ b := by
  have hq0 : 0 < q := by linarith
  have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hle : b ≤ (b + 1) * N - b := by
    have : 2 * (b + 1) ≤ (b + 1) * N := by nlinarith
    omega
  have hsplit : (q⁻¹) ^ ((b + 1) * N) = (q⁻¹) ^ b * (q⁻¹) ^ ((b + 1) * N - b) := by
    rw [← pow_add]; congr 1; have : b ≤ (b + 1) * N := by omega
    omega
  have h1 : (q⁻¹) ^ b * q ^ b = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
  calc (q⁻¹) ^ ((b + 1) * N) * q ^ b
      = ((q⁻¹) ^ b * q ^ b) * (q⁻¹) ^ ((b + 1) * N - b) := by rw [hsplit]; ring
    _ = (q⁻¹) ^ ((b + 1) * N - b) := by rw [h1, one_mul]
    _ ≤ (q⁻¹) ^ b := pow_le_pow_of_le_one hqi0 hqi1 hle


theorem x5b_funSeries_bounds_aux (Q : ℕ) (hQ : 2 ≤ Q) (N : ℕ) (hN : 2 ≤ N) (q : ℝ) (hq : 1 < q)
    (aa : ℕ → ℝ) (haa0 : ∀ m, 0 ≤ aa m) (haa : ∀ R : ℝ, Summable fun m => aa m * R ^ (Q ^ m))
    (c : ℕ → ℕ → M) (hc : ∀ b m, ‖c b m‖ ≤ aa m * (q⁻¹) ^ ((b + 1) * Q ^ m)) (a : ℕ) (R : ℝ) :
    ∃ B Λ : ℝ, ∀ u v : M, ‖u‖ ≤ R → ‖v‖ ≤ R →
      IsDisc q (x5Fun Q N a c u) ∧ discNorm q (x5Fun Q N a c u) ≤ B ∧
      discNorm q (x5Fun Q N a c u - x5Fun Q N a c v) ≤ Λ * ‖u - v‖ := by
  have hq0 : 0 < q := by linarith
  have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set C : ℝ := ∑' m, aa m * (max R' 1) ^ (Q ^ m) with hC
  have hC0 : 0 ≤ C := tsum_nonneg fun m => mul_nonneg (haa0 m) (by positivity)
  refine ⟨C ^ N, C ^ N, fun u v hu hv => ?_⟩
  have hu' : ‖u‖ ≤ R' := hu.trans (le_max_left _ _)
  have hv' : ‖v‖ ≤ R' := hv.trans (le_max_left _ _)
  have hcb : ∀ b m, ‖c (b + a) m‖ ≤ aa m * (q⁻¹) ^ ((b + 1) * Q ^ m) := by
    intro b m
    refine (hc (b + a) m).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (haa0 m)
    refine pow_le_pow_of_le_one hqi0 hqi1 ?_
    exact Nat.mul_le_mul_right _ (by omega)
  have hA := fun b => x5_funA_bounds Q hQ (q⁻¹) hqi0 hqi1 aa haa0 haa R' hR'0 (c (b + a)) b (hcb b)
  have hcoeff : ∀ w : M, ∀ b, PowerSeries.coeff b (x5Fun Q N a c w) =
      (((b + a).choose a : ℕ) : M) * addConst Q (c (b + a)) w ^ N := by
    intro w b; simp [x5Fun, PowerSeries.coeff_mk]
  have hbin : ∀ b, ‖(((b + a).choose a : ℕ) : M)‖ ≤ 1 := fun b =>
    IsUltrametricDist.norm_natCast_le_one M _
  have hpt : ∀ w : M, ‖w‖ ≤ R' → ∀ b, ‖PowerSeries.coeff b (x5Fun Q N a c w)‖ * q ^ b ≤
      C ^ N * (q⁻¹) ^ ((b + 1) * N) * q ^ b := by
    intro w hw b
    rw [hcoeff, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := (hA b).1 w hw
    calc ‖(((b + a).choose a : ℕ) : M)‖ * ‖addConst Q (c (b + a)) w‖ ^ N
        ≤ 1 * (C * (q⁻¹) ^ (b + 1)) ^ N :=
          mul_le_mul (hbin b) (pow_le_pow_left₀ (norm_nonneg _) h1 N) (by positivity) zero_le_one
      _ = C ^ N * (q⁻¹) ^ ((b + 1) * N) := by rw [one_mul, mul_pow, ← pow_mul]
  have hdiff : ∀ b, ‖PowerSeries.coeff b (x5Fun Q N a c u - x5Fun Q N a c v)‖ * q ^ b ≤
      C ^ N * ‖u - v‖ * ((q⁻¹) ^ ((b + 1) * N) * q ^ b) := by
    intro b
    rw [map_sub, hcoeff, hcoeff, ← mul_sub, norm_mul]
    have hT0 : 0 ≤ C * (q⁻¹) ^ (b + 1) := by positivity
    have h1 := (hA b).1 u hu'
    have h2 := (hA b).1 v hv'
    have h3 := (hA b).2 u v hu' hv'
    have hp := x5_pow_sub_pow_le h1 h2 hT0 N
    have hN1 : C * (q⁻¹) ^ (b + 1) * (C * (q⁻¹) ^ (b + 1)) ^ (N - 1) =
        C ^ N * (q⁻¹) ^ ((b + 1) * N) := by
      rw [← pow_succ', show N - 1 + 1 = N by omega, mul_pow, ← pow_mul]
    have hbd : ‖(((b + a).choose a : ℕ) : M)‖ *
        ‖addConst Q (c (b + a)) u ^ N - addConst Q (c (b + a)) v ^ N‖ ≤
        C ^ N * (q⁻¹) ^ ((b + 1) * N) * ‖u - v‖ := by
      calc _ ≤ 1 * (‖addConst Q (c (b + a)) u - addConst Q (c (b + a)) v‖ *
            (C * (q⁻¹) ^ (b + 1)) ^ (N - 1)) :=
            mul_le_mul (hbin b) hp (norm_nonneg _) zero_le_one
        _ ≤ (C * (q⁻¹) ^ (b + 1) * ‖u - v‖) * (C * (q⁻¹) ^ (b + 1)) ^ (N - 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = C ^ N * (q⁻¹) ^ ((b + 1) * N) * ‖u - v‖ := by rw [← hN1]; ring
    calc _ ≤ (C ^ N * (q⁻¹) ^ ((b + 1) * N) * ‖u - v‖) * q ^ b :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = _ := by ring
  have hq1 := fun b => x5_qpow_le q hq N hN b
  have hqb1 : ∀ b, (q⁻¹) ^ b ≤ 1 := fun b => pow_le_one₀ hqi0 hqi1
  refine ⟨?_, ?_, ?_⟩
  · unfold IsDisc
    rw [PowerSeries.isRestricted_iff']
    have hg_tendsto : Filter.Tendsto (fun b : ℕ => C ^ N * (q⁻¹) ^ b) Filter.atTop (nhds 0) := by
      have hb : Filter.Tendsto (fun b : ℕ => (q⁻¹) ^ b) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hqi0 (inv_lt_one_of_one_lt₀ hq)
      simpa using hb.const_mul (C ^ N)
    refine squeeze_zero (fun b => by positivity) (fun b => ?_) hg_tendsto
    refine (hpt u hu' b).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq1 b) (by positivity)
  · unfold discNorm
    rw [PowerSeries.gaussNorm_eq]
    refine ciSup_le fun b => ?_
    refine (hpt u hu' b).trans ?_
    rw [mul_assoc]
    calc C ^ N * ((q⁻¹) ^ ((b + 1) * N) * q ^ b) ≤ C ^ N * 1 :=
          mul_le_mul_of_nonneg_left ((hq1 b).trans (hqb1 b)) (by positivity)
      _ = C ^ N := mul_one _
  · unfold discNorm
    rw [PowerSeries.gaussNorm_eq]
    refine ciSup_le fun b => ?_
    refine (hdiff b).trans ?_
    calc C ^ N * ‖u - v‖ * ((q⁻¹) ^ ((b + 1) * N) * q ^ b) ≤ C ^ N * ‖u - v‖ * 1 :=
          mul_le_mul_of_nonneg_left ((hq1 b).trans (hqb1 b)) (by positivity)
      _ = C ^ N * ‖u - v‖ := mul_one _

end X5bFunHelpers

omit [CompleteSpace M] in
theorem x5_norm_natCast_le_one (n : ℕ) : ‖(n : M)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

omit [CompleteSpace M] in
theorem x5_norm_pow_sub_pow_le {x y : M} {T : ℝ} (hT : 0 ≤ T) (hx : ‖x‖ ≤ T) (hy : ‖y‖ ≤ T)
    (N : ℕ) : ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * T ^ (N - 1) := by
  rw [← (Commute.all x y).geom_sum₂_mul N, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hT _) fun i hi => ?_
  have hi' : i < N := Finset.mem_range.mp hi
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖x‖ ^ i * ‖y‖ ^ (N - 1 - i) ≤ T ^ i * T ^ (N - 1 - i) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
          (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (pow_nonneg hT _)
    _ = T ^ (N - 1) := by rw [← pow_add]; congr 1; omega

/-- **X5b-G2** (E4b and E4c transported to `M`). The functional series
`x5Fun Q N a c u` with `‖c b m‖ ≤ aa m · q^{-(b+1)Q^m}` (`aa` entire) and `N ≥ 2` lies in `𝒜_q(M)`
with norm bounded, and is Lipschitz in `u`, uniformly on `‖u‖ ≤ R`.
Proof route: E4b `isDisc_Gcol` and E4c `exists_lipschitz_Gcol` use only these coefficient norms;
`‖(∑ₘ c m uᵐ)^N‖ ≤ (C q^{-(b+1)})^N`, and `‖x^N - y^N‖ ≤ ‖x - y‖ max(‖x‖,‖y‖)^{N-1}`. -/
theorem x5b_funSeries_bounds (Q : ℕ) (hQ : 2 ≤ Q) (N : ℕ) (hN : 2 ≤ N) (q : ℝ) (hq : 1 < q)
    (aa : ℕ → ℝ) (haa0 : ∀ m, 0 ≤ aa m) (haa : ∀ R : ℝ, Summable fun m => aa m * R ^ (Q ^ m))
    (c : ℕ → ℕ → M) (hc : ∀ b m, ‖c b m‖ ≤ aa m * (q⁻¹) ^ ((b + 1) * Q ^ m)) (a : ℕ) (R : ℝ) :
    ∃ B Λ : ℝ, ∀ u v : M, ‖u‖ ≤ R → ‖v‖ ≤ R →
      IsDisc q (x5Fun Q N a c u) ∧ discNorm q (x5Fun Q N a c u) ≤ B ∧
      discNorm q (x5Fun Q N a c u - x5Fun Q N a c v) ≤ Λ * ‖u - v‖ := by
  set S : ℝ := max R 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := zero_le_one.trans hS1
  have hsumS := haa S
  set C : ℝ := ∑' m, aa m * S ^ (Q ^ m) with hCdef
  have hC0 : 0 ≤ C := tsum_nonneg fun m => mul_nonneg (haa0 m) (pow_nonneg hS0 _)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  -- the decay factor
  have hE : ∀ b m, (q⁻¹) ^ ((b + a + 1) * Q ^ m) ≤ (q⁻¹) ^ (b + 1) := by
    intro b m
    refine pow_le_pow_of_le_one hqi0 hqi1 ?_
    have : 1 ≤ Q ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith
  -- termwise bounds
  have hterm : ∀ b m (z : M), ‖z‖ ≤ R →
      ‖c (b + a) m * z ^ (Q ^ m)‖ ≤ aa m * S ^ (Q ^ m) * (q⁻¹) ^ (b + 1) := by
    intro b m z hz
    rw [norm_mul, norm_pow]
    have hzS : ‖z‖ ^ (Q ^ m) ≤ S ^ (Q ^ m) :=
      pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_left _ _)) _
    calc ‖c (b + a) m‖ * ‖z‖ ^ (Q ^ m)
        ≤ (aa m * (q⁻¹) ^ ((b + a + 1) * Q ^ m)) * S ^ (Q ^ m) :=
          mul_le_mul (hc _ _) hzS (by positivity) (mul_nonneg (haa0 m) (pow_nonneg hqi0 _))
      _ ≤ (aa m * (q⁻¹) ^ (b + 1)) * S ^ (Q ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE b m) (haa0 m))
            (pow_nonneg hS0 _)
      _ = _ := by ring
  have hsumt : ∀ b (z : M), ‖z‖ ≤ R → Summable fun m => c (b + a) m * z ^ (Q ^ m) :=
    fun b z hz => Summable.of_norm_bounded (hsumS.mul_right ((q⁻¹) ^ (b + 1)))
      fun m => hterm b m z hz
  have hA : ∀ b (z : M), ‖z‖ ≤ R → ‖addConst Q (c (b + a)) z‖ ≤ C * (q⁻¹) ^ (b + 1) :=
    fun b z hz => tsum_of_norm_bounded (hsumS.hasSum.mul_right _) fun m => hterm b m z hz
  have hB : ∀ b (u v : M), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖addConst Q (c (b + a)) u - addConst Q (c (b + a)) v‖ ≤
        C * ‖u - v‖ * (q⁻¹) ^ (b + 1) := by
    intro b u v hu hv
    unfold addConst
    rw [← (hsumt b u hu).tsum_sub (hsumt b v hv)]
    refine tsum_of_norm_bounded ((hsumS.hasSum.mul_right ‖u - v‖).mul_right ((q⁻¹) ^ (b + 1)))
      fun m => ?_
    rw [← mul_sub, norm_mul]
    have h1 := x5_norm_pow_sub_pow_le hS0 (hu.trans (le_max_left _ _))
      (hv.trans (le_max_left _ _)) (Q ^ m)
    have h2 : S ^ (Q ^ m - 1) ≤ S ^ (Q ^ m) := pow_le_pow_right₀ hS1 (Nat.sub_le _ _)
    calc ‖c (b + a) m‖ * ‖u ^ Q ^ m - v ^ Q ^ m‖
        ≤ (aa m * (q⁻¹) ^ ((b + a + 1) * Q ^ m)) * (‖u - v‖ * S ^ (Q ^ m)) :=
          mul_le_mul (hc _ _) (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (haa0 m) (pow_nonneg hqi0 _))
      _ ≤ (aa m * (q⁻¹) ^ (b + 1)) * (‖u - v‖ * S ^ (Q ^ m)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE b m) (haa0 m))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hS0 _))
      _ = _ := by ring
  -- the weight bound
  have hW : ∀ b : ℕ, ((q⁻¹) ^ (b + 1)) ^ N * q ^ b ≤ (q⁻¹) ^ b := by
    intro b
    rw [← pow_mul]
    have h1 : (q⁻¹) ^ ((b + 1) * N) ≤ (q⁻¹) ^ (b + b) :=
      pow_le_pow_of_le_one hqi0 hqi1 (by nlinarith)
    calc (q⁻¹) ^ ((b + 1) * N) * q ^ b ≤ (q⁻¹) ^ (b + b) * q ^ b :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le _)
      _ = (q⁻¹) ^ b := by
          rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow, mul_one]
  have hcoeff : ∀ (z : M) b, PowerSeries.coeff b (x5Fun Q N a c z) =
      (((b + a).choose a : ℕ) : M) * addConst Q (c (b + a)) z ^ N := by
    intro z b; simp [x5Fun]
  have hpt : ∀ (z : M), ‖z‖ ≤ R → ∀ b,
      ‖PowerSeries.coeff b (x5Fun Q N a c z)‖ * q ^ b ≤ C ^ N * (q⁻¹) ^ b := by
    intro z hz b
    rw [hcoeff, norm_mul, norm_pow]
    calc ‖(((b + a).choose a : ℕ) : M)‖ * ‖addConst Q (c (b + a)) z‖ ^ N * q ^ b
        ≤ 1 * (C * (q⁻¹) ^ (b + 1)) ^ N * q ^ b := by
          gcongr
          · exact x5_norm_natCast_le_one _
          · exact hA b z hz
      _ = C ^ N * (((q⁻¹) ^ (b + 1)) ^ N * q ^ b) := by ring
      _ ≤ C ^ N * (q⁻¹) ^ b := mul_le_mul_of_nonneg_left (hW b) (pow_nonneg hC0 _)
  refine ⟨C ^ N, C ^ N, fun u v hu hv => ⟨?_, ?_, ?_⟩⟩
  · unfold IsDisc
    rw [PowerSeries.isRestricted_iff']
    have hg : Filter.Tendsto (fun b : ℕ => C ^ N * (q⁻¹) ^ b) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqi0
        (inv_lt_one_of_one_lt₀ hq)).const_mul (C ^ N)
    exact squeeze_zero' (Filter.Eventually.of_forall fun b =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hq0.le b))
      (Filter.Eventually.of_forall (hpt u hu)) hg
  · unfold discNorm
    rw [PowerSeries.gaussNorm_eq]
    exact ciSup_le fun b => (hpt u hu b).trans
      (mul_le_of_le_one_right (pow_nonneg hC0 _) (pow_le_one₀ hqi0 hqi1))
  · unfold discNorm
    rw [PowerSeries.gaussNorm_eq]
    refine ciSup_le fun b => ?_
    rw [map_sub, hcoeff, hcoeff, ← mul_sub, norm_mul]
    set T := C * (q⁻¹) ^ (b + 1)
    have hT0 : 0 ≤ T := mul_nonneg hC0 (pow_nonneg hqi0 _)
    have h1 := x5_norm_pow_sub_pow_le hT0 (hA b u hu) (hA b v hv) N
    have h2 := hB b u v hu hv
    calc ‖(((b + a).choose a : ℕ) : M)‖ *
          ‖addConst Q (c (b + a)) u ^ N - addConst Q (c (b + a)) v ^ N‖ * q ^ b
        ≤ 1 * ((C * ‖u - v‖ * (q⁻¹) ^ (b + 1)) * T ^ (N - 1)) * q ^ b := by
          gcongr
          · exact x5_norm_natCast_le_one _
          · exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hT0 _))
      _ = C ^ N * ‖u - v‖ * (((q⁻¹) ^ (b + 1)) ^ N * q ^ b) := by
          have hN1 : N = (N - 1) + 1 := by omega
          simp only [T]
          conv_rhs => rw [hN1]
          ring
      _ ≤ C ^ N * ‖u - v‖ * 1 :=
          mul_le_mul_of_nonneg_left ((hW b).trans (pow_le_one₀ hqi0 hqi1))
            (mul_nonneg (pow_nonneg hC0 _) (norm_nonneg _))
      _ = C ^ N * ‖u - v‖ := mul_one _

omit [IsUltrametricDist M] [CompleteSpace M] in
/-- Frobenius commutes with `tsum` in characteristic `p`. -/
theorem x5_tsum_pow_charP (p : ℕ) [hp : Fact p.Prime] [CharP M p] (k : ℕ) (f : ℕ → M)
    (hf : Summable f) : (∑' m, f m) ^ (p ^ k) = ∑' m, (f m) ^ (p ^ k) := by
  let g : M →+ M :=
    { toFun := fun x => x ^ (p ^ k)
      map_zero' := by rw [zero_pow (pow_pos hp.1.pos k).ne']
      map_add' := fun x y => add_pow_char_pow x y p k }
  have hcont : Continuous g := continuous_pow (p ^ k)
  have h := (hf.hasSum.map g hcont).tsum_eq
  simpa [g, Function.comp_def] using h.symm

omit [IsUltrametricDist M] [CompleteSpace M] in
/-- Negative binomial series at `τ`, `‖τ‖ > 1`, `K ≥ 2`. -/
theorem x5_tsum_binom_div (τ : M) (hτ : 1 < ‖τ‖) (K : ℕ) (hK : 2 ≤ K) (a : ℕ) :
    ∑' b : ℕ, ((b + a).choose a : M) * τ ^ b * (((τ ^ K)⁻¹) ^ (b + a + 1)) =
      ((τ ^ K - τ) ^ (a + 1))⁻¹ := by
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, norm_zero] at hτ; linarith
  have hτK : τ ^ K ≠ 0 := pow_ne_zero _ hτ0
  set inv := (τ ^ K)⁻¹ with hinvdef
  set r := τ * inv with hrdef
  have hrnorm : ‖r‖ < 1 := by
    rw [hrdef, norm_mul, hinvdef, norm_inv, norm_pow, ← div_eq_mul_inv,
      div_lt_one (pow_pos (zero_lt_one.trans hτ) K)]
    calc ‖τ‖ = ‖τ‖ ^ 1 := (pow_one _).symm
      _ < ‖τ‖ ^ K := pow_lt_pow_right₀ hτ (by omega)
  have hsum_choose := tsum_choose_mul_geometric_of_norm_lt_one a hrnorm
  have hstep : ∑' b : ℕ, ((b + a).choose a : M) * τ ^ b * inv ^ (b + a + 1) =
      inv ^ (a + 1) * ∑' b : ℕ, (((b + a).choose a : M) * r ^ b) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [hrdef, mul_pow]
    have hb : b + a + 1 = (a + 1) + b := by omega
    rw [hb, pow_add]
    ring
  rw [hstep, hsum_choose]
  have hξ1 : 1 - r = (τ ^ K - τ) * inv := by
    rw [hrdef, hinvdef, sub_mul, mul_inv_cancel₀ hτK]
  have hden_inv : inv * (1 - r)⁻¹ = (τ ^ K - τ)⁻¹ := by
    rw [hξ1, mul_inv_rev, hinvdef, ← mul_assoc, mul_inv_cancel₀ (inv_ne_zero hτK), one_mul]
  rw [one_div, ← inv_pow, ← mul_pow, hden_inv, inv_pow]

section X5bEvalHelpers

theorem x5_binom_geom (τ : M) (hτ : 1 < ‖τ‖) (K : ℕ) (hK : 2 ≤ K) (a : ℕ) :
    ∑' b : ℕ, ((b + a).choose a : M) * τ ^ b * (((τ ^ K)⁻¹) ^ (b + a + 1)) =
      ((τ ^ K - τ) ^ (a + 1))⁻¹ := by
  have hτ0 : 0 < ‖τ‖ := by linarith
  have hθnorm : ‖τ ^ K‖ = ‖τ‖ ^ K := norm_pow _ _
  have hθN_ne : τ ^ K ≠ 0 := by
    intro h0
    have hz : ‖τ‖ ^ K = 0 := by rw [← hθnorm, h0, norm_zero]
    have hpos : (0 : ℝ) < ‖τ‖ ^ K := pow_pos hτ0 K
    linarith
  set inv := (τ ^ K)⁻¹ with hinvdef
  set r := τ * inv with hrdef
  have hrnorm : ‖r‖ < 1 := by
    rw [hrdef, norm_mul, hinvdef, norm_inv, hθnorm, ← div_eq_mul_inv, div_lt_one (pow_pos hτ0 K)]
    calc ‖τ‖ = ‖τ‖ ^ 1 := (pow_one _).symm
      _ < ‖τ‖ ^ K := pow_lt_pow_right₀ hτ (by omega : 1 < K)
  have hsum_choose := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := M) a hrnorm
  have hterm : ∀ b : ℕ,
      ((b + a).choose a : M) * τ ^ b * inv ^ (b + a + 1) =
        inv ^ (a + 1) * (((b + a).choose a : M) * r ^ b) := by
    intro b
    rw [hrdef, mul_pow]
    have hb : b + a + 1 = (a + 1) + b := by omega
    rw [hb, pow_add]
    ring
  have hstep : ∑' b : ℕ, ((b + a).choose a : M) * τ ^ b * inv ^ (b + a + 1) =
      inv ^ (a + 1) * ∑' b : ℕ, (((b + a).choose a : M) * r ^ b) := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  rw [hstep, hsum_choose]
  have hξ1 : 1 - r = (τ ^ K - τ) * inv := by
    rw [hrdef, hinvdef, sub_mul, mul_inv_cancel₀ hθN_ne]
  have hden_inv : inv * (1 - r)⁻¹ = (τ ^ K - τ)⁻¹ := by
    rw [hξ1, mul_inv_rev, hinvdef]
    have hinv_ne : (τ ^ K)⁻¹ ≠ 0 := inv_ne_zero hθN_ne
    calc (τ ^ K)⁻¹ * (((τ ^ K)⁻¹)⁻¹ * (τ ^ K - τ)⁻¹)
        = ((τ ^ K)⁻¹ * ((τ ^ K)⁻¹)⁻¹) * (τ ^ K - τ)⁻¹ := by ring
      _ = (τ ^ K - τ)⁻¹ := by rw [mul_inv_cancel₀ hinv_ne, one_mul]
  calc inv ^ (a + 1) * (1 / (1 - r) ^ (a + 1))
      = inv ^ (a + 1) * ((1 - r)⁻¹) ^ (a + 1) := by rw [one_div, ← inv_pow]
    _ = (inv * (1 - r)⁻¹) ^ (a + 1) := by rw [← mul_pow]
    _ = ((τ ^ K - τ) ^ (a + 1))⁻¹ := by rw [hden_inv]; exact inv_pow _ _

theorem x5b_psEval_funSeries_aux (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (τ : M) (hτ : 1 < ‖τ‖) (d : ℕ → M)
    (hd : ∀ R : ℝ, Summable fun m => ‖d m‖ * R ^ (Q ^ m))
    (c : ℕ → ℕ → M) (hc : ∀ b m, c b m = d m * (τ⁻¹) ^ ((b + 1) * Q ^ m)) (a j : ℕ) (u : M) :
    psEval (x5Fun Q (Q ^ (j + 1)) a c u) τ =
      addConst Q (fun m => if j + 1 ≤ m then
        d (m - (j + 1)) ^ (Q ^ (j + 1)) / (τ ^ (Q ^ m) - τ) ^ (a + 1) else 0) u := by
  obtain ⟨s, hs, hQ⟩ := hQp
  have hQ2 : 2 ≤ Q := by
    have hp := (Fact.out : p.Prime).one_lt
    have : 1 < p ^ s := Nat.one_lt_pow (by omega) hp
    omega
  have hQpos : 0 < Q := by omega
  set N := Q ^ (j + 1) with hN
  have hN2 : 2 ≤ N := by
    calc 2 ≤ Q := hQ2
      _ = Q ^ 1 := (pow_one _).symm
      _ ≤ Q ^ (j + 1) := Nat.pow_le_pow_right hQpos (by omega)
  have hT0 : 0 < ‖τ‖ := by linarith
  set T : ℝ := ‖τ‖ with hT
  have hτne : τ ≠ 0 := norm_pos_iff.mp hT0
  set S : ℝ := max ‖u‖ 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := by linarith
  have hsd : Summable fun m => ‖d m‖ * S ^ (Q ^ m) := hd S
  have hbm0 : ∀ m, 0 ≤ ‖d m‖ * S ^ (Q ^ m) := fun m => by positivity
  set B0 : ℝ := ∑' m, ‖d m‖ * S ^ (Q ^ m) with hB0
  have hbm_le : ∀ m, ‖d m‖ * S ^ (Q ^ m) ≤ B0 := fun m => hsd.le_tsum m (fun i _ => hbm0 i)
  have hB00 : 0 ≤ B0 := tsum_nonneg hbm0
  set aR : ℕ → ℝ := fun m => (‖d m‖ * S ^ (Q ^ m)) ^ N with haR
  have haR0 : ∀ m, 0 ≤ aR m := fun m => pow_nonneg (hbm0 m) _
  have hsaR : Summable aR := by
    refine Summable.of_nonneg_of_le haR0 (fun m => ?_) (hsd.mul_left (B0 ^ (N - 1)))
    simp only [haR]
    have : (‖d m‖ * S ^ (Q ^ m)) ^ N = (‖d m‖ * S ^ (Q ^ m)) ^ (N - 1) * (‖d m‖ * S ^ (Q ^ m)) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hbm0 m) (hbm_le m) _) (hbm0 m)
  -- the double family
  set F : ℕ → ℕ → M := fun b m =>
    (((b + a).choose a : ℕ) : M) * τ ^ b * (d m ^ N * u ^ (Q ^ m * N) *
      ((τ ^ (Q ^ m * N))⁻¹) ^ (b + a + 1)) with hF
  have hKm : ∀ m, 2 ≤ Q ^ m * N := fun m => by
    have : 1 ≤ Q ^ m := Nat.one_le_pow _ _ hQpos
    nlinarith
  have hFsum : Summable (Function.uncurry F) := by
    have hprod : Summable (fun x : ℕ × ℕ => (T⁻¹) ^ x.1 * aR x.2) :=
      Summable.mul_of_nonneg (f := fun b : ℕ => (T⁻¹) ^ b) (g := aR)
        (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hτ)) hsaR
        (fun b => by positivity) haR0
    refine Summable.of_norm_bounded hprod ?_
    rintro ⟨b, m⟩
    simp only [Function.uncurry, hF, norm_mul, norm_pow, norm_inv]
    have hK2 := hKm m
    set K := Q ^ m * N with hK
    have h1 : ‖(((b + a).choose a : ℕ) : M)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one M _
    have hu : ‖u‖ ^ K ≤ S ^ K := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    have hTi : (T ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hτ.le)
    have hdecay : T ^ b * ((T ^ K)⁻¹) ^ (b + a + 1) ≤ (T⁻¹) ^ b := by
      have e1 : ((T ^ K)⁻¹) ^ (b + a + 1) = (T⁻¹) ^ (K * (b + a + 1)) := by
        rw [inv_pow, inv_pow, ← pow_mul]
      have hexp : 2 * b ≤ K * (b + a + 1) := by nlinarith
      have hTi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ.le
      have e2 : (T⁻¹) ^ (K * (b + a + 1)) ≤ (T⁻¹) ^ (2 * b) :=
        pow_le_pow_of_le_one (by positivity) hTi1 hexp
      have e3 : T ^ b * (T⁻¹) ^ (2 * b) = (T⁻¹) ^ b := by
        have : (T⁻¹) ^ (2 * b) = (T⁻¹) ^ b * (T⁻¹) ^ b := by rw [two_mul, pow_add]
        rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT0.ne', one_pow, one_mul]
      calc T ^ b * ((T ^ K)⁻¹) ^ (b + a + 1) ≤ T ^ b * (T⁻¹) ^ (2 * b) := by
            rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = (T⁻¹) ^ b := e3
    have haR' : ‖d m‖ ^ N * S ^ K ≤ aR m := by
      simp only [haR, hK, mul_pow, ← pow_mul]; exact le_of_eq (by ring_nf)
    calc ‖(((b + a).choose a : ℕ) : M)‖ * T ^ b * (‖d m‖ ^ N * ‖u‖ ^ K * ((T ^ K)⁻¹) ^ (b + a + 1))
        ≤ 1 * T ^ b * (‖d m‖ ^ N * S ^ K * ((T ^ K)⁻¹) ^ (b + a + 1)) := by
          gcongr
      _ = (‖d m‖ ^ N * S ^ K) * (T ^ b * ((T ^ K)⁻¹) ^ (b + a + 1)) := by ring
      _ ≤ aR m * (T⁻¹) ^ b := mul_le_mul haR' hdecay (by positivity) (haR0 m)
      _ = (T⁻¹) ^ b * aR m := mul_comm _ _
  -- Frobenius on the inner sum
  have hA : ∀ b, addConst Q (c (b + a)) u ^ N =
      ∑' m, d m ^ N * u ^ (Q ^ m * N) * ((τ ^ (Q ^ m * N))⁻¹) ^ (b + a + 1) := by
    intro b
    have hx : ∀ m, c (b + a) m * u ^ (Q ^ m) =
        d m * u ^ (Q ^ m) * (τ⁻¹) ^ ((b + a + 1) * Q ^ m) := by
      intro m; rw [hc]; ring
    have hxs : Summable fun m => c (b + a) m * u ^ (Q ^ m) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsd)
      rw [hx, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      have h1 : ‖u‖ ^ (Q ^ m) ≤ S ^ (Q ^ m) := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
      have h2 : (‖τ‖⁻¹) ^ ((b + a + 1) * Q ^ m) ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hτ.le)
      calc ‖d m‖ * ‖u‖ ^ (Q ^ m) * (‖τ‖⁻¹) ^ ((b + a + 1) * Q ^ m)
          ≤ ‖d m‖ * S ^ (Q ^ m) * 1 := by
            gcongr
        _ = ‖d m‖ * S ^ (Q ^ m) := mul_one _
    have hN' : N = p ^ (s * (j + 1)) := by rw [hN, hQ, pow_mul]
    have hfr := x5_frob_hasSum p (s * (j + 1)) hxs.hasSum
    rw [← hN'] at hfr
    unfold addConst
    rw [← hfr.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [hx, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    congr 1
    rw [← inv_pow, ← pow_mul]
    congr 1
    ring
  have hcoeff : ∀ b, PowerSeries.coeff b (x5Fun Q N a c u) * τ ^ b =
      ∑' m, F b m := by
    intro b
    simp only [x5Fun, PowerSeries.coeff_mk]
    rw [hA b, hF]
    simp only
    rw [mul_right_comm, ← tsum_mul_left (a := ((((b + a).choose a : ℕ) : M)) * τ ^ b)]
  have hFsum' : Summable (fun x : ℕ × ℕ => F x.2 x.1) := by
    have : Summable fun x : ℕ × ℕ => Function.uncurry F x.swap := hFsum.prod_symm
    exact this
  have hG : Summable (fun m => ∑' b, F b m) := hFsum'.prod
  have hinner : ∀ m, ∑' b, F b m =
      d m ^ N * u ^ (Q ^ m * N) * ((τ ^ (Q ^ m * N) - τ) ^ (a + 1))⁻¹ := by
    intro m
    have : ∀ b, F b m = (d m ^ N * u ^ (Q ^ m * N)) *
        (((b + a).choose a : M) * τ ^ b * ((τ ^ (Q ^ m * N))⁻¹) ^ (b + a + 1)) := by
      intro b; simp only [hF]; ring
    simp_rw [this]
    rw [tsum_mul_left, x5_binom_geom τ hτ _ (hKm m) a]
  set f : ℕ → M := fun k => (if j + 1 ≤ k then
        d (k - (j + 1)) ^ N / (τ ^ (Q ^ k) - τ) ^ (a + 1) else 0) * u ^ (Q ^ k) with hf
  have hfshift : ∀ m, f (m + (j + 1)) = ∑' b, F b m := by
    intro m
    rw [hinner m]
    simp only [hf]
    rw [if_pos (by omega), show m + (j + 1) - (j + 1) = m by omega, hN, ← pow_add]
    rw [div_eq_mul_inv]
    ring
  have hfs : Summable f := by
    rw [← summable_nat_add_iff (j + 1)]
    exact hG.congr fun m => (hfshift m).symm
  have hzero : ∀ i ∈ Finset.range (j + 1), f i = 0 := by
    intro i hi
    simp only [hf]
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
    simp
  have hsplit := hfs.sum_add_tsum_nat_add (j + 1)
  rw [Finset.sum_eq_zero hzero, zero_add] at hsplit
  unfold psEval addConst
  calc ∑' b, PowerSeries.coeff b (x5Fun Q N a c u) * τ ^ b
      = ∑' b, ∑' m, F b m := tsum_congr hcoeff
    _ = ∑' m, ∑' b, F b m := hFsum.tsum_comm.symm
    _ = ∑' m, f (m + (j + 1)) := tsum_congr fun m => (hfshift m).symm
    _ = ∑' k, f k := hsplit

end X5bEvalHelpers

/-- **X5b-G3** (evaluation of a functional column at `τ`, `‖τ‖ > 1`: the evaluated Taylor column).
With `c b m = d m · τ^{-(b+1)Q^m}` and `N = Q^{j+1}`,
`(x5Fun Q N a c u)(τ) = ∑ₘ [j+1 ≤ m] d_{m-(j+1)}^{Q^{j+1}} / (τ^{Q^m} - τ)^{a+1} · u^{Q^m}`
(compare `E4d` `eval_hasseT_Gcol`).
Proof route: Frobenius `(∑ xₘ)^{Q^{j+1}} = ∑ xₘ^{Q^{j+1}}` in characteristic `p`; swap the two
absolutely convergent sums; `∑_b binom(b+a,a) τ^{b-(b+a+1)K} = (τ^K - τ)^{-(a+1)}` with `K = Q^{m+j+1}`
(negative binomial series, `‖τ^{1-K}‖ < 1`). -/
theorem x5b_psEval_funSeries (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (τ : M) (hτ : 1 < ‖τ‖) (d : ℕ → M)
    (hd : ∀ R : ℝ, Summable fun m => ‖d m‖ * R ^ (Q ^ m))
    (c : ℕ → ℕ → M) (hc : ∀ b m, c b m = d m * (τ⁻¹) ^ ((b + 1) * Q ^ m)) (a j : ℕ) (u : M) :
    psEval (x5Fun Q (Q ^ (j + 1)) a c u) τ =
      addConst Q (fun m => if j + 1 ≤ m then
        d (m - (j + 1)) ^ (Q ^ (j + 1)) / (τ ^ (Q ^ m) - τ) ^ (a + 1) else 0) u := by
  obtain ⟨s, hs, hQ⟩ := hQp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hQ2 : 2 ≤ Q := by
    rw [hQ]; calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := pow_le_pow_right₀ (by omega) hs
  set P := Q ^ (j + 1) with hPdef
  have hPp : P = p ^ (s * (j + 1)) := by rw [hPdef, hQ, pow_mul]
  have hP2 : 2 ≤ P := by
    rw [hPdef]; calc 2 ≤ Q := hQ2
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ (j + 1) := pow_le_pow_right₀ (by omega) (by omega)
  have ht1 := hτ
  set t := ‖τ‖ with htdef
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hti0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hti1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
  -- the inner terms
  let x : ℕ → ℕ → M := fun b m => c (b + a) m * u ^ (Q ^ m)
  have hxn : ∀ b m, ‖x b m‖ = ‖d m‖ * ‖u‖ ^ (Q ^ m) * (t⁻¹) ^ ((b + a + 1) * Q ^ m) := by
    intro b m
    simp only [x, hc, norm_mul, norm_pow, norm_inv, htdef]
    ring
  have hxle : ∀ b m, ‖x b m‖ ≤ ‖d m‖ * ‖u‖ ^ (Q ^ m) := by
    intro b m
    rw [hxn]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hti0 hti1)
  have hxs : ∀ b, Summable (x b) := fun b =>
    Summable.of_norm_bounded (hd ‖u‖) (hxle b)
  -- summability of the `P`-th powers
  set y : ℕ → ℝ := fun m => ‖d m‖ * ‖u‖ ^ (Q ^ m) with hydef
  have hy0 : ∀ m, 0 ≤ y m := fun m => by positivity
  have hys : Summable y := hd ‖u‖
  set B := ∑' m, y m
  have hyB : ∀ m, y m ≤ B := fun m => hys.le_tsum m (fun j _ => hy0 j)
  have hB0 : 0 ≤ B := tsum_nonneg hy0
  have hyPs : Summable fun m => y m ^ P := by
    refine Summable.of_nonneg_of_le (fun m => pow_nonneg (hy0 m) _) (fun m => ?_)
      (hys.mul_right (B ^ (P - 1)))
    have hP : P = (P - 1) + 1 := by omega
    calc y m ^ P = y m ^ (P - 1) * y m := by rw [← pow_succ, ← hP]
      _ ≤ B ^ (P - 1) * y m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy0 m) (hyB m) _) (hy0 m)
      _ = y m * B ^ (P - 1) := mul_comm _ _
  -- the double family
  let G : ℕ → ℕ → M := fun b m => (((b + a).choose a : ℕ) : M) * τ ^ b * x b m ^ P
  have hGn : ∀ b m, ‖G b m‖ ≤ (t⁻¹) ^ b * y m ^ P := by
    intro b m
    have hx1 : ‖x b m‖ ≤ y m * (t⁻¹) ^ (b + 1) := by
      rw [hxn]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hti0 hti1 ?_) (hy0 m)
      have h1 : 1 ≤ Q ^ m := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hx2 : ‖x b m‖ ^ P ≤ y m ^ P * (t⁻¹) ^ (b + b) := by
      calc ‖x b m‖ ^ P ≤ (y m * (t⁻¹) ^ (b + 1)) ^ P :=
            pow_le_pow_left₀ (norm_nonneg _) hx1 _
        _ = y m ^ P * (t⁻¹) ^ ((b + 1) * P) := by rw [mul_pow, ← pow_mul]
        _ ≤ y m ^ P * (t⁻¹) ^ (b + b) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hti0 hti1 ?_)
              (pow_nonneg (hy0 m) _)
            nlinarith
    have htb : t ^ b * (t⁻¹) ^ (b + b) = (t⁻¹) ^ b := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    have hG1 : ‖G b m‖ = ‖(((b + a).choose a : ℕ) : M)‖ * t ^ b * ‖x b m‖ ^ P := by
      simp only [G, norm_mul, norm_pow, htdef]
    rw [hG1]
    calc ‖(((b + a).choose a : ℕ) : M)‖ * t ^ b * ‖x b m‖ ^ P
        ≤ 1 * t ^ b * (y m ^ P * (t⁻¹) ^ (b + b)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (x5_norm_natCast_le_one _)
            (pow_nonneg ht0.le _)) hx2 (by positivity) (by positivity)
      _ = (t⁻¹) ^ b * y m ^ P := by rw [one_mul, ← htb]; ring
  have hGs : Summable (Function.uncurry G) := by
    have hg : Summable (fun bm : ℕ × ℕ => (t⁻¹) ^ bm.1 * y bm.2 ^ P) :=
      Summable.mul_of_nonneg (f := fun b : ℕ => (t⁻¹) ^ b) (g := fun m => y m ^ P)
        (summable_geometric_of_lt_one hti0 (inv_lt_one_of_one_lt₀ ht1)) hyPs
        (fun b => pow_nonneg hti0 b) (fun m => pow_nonneg (hy0 m) P)
    exact Summable.of_norm_bounded hg (fun bm => hGn bm.1 bm.2)
  -- inner sums
  have hinner : ∀ m, ∑' b, G b m = d m ^ P * u ^ (Q ^ (m + (j + 1))) *
      ((τ ^ (Q ^ (m + (j + 1))) - τ) ^ (a + 1))⁻¹ := by
    intro m
    have hK2 : 2 ≤ Q ^ (m + (j + 1)) := by
      calc 2 ≤ Q := hQ2
        _ = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ (m + (j + 1)) := pow_le_pow_right₀ (by omega) (by omega)
    have hG : ∀ b, G b m = (d m ^ P * u ^ (Q ^ (m + (j + 1)))) *
        ((((b + a).choose a : ℕ) : M) * τ ^ b * ((τ ^ (Q ^ (m + (j + 1))))⁻¹) ^ (b + a + 1)) := by
      intro b
      simp only [G, x, hc]
      have e1 : Q ^ (m + (j + 1)) = Q ^ m * P := by rw [pow_add]
      rw [e1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← inv_pow, ← pow_mul]
      have e2 : (b + a + 1) * Q ^ m * P = Q ^ m * P * (b + a + 1) := by ring
      rw [e2]
      ring
    rw [tsum_congr hG, tsum_mul_left, x5_tsum_binom_div τ hτ _ hK2 a]
  -- coefficients
  have hcoeff : ∀ b, PowerSeries.coeff b (x5Fun Q P a c u) * τ ^ b = ∑' m, G b m := by
    intro b
    have h1 : PowerSeries.coeff b (x5Fun Q P a c u) =
        (((b + a).choose a : ℕ) : M) * (∑' m, x b m) ^ P := by
      simp only [x5Fun, PowerSeries.coeff_mk, addConst, x]
    rw [h1, hPp, x5_tsum_pow_charP p _ (x b) (hxs b), ← hPp, mul_right_comm, ← tsum_mul_left]
  -- reindexing
  set g : ℕ → M := fun m => (if j + 1 ≤ m then
        d (m - (j + 1)) ^ (Q ^ (j + 1)) / (τ ^ (Q ^ m) - τ) ^ (a + 1) else 0) * u ^ (Q ^ m)
    with hgdef
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => m + (j + 1)) := by
    intro m hm
    by_contra hcon
    apply hm
    have : ¬ (j + 1 ≤ m) := fun h => hcon ⟨m - (j + 1), show m - (j + 1) + (j + 1) = m by omega⟩
    simp only [hgdef, this, ↓reduceIte, zero_mul]
  unfold psEval addConst
  rw [tsum_congr hcoeff, ← Summable.tsum_comm hGs, tsum_congr hinner]
  change _ = ∑' m, g m
  rw [← (add_left_injective (j + 1)).tsum_eq hsupp]
  refine tsum_congr fun m => ?_
  simp only [hgdef, show j + 1 ≤ m + (j + 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
    div_eq_mul_inv]
  ring

/-- **X5b-G4** (composition of additive series). For entire `c` and `ℓ` summable at `ρ`, the
composite `w ↦ addConst Q c (addConst Q ℓ w)` is an additive series `addConst Q d w` on `‖w‖ ≤ ρ`
with `d_k = ∑_{n+m=k} c_n ℓ_m^{Q^n}`, summable at `ρ` (so `d_k ρ^{Q^k} → 0`).
Proof route: Frobenius in characteristic `p`, `(∑ₘ ℓₘ w^{Q^m})^{Q^n} = ∑ₘ ℓₘ^{Q^n} w^{Q^{m+n}}`,
rearrangement; summability from `‖c_n‖ S^{Q^n}` (entire) and `S = sup ‖ℓₘ‖ρ^{Q^m}`. -/
theorem x5b_comp_addConst (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (c ℓ : ℕ → M)
    (hc : ∀ R : ℝ, Summable fun m => ‖c m‖ * R ^ (Q ^ m)) (ρ : ℝ) (hρ : 0 < ρ)
    (hℓ : Summable fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) :
    ∃ d : ℕ → M, Summable (fun m => ‖d m‖ * ρ ^ (Q ^ m)) ∧
      ∀ w, ‖w‖ ≤ ρ → addConst Q c (addConst Q ℓ w) = addConst Q d w := by
  exact x5b_comp_addConst_aux p Q hQp c ℓ hc ρ hρ hℓ

/-- Bundle of the `log` data for the `n` exponentials: `ℓ i` is the additive inverse series of
`a i` (base `Q i`), summable at `ρ`, isometric on the closed `ρ`-disc. -/
def X5LogData {n : ℕ} (Q : Fin n → ℕ) (a ℓ : Fin n → ℕ → M) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ (∀ i, ℓ i 0 = 1) ∧
    (∀ i, Summable fun m => ‖ℓ i m‖ * ρ ^ (Q i ^ m)) ∧
    (∀ i w, ‖w‖ ≤ ρ → ‖addConst (Q i) (ℓ i) w‖ = ‖w‖ ∧
      addConst (Q i) (a i) (addConst (Q i) (ℓ i) w) = w) ∧
    (∀ i w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ →
      ‖addConst (Q i) (ℓ i) w - addConst (Q i) (ℓ i) w'‖ = ‖w - w'‖)

end X5Generic

/-- Separation of a finite set from a point (X5b-γ helper). -/
theorem x5_sep_finset {M : Type*} [NormedField M] (s : Finset M) (z : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ s, r ≠ z → ρ < ‖r - z‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ, h⟩ := ih
    by_cases haz : a = z
    · refine ⟨ρ, hρ, fun r hr hrz => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact absurd haz hrz
      · exact h r hr hrz
    · refine ⟨min ρ (‖a - z‖ / 2), lt_min hρ (by
        have := norm_pos_iff.mpr (sub_ne_zero.mpr haz); linarith), fun r hr hrz => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · have := norm_pos_iff.mpr (sub_ne_zero.mpr haz)
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (h r hr hrz)

/-- A common positive lower bound for finitely many positive reals (X5b-γ helper). -/
theorem x5_min_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ f i := by
  classical
  have : ∀ s : Finset ι, ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ s, ρ ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ρ, hρ, h⟩ := ih
      refine ⟨min ρ (f a), lt_min hρ (hf a), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨ρ, hρ, h⟩ := this Finset.univ
  exact ⟨ρ, hρ, fun i => h i (Finset.mem_univ i)⟩

/-! ### X5c generic helper -/

section X5cGeneric

section X5cAinvHelpers

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

/-- Coefficients of `eval₂ C X₀ p` at the pure powers of the variable `0`. -/
theorem x5b_coeff_embPoly {M : Type*} [NontriviallyNormedField M] (h : ℕ) (p : Polynomial M) (i : ℕ) :
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (h + 1))) p).coeff
      (Finsupp.single 0 i) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hi : i = n
    · subst hi; simp
    · have : (Finsupp.single (0 : Fin (h + 1)) i) ≠ Finsupp.single 0 n := by
        intro hh
        have := congrArg (fun f => f 0) hh
        simp at this; exact hi this
      rw [if_neg (Ne.symm this)]
      simp [Finsupp.single_apply, Ne.symm hi]

theorem x5b_eval_le {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] (h : ℕ)
    (p : Polynomial M) (t0 : M) (ht0 : 1 ≤ ‖t0‖) (d : ℕ) (hd : p.natDegree ≤ d) :
    ‖p.eval t0‖ ≤ ‖t0‖ ^ d * gaussNormMv (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (h + 1))) p) := by
  have hG := gaussNormMv_nonneg (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (h + 1))) p)
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (by linarith) _) hG) fun i hi => ?_
  have hi' : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  rw [norm_mul, norm_pow]
  have hc : ‖p.coeff i‖ ≤ gaussNormMv (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (h + 1))) p) := by
    rw [← x5b_coeff_embPoly h p i]; exact norm_coeff_le_gaussNormMv _ _
  calc ‖p.coeff i‖ * ‖t0‖ ^ i ≤ _ * ‖t0‖ ^ d :=
        mul_le_mul hc (pow_le_pow_right₀ ht0 hi') (by positivity) hG
    _ = _ := mul_comm _ _

/-- Inverse of a polynomial matrix in the Gauss completion from a lower bound for its determinant
at a point `t0` with `1 ≤ ‖t0‖`. -/
theorem x5b_ainv_of_det {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] (h D : ℕ)
    (Ap : Matrix (Fin D) (Fin D) (Polynomial M)) (t0 : M) (ht0 : 1 ≤ ‖t0‖) (d : ℕ)
    (hd : Ap.det.natDegree ≤ d) (ε B : ℝ) (hε : 0 < ε) (hdet : ε ≤ ‖Ap.det.eval t0‖)
    (hB : ∀ i k, gaussNormMv (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (h + 1))) (Ap.adjugate i k)) ≤ B) :
    ∃ Ainv : Matrix (Fin D) (Fin D) (GaussCompletion M (h + 1)),
      (Ainv * (Ap.map fun a => gaussPoly M (h + 1)
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a)) = 1) ∧
      ∀ i k, ‖Ainv i k‖ ≤ B * ‖t0‖ ^ d / ε := by
  classical
  let ev : Polynomial M →+* GaussCompletion M (h + 1) :=
    (gaussPoly M (h + 1)).comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
  have hev : ∀ a, ev a = gaussPoly M (h + 1)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a) := fun a => rfl
  have hnorm : ∀ a, ‖ev a‖ = gaussNormMv (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (h + 1))) a) := fun a => by rw [hev, norm_gaussPoly]
  have hdn : ev Ap.det ≠ 0 := by
    intro h0
    have h1 := x5b_eval_le h Ap.det t0 ht0 d hd
    rw [← hnorm, h0, norm_zero, mul_zero] at h1
    have := norm_nonneg (Ap.det.eval t0)
    linarith
  have hlow : ε / ‖t0‖ ^ d ≤ ‖ev Ap.det‖ := by
    have h1 := x5b_eval_le h Ap.det t0 ht0 d hd
    rw [← hnorm] at h1
    have hp : 0 < ‖t0‖ ^ d := pow_pos (by linarith) _
    rw [div_le_iff₀ hp]; nlinarith
  refine ⟨(ev Ap.det)⁻¹ • (Ap.adjugate.map ev), ?_, fun i k => ?_⟩
  · have e1 : (Ap.adjugate.map ev) * (Ap.map ev) = ev Ap.det • (1 : Matrix (Fin D) (Fin D) _) := by
      rw [← Matrix.map_mul, Matrix.adjugate_mul]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.smul_apply, hij, Matrix.one_apply]
    show ((ev Ap.det)⁻¹ • (Ap.adjugate.map ev)) * (Ap.map ev) = 1
    rw [Matrix.smul_mul, e1, smul_smul, inv_mul_cancel₀ hdn, one_smul]
  · have hp : 0 < ε / ‖t0‖ ^ d := div_pos hε (pow_pos (by linarith) _)
    show ‖((ev Ap.det)⁻¹ • (Ap.adjugate.map ev)) i k‖ ≤ _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    simp only [Matrix.map_apply]
    rw [hnorm (Ap.adjugate i k)]
    calc ‖ev Ap.det‖⁻¹ * gaussNormMv (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0)
          (Ap.adjugate i k)) ≤ (ε / ‖t0‖ ^ d)⁻¹ * B :=
          mul_le_mul (inv_anti₀ hp hlow) (hB i k) (gaussNormMv_nonneg _) (inv_nonneg.2 hp.le)
      _ = B * ‖t0‖ ^ d / ε := by field_simp

theorem x5b_gauss_le_of_coeff {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] (h : ℕ)
    (q : Polynomial M) (B : ℝ) (hB : 0 ≤ B) (hq : ∀ i, ‖q.coeff i‖ ≤ B) :
    gaussNormMv (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (h + 1))) q) ≤ B := by
  haveI : IsUltrametricDist (GaussCompletion M (h + 1)) := isUltrametricDist_gaussCompletion
  rw [← norm_gaussPoly]
  have key : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (h + 1))) q =
      ∑ i ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff i) *
        MvPolynomial.X (0 : Fin (h + 1)) ^ i := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    exact map_sum (Polynomial.eval₂RingHom (MvPolynomial.C (σ := Fin (h + 1)))
      (MvPolynomial.X 0)) _ _ |>.trans (by simp)
  rw [key, map_sum]
  simp only [map_mul, map_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => ?_
  rw [norm_mul, norm_pow, norm_gaussPoly, norm_gaussPoly, gaussNormMv_C, gaussNormMv_X]
  simpa using hq i

theorem x5b_aeval_bound {𝔽 : Type*} [Field 𝔽] {M : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [Algebra 𝔽 M] (hn : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1) {m : ℕ}
    (c : MvPolynomial (Fin m) 𝔽) (R : ℝ) (hR : 1 ≤ R) (x : Fin m → M) (hx : ∀ j, ‖x j‖ ≤ R) :
    ‖MvPolynomial.aeval x c‖ ≤ R ^ c.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
  rw [norm_mul]
  have h1 : ∏ i ∈ d.support, ‖x i‖ ^ d i ≤ R ^ c.totalDegree := by
    calc ∏ i ∈ d.support, ‖x i‖ ^ d i ≤ ∏ i ∈ d.support, R ^ d i := by
          gcongr with i hi
          exact hx i
      _ = R ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ R ^ c.totalDegree := by
          refine pow_le_pow_right₀ hR ?_
          have := MvPolynomial.le_totalDegree hd
          simpa [Finsupp.degree, Finsupp.sum] using this
  calc ‖algebraMap 𝔽 M (c.coeff d)‖ * ‖∏ i ∈ d.support, x i ^ d i‖
      ≤ 1 * ∏ i ∈ d.support, ‖x i‖ ^ d i := by
        rw [norm_prod]; simp only [norm_pow]
        exact mul_le_mul (hn _) le_rfl (Finset.prod_nonneg fun i _ => by positivity) zero_le_one
    _ ≤ _ := by simpa using h1

section
variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

theorem x5b_AN_one (S : FrobSystem 𝔽) (Q : ℕ) : S.AN Q 1 = S.A := by
  have h : (S.powSubst 1) = AlgHom.id 𝔽 _ := by
    ext i; simp [FrobSystem.powSubst]
  simp only [FrobSystem.AN, mul_one, h]
  ext i k : 2
  have h2 : ((S.powSubst 1 : MvPolynomial (Fin S.m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.m) 𝔽) :
      MvPolynomial (Fin S.m) 𝔽 →+* MvPolynomial (Fin S.m) 𝔽) = RingHom.id _ := by rw [h]; rfl
  simp [Matrix.map_apply, h2]

theorem x5b_det_eval {M : Type*} [CommRing M] [Algebra 𝔽 M] (S : FrobSystem 𝔽) (Q : ℕ)
    (x : Fin S.m → M) :
    aeval x (S.detANx0 Q 1) =
      ((S.A.map (S.atPt x)).det).eval (x (S.mark 0)) := by
  rw [FrobSystem.detANx0, x5b_AN_one]
  have h1 : (S.A.map (S.atPt x)).det = (S.A.det).map (aeval x).toRingHom := by
    rw [FrobSystem.atPt]
    have := RingHom.map_det (Polynomial.mapRingHom (aeval x).toRingHom) S.A
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [h1, Polynomial.eval_map]
  have := Polynomial.hom_eval₂ (S.A.det) (RingHom.id _) (aeval x).toRingHom (X (S.mark 0))
  simp only [Polynomial.eval, ] at this ⊢
  simpa using this

theorem x5b_norm_eq_of_close {M : Type*} [NormedField M] [IsUltrametricDist M] (a b : M)
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ ‖b‖ := by
    have : a = (a - b) + b := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le le_rfl)
  have h2 : ‖b‖ ≤ ‖a‖ := by
    have : b = a + (b - a) := by ring
    have h3 : ‖b‖ ≤ max ‖a‖ ‖b - a‖ := by
      conv_lhs => rw [this]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at h3
    rcases le_max_iff.mp h3 with h4 | h4
    · exact h4
    · exact absurd (h4.trans_lt h) (lt_irrefl _)
  exact le_antisymm h1 h2


theorem x5b_det_lower {L : Type*} [NormedField L] [Algebra 𝔽 L]
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [IsAlgClosed M] [Algebra 𝔽 M]
    (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L)
    (hdet : ∃ (c : 𝔽) (eu : Fin S.m → ℕ) (J : ℕ) (ex : ℕ → ℕ), c ≠ 0 ∧
      (∀ j, 2 ≤ ex j) ∧
      (∀ l, eu l ≠ 0 → ∃ l', aeval η (X l * X l' - 1 : MvPolynomial (Fin S.m) 𝔽) = 0) ∧
      S.detANx0 (Fintype.card 𝔽) 1 = MvPolynomial.C c * (∏ l, X l ^ eu l) *
        ∏ j ∈ Finset.range J, (X (S.mark 0) - X (S.mark 0) ^ ex j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S.fibreBall Gf amb η ρ,
      ε ≤ ‖aeval x (S.detANx0 (Fintype.card 𝔽) 1)‖ := by
  classical
  obtain ⟨c, eu, J, ex, hc, hex, hunit, hD⟩ := hdet
  have hnz : ∀ l, eu l ≠ 0 → amb.ι (η l) ≠ 0 := by
    intro l hl h0
    obtain ⟨l', hl'⟩ := hunit l hl
    have h1 : η l = 0 := by
      have := (amb.isometry (η l)); rw [h0, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    simp [h1] at hl'
  let r : Fin S.m → ℝ := fun l => min 1 (if eu l ≠ 0 then ‖amb.ι (η l)‖ else 1)
  have hr0 : ∀ l, 0 < r l := fun l => by
    simp only [r]; refine lt_min one_pos ?_
    split_ifs with h
    · exact norm_pos_iff.mpr (hnz l h)
    · exact one_pos
  have hr1 : ∀ l, r l ≤ 1 := fun l => min_le_left _ _
  have hprod0 : 0 < ∏ l, r l := Finset.prod_pos fun l _ => hr0 l
  have hprod_le : ∀ l, ∏ l', r l' ≤ r l := fun l => by
    rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ l)]
    refine mul_le_of_le_one_right (hr0 l).le ?_
    calc ∏ i ∈ Finset.univ.erase l, r i ≤ ∏ i ∈ Finset.univ.erase l, (1 : ℝ) := by
          gcongr with i hi
          exact hr1 i
      _ = 1 := by simp
  refine ⟨(∏ l, r l) / 2, by positivity, ∏ l, ‖amb.ι (η l)‖ ^ eu l, ?_, ?_⟩
  · refine Finset.prod_pos fun l _ => ?_
    by_cases h : eu l = 0
    · simp [h]
    · exact pow_pos (norm_pos_iff.mpr (hnz l h)) _
  · intro x hx
    obtain ⟨hmk, hxη⟩ := hx
    have hx0 : x (S.mark 0) = amb.ι Gf.θ := by
      rw [hmk 0]; rfl
    have hq : 1 < ‖x (S.mark 0)‖ := by
      rw [hx0, amb.isometry]; exact Gf.one_lt_norm_theta
    have hxl : ∀ l, eu l ≠ 0 → ‖x l‖ = ‖amb.ι (η l)‖ := by
      intro l hl
      refine x5b_norm_eq_of_close _ _ ((hxη l).trans_lt ?_)
      have h1 : r l ≤ ‖amb.ι (η l)‖ := by
        refine (min_le_right _ _).trans ?_
        simp [hl]
      have := hprod_le l
      linarith [hr0 l]
    rw [hD]
    simp only [map_mul, map_prod, map_pow, map_sub, aeval_C, aeval_X, norm_mul, norm_prod,
      norm_pow]
    have hc1 : ‖algebraMap 𝔽 M c‖ = 1 := by
      have := amb.isometry (algebraMap 𝔽 L c)
      rw [AlgHom.commutes] at this
      rw [this]; exact Gf.norm_const c hc
    have hA : ∏ l, ‖x l‖ ^ eu l = ∏ l, ‖amb.ι (η l)‖ ^ eu l := by
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases h : eu l = 0
      · simp [h]
      · rw [hxl l h]
    have hB : 1 ≤ ∏ j ∈ Finset.range J, ‖x (S.mark 0) - x (S.mark 0) ^ ex j‖ := by
      calc (1 : ℝ) = ∏ j ∈ Finset.range J, (1 : ℝ) := by simp
        _ ≤ _ := by
          gcongr with j hj
          have h2 := hex j
          set y := x (S.mark 0)
          have h3 : ‖y‖ < ‖y ^ ex j‖ := by
            rw [norm_pow]
            calc ‖y‖ = ‖y‖ ^ 1 := (pow_one _).symm
              _ < ‖y‖ ^ ex j := pow_lt_pow_right₀ hq (by omega)
          have h4 : ‖y ^ ex j - y‖ = ‖y ^ ex j‖ :=
            x5b_norm_eq_of_close _ _ (by simpa using h3)
          rw [norm_sub_rev, h4, norm_pow]
          exact one_le_pow₀ hq.le
    rw [hc1, hA, one_mul]
    exact le_mul_of_one_le_right (Finset.prod_nonneg fun l _ => by positivity) hB

end

theorem x5b_atPt_bound {𝔽 : Type*} [Field 𝔽] {M : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [Algebra 𝔽 M] (hn : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1) {m : ℕ} (h : ℕ)
    (Q : Polynomial (MvPolynomial (Fin m) 𝔽)) (R : ℝ) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Fin m → M, (∀ j, ‖x j‖ ≤ R) →
      gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (MvPolynomial.aeval x).toRingHom)
        (MvPolynomial.X (0 : Fin (h + 1))) Q) ≤ B := by
  classical
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), R ^ (Q.coeff i).totalDegree,
    Finset.sum_nonneg fun i _ => by positivity, fun x hx => ?_⟩
  rw [← Polynomial.eval₂_map]
  refine x5b_gauss_le_of_coeff h _ _ (Finset.sum_nonneg fun i _ => by positivity) fun i => ?_
  rw [Polynomial.coeff_map]
  by_cases hi : i ≤ Q.natDegree
  · refine (x5b_aeval_bound hn (Q.coeff i) R hR x hx).trans ?_
    exact Finset.single_le_sum (f := fun i => R ^ (Q.coeff i).totalDegree)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simpa using Finset.sum_nonneg fun i _ => (by positivity : (0:ℝ) ≤ R ^ (Q.coeff i).totalDegree)

theorem x5b_det_map {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {M : Type*} [CommRing M] [Algebra 𝔽 M]
    (S : FrobSystem 𝔽) (x : Fin S.m → M) :
    (S.A.map (S.atPt x)).det = (S.A.det).map (aeval x).toRingHom := by
  rw [FrobSystem.atPt]
  have := RingHom.map_det (Polynomial.mapRingHom (aeval x).toRingHom) S.A
  simpa [RingHom.mapMatrix_apply] using this.symm

theorem x5b_Ainv_gen {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {L : Type*} [NormedField L] [Algebra 𝔽 L]
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [IsAlgClosed M] [Algebra 𝔽 M]
    (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L)
    (hdet : ∃ (c : 𝔽) (eu : Fin S.m → ℕ) (J : ℕ) (ex : ℕ → ℕ), c ≠ 0 ∧
      (∀ j, 2 ≤ ex j) ∧
      (∀ l, eu l ≠ 0 → ∃ l', aeval η (X l * X l' - 1 : MvPolynomial (Fin S.m) 𝔽) = 0) ∧
      S.detANx0 (Fintype.card 𝔽) 1 = MvPolynomial.C c * (∏ l, X l ^ eu l) *
        ∏ j ∈ Finset.range J, (X (S.mark 0) - X (S.mark 0) ^ ex j)) :
    ∃ ρ₃ C₃ : ℝ, 0 < ρ₃ ∧ ∀ x ∈ S.fibreBall Gf amb η ρ₃,
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
      (Ainv * (S.A.map fun a => gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom) (X 0) a)) = 1) ∧
      (∀ i k, ‖Ainv i k‖ ≤ C₃) ∧
      (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
        (X (0 : Fin (S.h + 1))) (S.b i)) ≤ C₃) := by
  classical
  obtain ⟨ρ, hρ, ε, hε, hlow⟩ := x5b_det_lower S Gf amb η hdet
  have hn : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have := amb.isometry (algebraMap 𝔽 L c)
      rw [AlgHom.commutes] at this
      rw [this, Gf.norm_const c hc]
  set R : ℝ := 1 + ∑ j, ‖η j‖ with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ j, ‖η j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  choose BA hBA0 hBA using fun i k => x5b_atPt_bound hn S.h (S.A.adjugate i k) R hR1
  choose Bb hBb0 hBb using fun i => x5b_atPt_bound hn S.h (S.b i) R hR1
  set B : ℝ := ∑ i, ∑ k, BA i k + ∑ i, Bb i with hB
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hBA0 i k)
    (Finset.sum_nonneg fun i _ => hBb0 i)
  have hBAle : ∀ i k, BA i k ≤ B := fun i k => by
    have h1 : BA i k ≤ ∑ k', BA i k' :=
      Finset.single_le_sum (f := fun k' => BA i k') (fun k' _ => hBA0 i k') (Finset.mem_univ k)
    have h2 : ∑ k', BA i k' ≤ ∑ i', ∑ k', BA i' k' :=
      Finset.single_le_sum (f := fun i' => ∑ k', BA i' k') (fun i' _ =>
        Finset.sum_nonneg fun k' _ => hBA0 i' k') (Finset.mem_univ i)
    have : 0 ≤ ∑ i, Bb i := Finset.sum_nonneg fun i _ => hBb0 i
    linarith
  have hBble : ∀ i, Bb i ≤ B := fun i => by
    have h1 : Bb i ≤ ∑ i', Bb i' :=
      Finset.single_le_sum (f := fun i' => Bb i') (fun i' _ => hBb0 i') (Finset.mem_univ i)
    have : 0 ≤ ∑ i, ∑ k, BA i k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hBA0 i k
    linarith
  set d : ℕ := S.A.det.natDegree
  set q : ℝ := ‖Gf.θ‖
  have hq : 1 < q := Gf.one_lt_norm_theta
  have hqd : 0 < q ^ d := pow_pos (by linarith) _
  refine ⟨min ρ 1, B * q ^ d / ε + B, lt_min hρ one_pos, fun x hx => ?_⟩
  have hxρ : x ∈ S.fibreBall Gf amb η ρ := ⟨hx.1, fun j => (hx.2 j).trans (min_le_left _ _)⟩
  have hxR : ∀ j, ‖x j‖ ≤ R := by
    intro j
    have h1 : ‖x j‖ ≤ ‖amb.ι (η j)‖ + 1 := by
      calc ‖x j‖ = ‖(x j - amb.ι (η j)) + amb.ι (η j)‖ := by ring_nf
        _ ≤ ‖x j - amb.ι (η j)‖ + ‖amb.ι (η j)‖ := norm_add_le _ _
        _ ≤ 1 + ‖amb.ι (η j)‖ := add_le_add ((hx.2 j).trans (min_le_right _ _)) le_rfl
        _ = _ := add_comm _ _
    have h2 : ‖η j‖ ≤ ∑ j, ‖η j‖ :=
      Finset.single_le_sum (f := fun j => ‖η j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
    rw [amb.isometry] at h1
    linarith
  have ht0 : x (S.mark 0) = amb.ι Gf.θ := by rw [hx.1 0]; rfl
  have hnt0 : ‖x (S.mark 0)‖ = q := by rw [ht0, amb.isometry]
  have hdl : ε ≤ ‖((S.A.map (S.atPt x)).det).eval (x (S.mark 0))‖ := by
    rw [← x5b_det_eval]; exact hlow x hxρ
  have hdeg : (S.A.map (S.atPt x)).det.natDegree ≤ d := by
    rw [x5b_det_map]; exact Polynomial.natDegree_map_le
  have hadj : ∀ i k, gaussNormMv (Polynomial.eval₂ MvPolynomial.C
      (MvPolynomial.X (0 : Fin (S.h + 1))) ((S.A.map (S.atPt x)).adjugate i k)) ≤ B := by
    intro i k
    have : (S.A.map (S.atPt x)).adjugate = S.A.adjugate.map (S.atPt x) := by
      have := RingHom.map_adjugate (Polynomial.mapRingHom (aeval x).toRingHom) S.A
      simpa [FrobSystem.atPt, RingHom.mapMatrix_apply] using this.symm
    rw [this, Matrix.map_apply, FrobSystem.atPt, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
    exact (hBA i k x hxR).trans (hBAle i k)
  obtain ⟨Ainv, hA, hAb⟩ := x5b_ainv_of_det S.h S.D (S.A.map (S.atPt x)) (x (S.mark 0))
    (by rw [hnt0]; exact hq.le) d hdeg ε B hε hdl hadj
  refine ⟨Ainv, ?_, fun i k => ?_, fun i => ?_⟩
  · convert hA using 2
    ext i k
    simp only [Matrix.map_apply, FrobSystem.atPt, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
  · refine (hAb i k).trans ?_
    rw [hnt0]; linarith
  · refine (hBb i x hxR).trans ((hBble i).trans ?_)
    have : 0 ≤ B * q ^ d / ε := by positivity
    linarith

set_option synthInstance.maxHeartbeats 200000 in
/-- Bridge helper: on polynomials the embedding `𝒜_1 → GaussCompletion` is `gaussPoly ∘ eval₂ C X₀`. -/
theorem x5c_psToGauss_poly {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] (h : ℕ)
    (φ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (h + 1))
    (hC : ∀ a : M, φ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ = gaussC M (h + 1) a)
    (hX : φ ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ =
        gaussVar M (h + 1) 0) (a : Polynomial M) :
    ∃ hr : PowerSeries.IsRestricted 1 (a : PowerSeries M),
      φ ⟨(a : PowerSeries M), hr⟩ =
        gaussPoly M (h + 1) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨by simpa using (PowerSeries.IsRestricted.subring (R := M) 1).add_mem hp1 hq1, ?_⟩
    have := map_add φ ⟨(p : PowerSeries M), hp1⟩ ⟨(q : PowerSeries M), hq1⟩
    simp only [Polynomial.coe_add, Polynomial.eval₂_add, map_add]
    rw [← hp2, ← hq2, ← this]
    rfl
  | monomial n c =>
    have hm : PowerSeries.IsRestricted 1 ((Polynomial.monomial n c : Polynomial M) : PowerSeries M) := by
      simpa using PowerSeries.isRestricted_monomial (c := 1) n c
    refine ⟨hm, ?_⟩
    have e : (⟨((Polynomial.monomial n c : Polynomial M) : PowerSeries M), hm⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
        ⟨PowerSeries.C c, PowerSeries.isRestricted_C (c := 1) c⟩ *
          ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ ^ n := by
      apply Subtype.ext
      simp only [Polynomial.coe_monomial, Subring.coe_mul, Subring.coe_pow]
      rw [show (PowerSeries.monomial 1 (1:M)) = PowerSeries.X from rfl, PowerSeries.X_pow_eq]
      ext m
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial]
    rw [e, map_mul, map_pow, hC, hX]
    simp [gaussC, gaussVar]

end X5cAinvHelpers

set_option synthInstance.maxHeartbeats 200000 in
/-- **X5c-contract** (uniqueness of the solution of `σ_Q Δ = A Δ`, step (i) of X5c). If `A(t)` has
an inverse `Ainv` with entries of Gauss norm `≤ C` in the Gauss completion, and `Δ` has `‖Δ_i‖_1 ≤ δ`
with `C δ^{Q-1} < 1`, then `σ_Q Δ = A Δ` forces `Δ = 0`.
Proof route: `𝒜_1(M) ⊆` Gauss completion of `M(t)` (ring map, isometric for the radius-1 Gauss norm),
so `Δ = Ainv · σ_QΔ` there; `‖σ_Q f‖_1 = ‖f‖_1^Q`, hence `s := max ‖Δ_i‖ ≤ C δ^{Q-1} s`, `s = 0`. -/
theorem x5c_contract_core {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] (h D Q : ℕ) (hQ : 2 ≤ Q) (C δ : ℝ) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hCδ : C * δ ^ (Q - 1) < 1) (Ap : Matrix (Fin D) (Fin D) (Polynomial M))
    (Ainv : Matrix (Fin D) (Fin D) (GaussCompletion M (h + 1)))
    (hA : Ainv * (Ap.map fun a => gaussPoly M (h + 1)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a)) = 1)
    (hAb : ∀ i k, ‖Ainv i k‖ ≤ C) (Δ : Fin D → PowerSeries M) (hΔ : ∀ i, IsDisc 1 (Δ i))
    (hΔn : ∀ i, discNorm 1 (Δ i) ≤ δ)
    (heq : ∀ i, coeffPow Q (Δ i) = ∑ k, ((Ap i k : Polynomial M) : PowerSeries M) * Δ k) :
    ∀ i, Δ i = 0 := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (h + 1)) := isUltrametricDist_gaussCompletion
  obtain ⟨φ, hφC, hφX, hφn, hinj⟩ := exists_psToGauss (K := M) h
  have hQ0 : Q ≠ 0 := by omega
  have hnn : ∀ f : PowerSeries M, 0 ≤ discNorm 1 f := fun f =>
    PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)
  have hcoef : ∀ f : PowerSeries M, IsDisc 1 f → ∀ b, ‖PowerSeries.coeff b f‖ ≤ discNorm 1 f := by
    intro f hf b
    have hb := ((PowerSeries.isRestricted_iff' 1 f).mp hf).bddAbove_range
    have : discNorm 1 f = ⨆ i : ℕ, ‖PowerSeries.coeff i f‖ * 1 ^ i := PowerSeries.gaussNorm_eq _ _ _
    rw [this]
    simpa using le_ciSup (f := fun i : ℕ => ‖PowerSeries.coeff i f‖ * 1 ^ i) (by simpa using hb) b
  set s : ℝ := ⨆ i, discNorm 1 (Δ i) with hs
  have hsi : ∀ i, discNorm 1 (Δ i) ≤ s := fun i =>
    le_ciSup (f := fun i => discNorm 1 (Δ i)) (Finite.bddAbove_range _) i
  have hs0 : 0 ≤ s := by
    rcases isEmpty_or_nonempty (Fin D) with hE | hE
    · simp [hs]
    · obtain ⟨i⟩ := hE; exact (hnn _).trans (hsi i)
  have hsδ : s ≤ δ := Real.iSup_le hΔn hδ
  -- the Frobenius-power series
  have hσr : ∀ i, IsDisc 1 (coeffPow Q (Δ i)) := by
    intro i
    have ht := (PowerSeries.isRestricted_iff' 1 (Δ i)).mp (hΔ i)
    rw [IsDisc, PowerSeries.isRestricted_iff']
    have h2 := ht.pow Q
    simp only [one_pow, mul_one] at ht ⊢
    have h3 : Filter.Tendsto (fun b => ‖PowerSeries.coeff b (Δ i)‖ ^ Q) Filter.atTop (nhds 0) := by
      simpa [zero_pow hQ0] using ht.pow Q
    simpa [coeffPow, norm_pow] using h3
  have hσn : ∀ i, discNorm 1 (coeffPow Q (Δ i)) ≤ s ^ Q := by
    intro i
    have : discNorm 1 (coeffPow Q (Δ i)) = ⨆ b : ℕ, ‖PowerSeries.coeff b (coeffPow Q (Δ i))‖ * 1 ^ b :=
      PowerSeries.gaussNorm_eq _ _ _
    rw [this]
    refine Real.iSup_le (fun b => ?_) (pow_nonneg hs0 _)
    simp only [coeffPow, PowerSeries.coeff_mk, norm_pow, one_pow, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hcoef _ (hΔ i) b).trans (hsi i)) Q
  -- polynomial coefficients as restricted series
  choose hr hrφ using fun i k => x5c_psToGauss_poly h φ hφC hφX (Ap i k)
  let P : Fin D → Fin D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun i k => ⟨(Ap i k : PowerSeries M), hr i k⟩
  let Dl : Fin D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) := fun i => ⟨Δ i, hΔ i⟩
  let Sg : Fin D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun i => ⟨coeffPow Q (Δ i), hσr i⟩
  have hSg : ∀ i, Sg i = ∑ k, P i k * Dl k := by
    intro i
    apply Subtype.ext
    simp only [Sg, P, Dl]
    rw [heq i]
    simp
  have hmain : ∀ i, φ (Dl i) = ∑ j, Ainv i j * φ (Sg j) := by
    intro i
    have h1 : ∀ j, φ (Sg j) = ∑ k, (Ap.map fun a => gaussPoly M (h + 1)
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a)) j k * φ (Dl k) := by
      intro j
      rw [hSg j, map_sum φ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hrφ]; rfl
    have h2 : φ (Dl i) = ∑ k, (1 : Matrix (Fin D) (Fin D) _) i k * φ (Dl k) := by
      simp [Matrix.one_apply]
    rw [h2, ← hA]
    simp only [Matrix.mul_apply, h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbound : s ≤ C * s ^ Q := by
    rcases isEmpty_or_nonempty (Fin D) with hE | hE
    · have h0 : s = 0 := by simp [hs]
      rw [h0]; simp [zero_pow hQ0]
    refine Real.iSup_le (fun i => ?_) (mul_nonneg (by linarith) (pow_nonneg hs0 _))
    have e1 : discNorm 1 (Δ i) = ‖φ (Dl i)‖ := (hφn (Dl i)).symm
    rw [e1]
    rw [hmain i]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (by linarith) (pow_nonneg hs0 _)) fun j _ => ?_
    refine (norm_mul_le _ _).trans ?_
    have : ‖φ (Sg j)‖ ≤ s ^ Q := by
      rw [hφn]; exact hσn j
    exact mul_le_mul (hAb i j) this (norm_nonneg _) (by linarith)
  have hs_zero : s = 0 := by
    have hpow : s ^ Q = s ^ (Q - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    have hle : s ^ (Q - 1) ≤ δ ^ (Q - 1) := pow_le_pow_left₀ hs0 hsδ _
    have : C * s ^ (Q - 1) ≤ C * δ ^ (Q - 1) := mul_le_mul_of_nonneg_left hle (by linarith)
    rw [hpow] at hbound
    have h1 : s ≤ (C * δ ^ (Q - 1)) * s :=
      calc s ≤ C * (s ^ (Q - 1) * s) := hbound
        _ = (C * s ^ (Q - 1)) * s := by ring
        _ ≤ (C * δ ^ (Q - 1)) * s := mul_le_mul_of_nonneg_right this hs0
    by_contra hne
    have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    have h2 : (C * δ ^ (Q - 1)) * s < 1 * s := mul_lt_mul_of_pos_right hCδ hpos
    linarith
  intro i
  have h0 : discNorm 1 (Δ i) = 0 :=
    le_antisymm (hs_zero ▸ hsi i) (hnn _)
  have : φ (Dl i) = 0 := by
    rw [← norm_eq_zero, hφn]; exact h0
  have : Dl i = 0 := hinj (by rw [this, map_zero])
  simpa [Dl] using congrArg Subtype.val this

section X5cUniqueGen

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

theorem x5c_coeffPow_sub {M : Type*} [Field M] (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQ : ∃ s, 1 ≤ s ∧ Q = p ^ s) (f g : PowerSeries M) :
    coeffPow Q (f - g) = coeffPow Q f - coeffPow Q g := by
  obtain ⟨s, -, rfl⟩ := hQ
  ext b
  simp [coeffPow, sub_pow_char_pow]

theorem x5c_disc_mono {M : Type*} [NormedField M] (q : ℝ) (hq : 1 ≤ q) (f : PowerSeries M)
    (hf : IsDisc q f) : IsDisc 1 f ∧ discNorm 1 f ≤ discNorm q f := by
  have ht := (PowerSeries.isRestricted_iff' q f).mp hf
  have hbd := ht.bddAbove_range
  have hle : ∀ b, ‖PowerSeries.coeff b f‖ * 1 ^ b ≤ ‖PowerSeries.coeff b f‖ * q ^ b := fun b => by
    rw [one_pow, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hq)
  refine ⟨?_, ?_⟩
  · rw [IsDisc, PowerSeries.isRestricted_iff']
    exact squeeze_zero (fun b => by positivity) hle ht
  · have e1 : discNorm 1 f = ⨆ i : ℕ, ‖PowerSeries.coeff i f‖ * 1 ^ i := PowerSeries.gaussNorm_eq _ _ _
    have e2 : discNorm q f = ⨆ i : ℕ, ‖PowerSeries.coeff i f‖ * q ^ i := PowerSeries.gaussNorm_eq _ _ _
    rw [e1, e2]
    refine Real.iSup_le (fun b => (hle b).trans ?_) ?_
    · exact le_ciSup (f := fun i : ℕ => ‖PowerSeries.coeff i f‖ * q ^ i) hbd b
    · exact Real.iSup_nonneg fun i => by positivity

theorem x5c_discNorm_sub_le {M : Type*} [NormedField M] [IsUltrametricDist M] {ρ : ℝ}
    (hρ : 0 < ρ) {f g : PowerSeries M} (hf : IsDisc ρ f) (hg : IsDisc ρ g) :
    IsDisc ρ (f - g) ∧ discNorm ρ (f - g) ≤ max (discNorm ρ f) (discNorm ρ g) := by
  have hng : IsDisc ρ (-g) := (PowerSeries.IsRestricted.subring (R := M) ρ).neg_mem hg
  have hn : discNorm ρ (-g) = discNorm ρ g := by
    unfold discNorm
    rw [PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq]
    simp
  refine ⟨(PowerSeries.IsRestricted.subring (R := M) ρ).sub_mem hf hg, ?_⟩
  rw [sub_eq_add_neg, ← hn]
  exact discNorm_add_le hρ hf hng

theorem x5c_unique_gen {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] {L : Type*} [NormedField L] [Algebra 𝔽 L]
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [IsAlgClosed M] [Algebra 𝔽 M] (p : ℕ) [Fact p.Prime] [CharP M p]
    (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (hmk : ∀ i, η (S.mark i) = Gf.marking i)
    (Xs : Set (Fin S.m → M))
    (Gx Gt : (Fin S.m → M) → Fin S.D → PowerSeries M) (C₀ Λ ρ₀ : ℝ) (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ)
    (hρ₀ : 0 < ρ₀)
    (hGη : Gx (fun j => amb.ι (η j)) = Gt (fun j => amb.ι (η j)))
    (hdx : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hdt : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gt x i))
    (hlx : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hlt : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gt x i - Gt x' i) ≤ Λ * ⨆ j, ‖x j - x' j‖)
    (hex : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ Xs → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (het : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ Xs → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gt x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gt x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (hAinv : ∃ ρ₃ C₃ : ℝ, 0 < ρ₃ ∧ ∀ x ∈ S.fibreBall Gf amb η ρ₃,
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
      (Ainv * (S.A.map fun a => gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (MvPolynomial.aeval x).toRingHom) (MvPolynomial.X 0) a)) = 1) ∧
      (∀ i k, ‖Ainv i k‖ ≤ C₃)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S.fibreBall Gf amb η ρ, x ∈ Xs → Gx x = Gt x := by
  classical
  haveI : CharP 𝔽 p := (algebraMap 𝔽 M).charP (algebraMap 𝔽 M).injective p
  have hQp : ∃ s, 1 ≤ s ∧ Fintype.card 𝔽 = p ^ s := by
    obtain ⟨n, -, hn⟩ := FiniteField.card 𝔽 p
    exact ⟨(n : ℕ), n.pos, hn⟩
  obtain ⟨ρ₃, C₃, hρ₃, hAi⟩ := hAinv
  set C : ℝ := max 1 C₃ with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC3 : C₃ ≤ C := le_max_right _ _
  set K : ℝ := C₀ + Λ with hK
  have hK0 : 0 ≤ K := add_nonneg hC₀ hΛ
  set ρ : ℝ := min (min ρ₀ ρ₃) (1 / ((K + 1) * (C + 1))) with hρdef
  have hρpos : 0 < ρ := lt_min (lt_min hρ₀ hρ₃) (by positivity)
  have hρle : ρ ≤ 1 / ((K + 1) * (C + 1)) := min_le_right _ _
  have hq1 : 1 ≤ ‖Gf.θ‖ := Gf.one_lt_norm_theta.le
  have hmono : ∀ r r' : ℝ, r ≤ r' → ∀ x ∈ S.fibreBall Gf amb η r, x ∈ S.fibreBall Gf amb η r' :=
    fun r r' h x hx => ⟨hx.1, fun j => (hx.2 j).trans h⟩
  have hcenter : ∀ r : ℝ, 0 ≤ r → (fun j => amb.ι (η j)) ∈ S.fibreBall Gf amb η r := by
    intro r hr
    refine ⟨fun i => ?_, fun j => by simpa using hr⟩
    show amb.ι (η (S.mark i)) = amb.ι (Gf.marking i)
    rw [hmk i]
  refine ⟨ρ, hρpos, fun x hx hxX => ?_⟩
  have hx0 : x ∈ S.fibreBall Gf amb η ρ₀ := hmono _ _ ((min_le_left _ _).trans (min_le_left _ _)) x hx
  have hx3 : x ∈ S.fibreBall Gf amb η ρ₃ := hmono _ _ ((min_le_left _ _).trans (min_le_right _ _)) x hx
  have hc0 : (fun j => amb.ι (η j)) ∈ S.fibreBall Gf amb η ρ₀ := hcenter _ hρ₀.le
  obtain ⟨Ainv, hA, hAb⟩ := hAi x hx3
  -- the sup bound
  have hs : (⨆ j, ‖x j - amb.ι (η j)‖) ≤ ρ := Real.iSup_le (fun j => hx.2 j) hρpos.le
  have hs0 : 0 ≤ ⨆ j, ‖x j - amb.ι (η j)‖ := Real.iSup_nonneg fun j => norm_nonneg _
  set Δ : Fin S.D → PowerSeries M := fun i => Gx x i - Gt x i with hΔdef
  have hqpos : 0 < ‖Gf.θ‖ := by linarith
  have hΔdisc : ∀ i, IsDisc ‖Gf.θ‖ (Δ i) := fun i =>
    (x5c_discNorm_sub_le hqpos (hdx x hx0 i) (hdt x hx0 i)).1
  have hΔn : ∀ i, discNorm ‖Gf.θ‖ (Δ i) ≤ K * ρ := by
    intro i
    have e1 : Δ i = (Gx x i - Gx (fun j => amb.ι (η j)) i) - (Gt x i - Gt (fun j => amb.ι (η j)) i) := by
      simp only [hΔdef, hGη]; ring
    have d1 := hdx _ hc0 i
    have d2 := hdt _ hc0 i
    have s1 := x5c_discNorm_sub_le hqpos (hdx x hx0 i) d1
    have s2 := x5c_discNorm_sub_le hqpos (hdt x hx0 i) d2
    have s3 := x5c_discNorm_sub_le hqpos s1.1 s2.1
    rw [e1]
    have l1 := hlx x hx0 _ hc0 i
    have l2 := hlt x hx0 _ hc0 i
    refine s3.2.trans (max_le ?_ ?_)
    · refine l1.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hs hC₀, mul_nonneg hΛ hρpos.le]
    · refine l2.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hs hΛ, mul_nonneg hC₀ hρpos.le]
  have hmono1 := fun i => x5c_disc_mono ‖Gf.θ‖ hq1 (Δ i) (hΔdisc i)
  set δ : ℝ := K * ρ with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hK0 hρpos.le
  have hδC : δ ≤ 1 / (C + 1) := by
    have h1 : δ ≤ (K + 1) * ρ := by nlinarith
    refine h1.trans ?_
    calc (K + 1) * ρ ≤ (K + 1) * (1 / ((K + 1) * (C + 1))) :=
          mul_le_mul_of_nonneg_left hρle (by positivity)
      _ = 1 / (C + 1) := by field_simp
  have hδ1 : δ ≤ 1 := hδC.trans (by rw [div_le_one (by positivity)]; linarith)
  have hQ2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hCδ : C * δ ^ (Fintype.card 𝔽 - 1) < 1 := by
    have h1 : δ ^ (Fintype.card 𝔽 - 1) ≤ δ := pow_le_of_le_one hδ0 hδ1 (by omega)
    calc C * δ ^ (Fintype.card 𝔽 - 1) ≤ C * (1 / (C + 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans hδC) (by linarith)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have heq : ∀ i, coeffPow (Fintype.card 𝔽) (Δ i) =
      ∑ k, (((S.A.map (S.atPt x)) i k : Polynomial M) : PowerSeries M) * Δ k := by
    intro i
    have hQ' := hQp
    simp only [hΔdef]
    rw [x5c_coeffPow_sub p _ hQ', hex x hx0 hxX i, het x hx0 hxX i]
    simp only [Matrix.map_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hzero := x5c_contract_core S.h S.D (Fintype.card 𝔽) hQ2 C δ hC1 hδ0 hCδ
    (S.A.map (S.atPt x)) Ainv
    (by
      convert hA using 2
      ext i k
      simp only [Matrix.map_apply, FrobSystem.atPt, Polynomial.coe_mapRingHom,
        Polynomial.eval₂_map])
    (fun i k => (hAb i k).trans hC3) Δ (fun i => (hmono1 i).1)
    (fun i => (hmono1 i).2.trans (hΔn i)) heq
  funext i
  exact sub_eq_zero.mp (hzero i)

end X5cUniqueGen

section X5bTateGen

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

lemma x5b_coeff_addX_single {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q)
    (a : ℕ → C) (i : Fin n) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i (Q ^ k)) (addX Q a i) = a k := by
  classical
  change (if h : ∃ k', Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ k')
    then a (Nat.find h) else 0) = a k
  have hex : ∃ k', Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ k') := ⟨k, rfl⟩
  rw [dif_pos hex]
  congr 1
  have h := congrArg (fun t : Fin n →₀ ℕ => t i) (Nat.find_spec hex)
  simp only [Finsupp.single_eq_same] at h
  exact (Nat.pow_right_injective hQ h).symm

lemma x5b_coeff_addX_of_not_mem_range {C : Type*} [Field C] {n : ℕ} (Q : ℕ)
    (a : ℕ → C) (i : Fin n) {t : Fin n →₀ ℕ}
    (ht : ¬ ∃ k : ℕ, t = Finsupp.single i (Q ^ k)) :
    MvPowerSeries.coeff t (addX Q a i) = 0 := by
  classical
  change (if h : ∃ k : ℕ, t = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0) = 0
  exact dif_neg ht

lemma x5b_addX_isRestricted {Lc : Type*} [NormedField Lc] [IsUltrametricDist Lc]
    {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → Lc)
    (i : Fin n) (r : ℝ) (hr : 0 < r)
    (ha : Filter.Tendsto (fun m => ‖a m‖ * r ^ (Q ^ m)) Filter.atTop (nhds 0)) :
    MvPowerSeries.IsRestricted (fun _ : Fin n => r) (addX Q a i) := by
  classical
  rw [MvPowerSeries.IsRestricted]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let g : ℕ → Fin n →₀ ℕ := fun k => Finsupp.single i (Q ^ k)
  have hginj : Function.Injective g := by
    intro k l hkl
    have h := congrArg (fun t : Fin n →₀ ℕ => t i) hkl
    simp [g] at h
    exact Nat.pow_right_injective hQ h
  have hconv := ha
  have hev : ∀ᶠ k in Filter.atTop,
      dist (‖a k‖ * r ^ (Q ^ k)) 0 < ε :=
    hconv (Metric.ball_mem_nhds 0 hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hfinite : ∀ᶠ t in Filter.cofinite, t ∉ (Finset.range N).image g :=
    Finset.eventually_cofinite_notMem _
  filter_upwards [hfinite] with t ht
  by_cases hrange : ∃ k, t = g k
  · obtain ⟨k, rfl⟩ := hrange
    have hkN : N ≤ k := by
      by_contra hlt
      exact ht (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hcoeff : MvPowerSeries.coeff (g k) (addX Q a i) = a k :=
      x5b_coeff_addX_single Q hQ a i k
    have hprod : (g k).prod (fun _ e => r ^ e) = r ^ (Q ^ k) := by
      simp [g, Finsupp.prod_single_index]
    rw [hcoeff, hprod]
    exact hN k hkN
  · have hcoeff : MvPowerSeries.coeff t (addX Q a i) = 0 := by
      apply x5b_coeff_addX_of_not_mem_range
      rintro ⟨k, hk⟩
      exact hrange ⟨k, hk⟩
    rw [hcoeff]
    simp
    exact hε


theorem x5b_exists_addTate {Lc : Type*} [NormedField Lc] [IsUltrametricDist Lc] [CompleteSpace Lc]
    {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → Lc)
    (i : Fin n) (r : ℝ) (hr : 0 < r)
    (ha : Filter.Tendsto (fun m => ‖a m‖ * r ^ (Q ^ m)) Filter.atTop (nhds 0)) :
    ∃ f : PolydiscAlg Lc n r, (f : MvPowerSeries (Fin n) Lc) = addX Q a i ∧
      ∀ {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
        (ι : Lc →+* E) (hι : ∀ x, ‖ι x‖ = ‖x‖) (u : Fin n → E) (hu : ∀ j, ‖u j‖ ≤ r),
        polydiscEval ι hι u hu f = addConst Q (fun m => ι (a m)) (u i) := by
  classical
  let f : PolydiscAlg Lc n r := ⟨addX Q a i, x5b_addX_isRestricted Q hQ a i r hr ha⟩
  refine ⟨f, rfl, ?_⟩
  intro E _ _ _ ι hι u hu
  have hsum := MvPowerSeries.hasSum_restrictedEval₂ (c := fun _ : Fin n => r)
    ι u (fun x => (hι x).le) hu f
  rw [polydiscEval]
  rw [← hsum.tsum_eq]
  let g : ℕ → Fin n →₀ ℕ := fun k => Finsupp.single i (Q ^ k)
  have hginj : Function.Injective g := by
    intro k l hkl
    have h := congrArg (fun t : Fin n →₀ ℕ => t i) hkl
    simp [g] at h
    exact Nat.pow_right_injective hQ h
  have hsupp : Function.support
      (fun ν : Fin n →₀ ℕ => TauCeti.Huber.weightedEvalTerm ι u (addX Q a i) ν) ⊆
      Set.range g := by
    intro ν hν
    by_contra hnot
    have hcoeff0 : MvPowerSeries.coeff ν (addX Q a i) = 0 := by
      apply x5b_coeff_addX_of_not_mem_range
      rintro ⟨k, hk⟩
      exact hnot ⟨k, hk.symm⟩
    exact hν (by simp [TauCeti.Huber.weightedEvalTerm_def, hcoeff0])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  rw [tsum_range (fun ν : Fin n →₀ ℕ =>
    TauCeti.Huber.weightedEvalTerm ι u (addX Q a i) ν) hginj]
  rw [addConst]
  apply tsum_congr
  intro k
  rw [TauCeti.Huber.weightedEvalTerm_def, x5b_coeff_addX_single Q hQ a i k]
  simp [g, Finsupp.single_apply]

theorem x5b_addTate1 {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → M)
    (ha : Filter.Tendsto (fun m => ‖a m‖) Filter.atTop (nhds 0)) (i : Fin n) :
    ∃ g : TateAlg M n, ∀ (y : Fin n → M) (hy : ∀ j, ‖y j‖ ≤ 1),
      tateEval y hy g = addConst Q a (y i) := by
  obtain ⟨f, -, hf⟩ := x5b_exists_addTate (Lc := M) (n := n) Q hQ a i 1 one_pos
    (by simpa using ha)
  refine ⟨f, fun y hy => ?_⟩
  exact hf (RingHom.id M) (fun _ => rfl) y hy

theorem x5b_tate_core {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] (p : ℕ) [Fact p.Prime] [CharP M p] (Q : ℕ)
    (hQp : ∃ s, 1 ≤ s ∧ Q = p ^ s) (c ℓ : ℕ → M)
    (hc : ∀ R : ℝ, Summable fun m => ‖c m‖ * R ^ (Q ^ m)) (ρ : ℝ) (hρ : 0 < ρ)
    (hℓ : Summable fun m => ‖ℓ m‖ * ρ ^ (Q ^ m)) (ϖ : M) (hϖ0 : 0 < ‖ϖ‖) (hϖ : ‖ϖ‖ ≤ ρ)
    (z : M) {n : ℕ} (i : Fin n) :
    ∃ g : TateAlg M n, ∀ (y : Fin n → M) (hy : ∀ j, ‖y j‖ ≤ 1),
      tateEval y hy g = addConst Q c (z + addConst Q ℓ (ϖ * y i)) := by
  have hQ2 : 2 ≤ Q := by
    obtain ⟨s, hs, rfl⟩ := hQp
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hs
  obtain ⟨d, hd, hcomp⟩ := x5b_comp_addConst p Q hQp c ℓ hc ρ hρ hℓ
  have hat : Filter.Tendsto (fun k => ‖d k * ϖ ^ (Q ^ k)‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hd.tendsto_atTop_zero
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hϖ _) (norm_nonneg _)
  obtain ⟨f, hf⟩ := x5b_addTate1 Q hQ2 (fun k => d k * ϖ ^ (Q ^ k)) hat i
  refine ⟨algebraMap M (TateAlg M n) (addConst Q c z) + f, fun y hy => ?_⟩
  have hent := hc
  rw [map_add, hf y hy]
  have e1 : tateEval y hy (algebraMap M (TateAlg M n) (addConst Q c z)) = addConst Q c z := by
    simp [tateEval, MvPowerSeries.restrictedEval₂_algebraMap]
  rw [e1]
  have hw : ‖ϖ * y i‖ ≤ ρ := by
    rw [norm_mul]
    calc ‖ϖ‖ * ‖y i‖ ≤ ‖ϖ‖ * 1 := mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)
      _ ≤ ρ := by simpa using hϖ
  rw [x5_addConst_add p Q hQp c hc z _, hcomp _ hw]
  congr 1
  unfold addConst
  refine tsum_congr fun m => ?_
  rw [mul_pow]; ring

end X5bTateGen

end X5cGeneric

/-- **X5b helper** (for `x5b_co_entire`): a nonnegative sequence with `a m ≤ B^{Q^m (C - m/r)}`,
`B > 1`, `Q ≥ 2`, gives `∑ a_m R^{Q^m}` summable for every real `R`. Proof route: with
`S = max |R| 1`, `a_m S^{Q^m} ≤ (B^{C - m/r} S)^{Q^m}`, the base is `< 1/2` eventually (the
exponent tends to `-∞`), and `(1/2)^{Q^m} ≤ (1/2)^m` (`m ≤ Q^m`); comparison with the geometric
series. -/
private lemma x5b_summable_growth {B C : ℝ} (hB : 1 < B) {Q r : ℕ} (hQ : 2 ≤ Q) (hr : 0 < r)
    (a : ℕ → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha : ∀ m, a m ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ)))) (R : ℝ) :
    Summable (fun m => a m * R ^ (Q ^ m)) := by
  have hB0 : 0 ≤ B := by linarith
  set S : ℝ := max |R| 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp : Filter.Tendsto (fun m : ℕ => C - (m : ℝ) / (r : ℝ)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (r : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hrpos tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => -((m : ℝ) / (r : ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    have h3 := Filter.tendsto_atBot_add_const_left Filter.atTop C h2
    refine h3.congr fun m => ?_
    simp only [sub_eq_add_neg]
  have hlim : Filter.Tendsto (fun m : ℕ => B ^ (C - (m : ℝ) / (r : ℝ)) * S) Filter.atTop
      (nhds 0) := by
    have h4 := ((tendsto_rpow_atBot_of_base_gt_one B hB).comp hexp).mul_const S
    rw [zero_mul] at h4
    exact h4
  have hev : ∀ᶠ m : ℕ in Filter.atTop, B ^ (C - (m : ℝ) / (r : ℝ)) * S ≤ (1 / 2 : ℝ) :=
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun m hm => hm.le
  have hbound : ∀ᶠ m : ℕ in Filter.atTop, a m * S ^ (Q ^ m) ≤ (1 / 2 : ℝ) ^ (Q ^ m) := by
    filter_upwards [hev] with m hm
    have hpow : B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) =
        (B ^ (C - (m : ℝ) / (r : ℝ))) ^ (Q ^ m) := by
      rw [← Real.rpow_natCast (B ^ (C - (m : ℝ) / (r : ℝ))) (Q ^ m), ← Real.rpow_mul hB0]
      congr 1
      push_cast
      ring
    calc a m * S ^ (Q ^ m)
        ≤ B ^ ((Q : ℝ) ^ m * (C - (m : ℝ) / (r : ℝ))) * S ^ (Q ^ m) :=
          mul_le_mul_of_nonneg_right (ha m) (pow_nonneg hS0 _)
      _ = (B ^ (C - (m : ℝ) / (r : ℝ)) * S) ^ (Q ^ m) := by
          rw [hpow, mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ (Q ^ m) :=
          pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hB0 _) hS0) hm (Q ^ m)
  have hmQ : ∀ m : ℕ, m ≤ Q ^ m := fun m => (Nat.lt_pow_self (by omega : 1 < Q)).le
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) := summable_geometric_two
  have hsumS : Summable (fun m => a m * S ^ (Q ^ m)) := by
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [hbound] with m hm
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 m) (pow_nonneg hS0 _))]
    exact hm.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hmQ m))
  refine Summable.of_norm_bounded hsumS (fun m => ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha0 m), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg R) (le_max_left _ _) _) (ha0 m)

section TransferSystem

variable {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
  (F : Family Fq K) (D₀ : ℕ) (sel : Fin D₀ → F.FunIdx)
  {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K] (p : ℕ) [Fact p.Prime]
  (hQ : ∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s)
  {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] [CharP Lc p]
  (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖)
  (hθ : ιK Gc.θ = theta Fq K)
  (co : F.ObsIdx → ℕ → Lc) (hco : ∀ j m, ιK (co j m) = F.obsCoeff j m)
  (cf : Fin F.n → ℕ → ℕ → Lc) (hcf : ∀ i b m, ιK (cf i b m) = (F.φ i).funCoeff b m)
  (a : ℤ) (m' : ℕ) (e : Fin m' → F.ObsIdx)
  (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
  (ψ : Fin D₀ → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
  (g : ℕ) (γ : Fin g → Lc)
  (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))) (H : ℕ)
  (he : ∀ j, ∃ k, e k = j)
  (hφ : ∀ k, MvPowerSeries.map ιK.toRingHom (φ k : MvPowerSeries (Fin F.n) Lc) =
    F.obsSeries (e k))
  (hψ : ∀ i b, MvPowerSeries.map ιK.toRingHom (ψ i b : MvPowerSeries (Fin F.n) Lc) =
    F.funSeries (sel i) b)
  (hγκ : ∀ i j, ∃ l, ιK (γ l) = (F.φ i).κ j)
  (hγinv : ∀ i, ∃ l, ιK (γ l) = ((F.φ i).κ (F.φ i).r)⁻¹)
  (hfun : ∀ (E : Type u) [Field E]
      (ev : @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)) →+* E),
      RingHom.ker ev = 𝔓 →
      AlgebraicIndependent (RatFunc E) (fun i : Fin D₀ =>
        (HahnSeries.ofPowerSeries ℤ E (PowerSeries.mk fun b => ev (ψ i b)) : LaurentSeries E)))
  (L : Type u) [NontriviallyNormedField L] [Algebra 𝔽 L] [CharP L p]
  (G : GaussField 𝔽 L (0 + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
  (u : Fin F.n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-a))
  (hGθ : G.θ = ιc Gc.θ)
  (hker : ∀ f, (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
        polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓)
  (hiso : letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
     let φu : Fin m' → L := fun k => polydiscEval ιc.toRingHom hιc u hu (φ k)
     let η : Fin (1 + (0 + H) + g + F.n + m') → L :=
       Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) G.ζ)
         (fun l => ιc (γ l))) u) φu
     ∀ (M : Type u) [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
       [IsAlgClosed M] [Algebra 𝔽 M] (ιM : L →ₐ[𝔽] M) (hιM : ∀ x, ‖ιM x‖ = ‖x‖),
       ∃ ρ : ℝ, 0 < ρ ∧ ∀ x' ∈ Var.locus 𝔽 M (fun i => ιM (η i)),
         (∀ i : Fin (1 + (0 + H)), x' (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))) =
            ιM (η (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))))) →
         (∀ i, ‖x' i - ιM (η i)‖ ≤ ρ) →
         (∀ (hu' : ∀ i, ‖x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))‖ ≤
              ‖Gc.θ‖ ^ (-a)) (k : Fin m'),
            x' (Fin.natAdd (1 + (0 + H) + g + F.n) k) =
              polydiscEval (ιM.comp ιc).toRingHom (fun x => (hιM (ιc x)).trans (hιc x))
                (fun i => x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))) hu' (φ k)) →
         x' = fun i => ιM (η i))

include p hQ hιK hθ hco hcf he hφ hψ hγκ hγinv hfun hGθ hker hiso

/-- **X4a-transport** (E5d `comp_series` transported from `K` to `M`, `sec:transfer`: "For each
module apply `J_{l_i-1}` to (comp)"). For module `i` there is a polynomial matrix `P` and column `B`
(over the coordinates of `special`) such that the base (comp) at `σ_{Q₀}` holds for the columns
`𝒢_{0,j} = funColM ⟨i,(0,j)⟩` at every admissible point; the coefficients `θ^{Q₀}`, `κ_j^{Q₀}`,
`v^{Q₀}` are monomials in the coordinates (`hγκ`, `hγinv`, `he`). The entries are fixed by the
coefficient Frobenius up to `x ↦ x^{Q₀}`, and `det P` has the `det_Amat` shape at the coordinate
`κ_r^{-1}` (`lI` with `ιK (γ lI) = κ_r^{-1}`).
Proof route: the coefficient identities of `comp_series` are polynomial identities in `Lc`
(`hcf`, `hco`, `hθ`), injectivity of `ιK`, transport along `amb.ι ∘ ιc`. -/
theorem x4a_mod_transport {M : Type u} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] [IsAlgClosed M] [Algebra 𝔽 M] [CharP M p] (amb : AmbientData 𝔽 L M)
    (i : Fin F.n) :
    ∃ (P : Matrix (Fin (F.φ i).r) (Fin (F.φ i).r)
        (Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽)))
      (B : Fin (F.φ i).r → Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽)),
      (∀ x : Fin (1 + (0 + H) + g + F.n + m') → M,
        x (tIdxθ H g F.n m') = amb.ι G.θ →
        (∀ l, x (tIdxγ H g F.n m' l) = amb.ι (ιc (γ l))) →
        ∀ u' : Fin F.n → M,
        (∀ k i', e k = F.expObs i' → x (tIdxObs H g F.n m' k) =
          addConst (F.φ i').Q0 (fun m => amb.ι (ιc (co (F.expObs i') m))) (u' i')) →
        ∀ j : Fin (F.φ i).r,
        coeffPow (F.φ i).Q0
            (F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, j)⟩) =
          ∑ k, ((Polynomial.mapRingHom (aeval x).toRingHom (P j k) : Polynomial M) :
              PowerSeries M) *
              F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, k)⟩ +
            ((Polynomial.mapRingHom (aeval x).toRingHom (B j) : Polynomial M) :
              PowerSeries M)) ∧
      (∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (j k : Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (P j k) : Polynomial M) : PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom (P j k) :
            Polynomial M) : PowerSeries M)) ∧
      (∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (j : Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (B j) : Polynomial M) : PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom (B j) :
            Polynomial M) : PowerSeries M)) ∧
      (∃ lI : Fin g, ιK (γ lI) = ((F.φ i).κ (F.φ i).r)⁻¹ ∧
        P.det = Polynomial.C (MvPolynomial.C ((-1 : 𝔽) ^ ((F.φ i).r - 1)) *
            MvPolynomial.X (tIdxγ H g F.n m' lI) ^ (F.φ i).Q0) *
          (Polynomial.X - Polynomial.C (MvPolynomial.X (tIdxθ H g F.n m') ^ (F.φ i).Q0))) := by
  classical
  obtain ⟨s0, hs0, hcard⟩ := hQ i
  have hQ0def : (F.φ i).Q0 = Fintype.card Fq ^ (F.φ i).s := rfl
  obtain ⟨ε, hε⟩ := exists_constEmb (Fq := Fq) (𝔽 := 𝔽) (K := K)
    ⟨(F.φ i).s * s0, by rw [hcard, hQ0def, ← pow_mul]⟩
  -- the characteristic: `Q₀` is a power of `p`
  have hchar𝔽 : CharP 𝔽 p := (Algebra.charP_iff 𝔽 Lc p).mpr inferInstance
  obtain ⟨n𝔽, -, hn𝔽⟩ := FiniteField.card 𝔽 p
  have hQp : ∃ e : ℕ, (F.φ i).Q0 = p ^ e := by
    have hdvd : (F.φ i).Q0 ∣ p ^ (n𝔽 : ℕ) := by
      rw [← hn𝔽, hcard]
      exact dvd_pow_self _ (by omega)
    obtain ⟨e, -, he'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
    exact ⟨e, he'⟩
  obtain ⟨ep, hep⟩ := hQp
  set ρ := ratHom ε ιK Gc.θ hθ hε with hρ
  set ψ : Lc →+* M := (amb.ι.comp ιc).toRingHom with hψ
  letI algM : Algebra (RatFunc Fq) M := (ψ.comp ρ).toAlgebra
  let T : MTransport Fq K Lc M :=
    ⟨ρ, (ιK : Lc →+* K), ψ, ιK_comp_ratHom ε ιK Gc.θ hθ hε, rfl⟩
  haveI hKinf : KinfAlg Fq M := T.kinfAlg (fun x => hιK x)
    (fun x => (amb.isometry (ιc x)).trans (hιc x)) inferInstance inferInstance
  choose lk hlk using hγκ i
  obtain ⟨lI, hlI⟩ := hγinv i
  obtain ⟨kobs, hkobs⟩ := he (F.expObs i)
  let κt : ℕ → Lc := fun j => γ (lk j)
  have hκt : ∀ j, T.ιK (κt j) = (F.φ i).κ j := hlk
  let φM : DrinfeldData Fq M := T.data (F.φ i) κt hκt
  have hθρ : T.ρ RatFunc.X = Gc.θ := ratHom_X ε ιK Gc.θ hθ hε
  have hexpc : ∀ m, T.ιK (co (F.expObs i) m) = (F.φ i).expCoeff m := fun m => hco _ m
  have hφexp : ∀ m, φM.expCoeff m = ψ (co (F.expObs i) m) :=
    T.data_expCoeff (F.φ i) κt hκt Gc.θ hθρ _ hexpc
  have hφfun : ∀ b m, φM.funCoeff b m = ψ (cf i b m) :=
    T.data_funCoeff (F.φ i) κt hκt Gc.θ hθρ _ hexpc (cf i) (fun b m => hcf i b m)
  have hθM : theta Fq M = ψ Gc.θ := T.theta_E Gc.θ hθρ
  have hG : ∀ (u' : Fin F.n → M) (k : Fin (F.φ i).r),
      F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, k)⟩ =
        φM.Gcol (u' i) k := by
    intro u' k
    ext b
    have hfc : φM.funCoeff b = fun m => ψ (cf i b m) := funext (hφfun b)
    simp only [Family.funColM, DrinfeldData.Gcol, DrinfeldData.fSeries, coeffPow,
      PowerSeries.coeff_mk, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hfc]
    rfl
  refine ⟨mfP (F.φ i).r (F.φ i).Q0 (tIdxθ H g F.n m') (tIdxγ H g F.n m' lI)
      (fun k => tIdxγ H g F.n m' (lk k)),
    mfB (F.φ i).r (F.φ i).Q0 (tIdxγ H g F.n m' lI) (tIdxObs H g F.n m' kobs), ?_, ?_, ?_,
    ⟨lI, hlI, mfP_det (F.φ i).r (F.φ i).Q0 (F.φ i).r_pos _ _ _⟩⟩
  · intro x hθx hγx u' hobsx j
    have hθ' : x (tIdxθ H g F.n m') = theta Fq M := by rw [hθx, hθM, hGθ]; rfl
    have hI' : x (tIdxγ H g F.n m' lI) = (φM.κ φM.r)⁻¹ := by
      have h1 : γ lI = (κt (F.φ i).r)⁻¹ := by
        apply T.ιK.injective
        rw [map_inv₀, hκt]
        exact hlI
      rw [hγx lI, h1]
      show amb.ι (ιc ((κt (F.φ i).r)⁻¹)) = (ψ (κt (F.φ i).r))⁻¹
      rw [map_inv₀, map_inv₀]
      rfl
    have hk' : ∀ k, x (tIdxγ H g F.n m' (lk k)) = φM.κ k := fun k => hγx (lk k)
    have hobs' : x (tIdxObs H g F.n m' kobs) = φM.expVal (u' i) := by
      rw [hobsx kobs i hkobs]
      unfold DrinfeldData.expVal
      have : φM.expCoeff = fun m => ψ (co (F.expObs i) m) := funext hφexp
      rw [this]
      rfl
    have := mf_comp_core (𝔽 := 𝔽) φM (tIdxθ H g F.n m') (tIdxγ H g F.n m' lI)
      (tIdxObs H g F.n m' kobs) (fun k => tIdxγ H g F.n m' (lk k)) x hθ' hI' hk' (u' i) hobs' j
    rw [hG u' j]
    refine this.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG u' k]
    rfl
  · intro x j k
    exact mfP_frob (𝔽 := 𝔽) (F.φ i).r (F.φ i).Q0 hep _ _ _ x j k
  · intro x j
    exact mfB_frob (𝔽 := 𝔽) (F.φ i).r (F.φ i).Q0 hep _ _ x j

/-- **X4a-jet** (`sec:transfer`, "apply `J_{l_i-1}` to (comp)"). Given the base (comp) `hP` of
module `i` (`x4a_mod_transport`) with its Frobenius properties `hfP`, `hfB`, the jet
`𝒢_{a,j} = funColM ⟨i,(a,j)⟩`, `a < l_i`, satisfies (comp) with the block lower triangular matrix
`x4aJetM P` and column `x4aJetB B`; the jet keeps the Frobenius property and has determinant
`(det P)^{l_i}`.
Proof route: `funColM ⟨i,(a,j)⟩ = hasseT a (funColM ⟨i,(0,j)⟩)` coefficientwise; `hasseT` commutes
with `coeffPow` in characteristic `p` (binomials are prime-field); Leibniz `hasseT_mul`; the
`𝒟^{[c]}` of a `t`-polynomial is its Hasse derivative (`Polynomial.hasseDeriv`). -/
theorem x4a_mod_jet {M : Type u} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] [IsAlgClosed M] [Algebra 𝔽 M] [CharP M p] (amb : AmbientData 𝔽 L M)
    (i : Fin F.n)
    (P : Matrix (Fin (F.φ i).r) (Fin (F.φ i).r)
        (Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽)))
    (B : Fin (F.φ i).r → Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽))
    (hP : ∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M),
        x (tIdxθ H g F.n m') = amb.ι G.θ →
        (∀ l, x (tIdxγ H g F.n m' l) = amb.ι (ιc (γ l))) →
        ∀ u' : Fin F.n → M,
        (∀ k i', e k = F.expObs i' → x (tIdxObs H g F.n m' k) =
          addConst (F.φ i').Q0 (fun m => amb.ι (ιc (co (F.expObs i') m))) (u' i')) →
        ∀ j : Fin (F.φ i).r,
        coeffPow (F.φ i).Q0
            (F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, j)⟩) =
          ∑ k, ((Polynomial.mapRingHom (aeval x).toRingHom (P j k) : Polynomial M) :
              PowerSeries M) *
              F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, k)⟩ +
            ((Polynomial.mapRingHom (aeval x).toRingHom (B j) : Polynomial M) :
              PowerSeries M))
    (hfP : ∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (j k : Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (P j k) : Polynomial M) : PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom (P j k) :
            Polynomial M) : PowerSeries M))
    (hfB : ∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (j : Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (B j) : Polynomial M) : PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom (B j) :
            Polynomial M) : PowerSeries M)) :
    (∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M),
        x (tIdxθ H g F.n m') = amb.ι G.θ →
        (∀ l, x (tIdxγ H g F.n m' l) = amb.ι (ιc (γ l))) →
        ∀ u' : Fin F.n → M,
        (∀ k i', e k = F.expObs i' → x (tIdxObs H g F.n m' k) =
          addConst (F.φ i').Q0 (fun m => amb.ι (ιc (co (F.expObs i') m))) (u' i')) →
        ∀ (a : Fin (F.l i)) (j : Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            (F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (a, j)⟩) =
          ∑ p : Fin (F.l i) × Fin (F.φ i).r,
            ((Polynomial.mapRingHom (aeval x).toRingHom (x4aJetM P (a, j) p) : Polynomial M) :
              PowerSeries M) *
              F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, p⟩ +
            ((Polynomial.mapRingHom (aeval x).toRingHom (x4aJetB B (a, j)) : Polynomial M) :
              PowerSeries M)) ∧
      (∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (p q : Fin (F.l i) × Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (x4aJetM P p q) : Polynomial M) :
              PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom
            (x4aJetM P p q) : Polynomial M) : PowerSeries M)) ∧
      (∀ (x : Fin (1 + (0 + H) + g + F.n + m') → M) (p : Fin (F.l i) × Fin (F.φ i).r),
        coeffPow (F.φ i).Q0
            ((Polynomial.mapRingHom (aeval x).toRingHom (x4aJetB B p) : Polynomial M) :
              PowerSeries M) =
          ((Polynomial.mapRingHom (aeval (fun t => x t ^ (F.φ i).Q0)).toRingHom
            (x4aJetB B p) : Polynomial M) : PowerSeries M)) ∧
      (Matrix.of (fun p q : Fin (F.l i) × Fin (F.φ i).r => x4aJetM P p q)).det =
        P.det ^ (F.l i) := by
  classical
  have hcharF : CharP 𝔽 p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff M p n, ← map_natCast (algebraMap 𝔽 M) n]
    exact (map_eq_zero_iff (algebraMap 𝔽 M) (RingHom.injective _)).symm
  have hQ0pow : ∃ k, (F.φ i).Q0 = p ^ k := by
    obtain ⟨s, hs, hcard⟩ := hQ i
    obtain ⟨n, hpn, hn⟩ := FiniteField.card 𝔽 p
    have hdvd : (F.φ i).Q0 ∣ p ^ (n : ℕ) := by
      rw [← hn, hcard]
      exact dvd_pow_self _ (by omega)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
    exact ⟨k, hk⟩
  have hQ0two : 2 ≤ (F.φ i).Q0 := by
    unfold DrinfeldData.Q0
    exact le_trans Fintype.one_lt_card (Nat.le_self_pow (F.φ i).s_pos.ne' _)
  obtain ⟨k, hk⟩ := hQ0pow
  have hQne : (F.φ i).Q0 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2 u' hobs a j
    have hb := hP x hx1 hx2 u' hobs
    have hG : ∀ (a : Fin (F.l i)) (c : Fin (F.φ i).r),
        F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (a, c)⟩ =
          hasseT a.1 (F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, (⟨0, F.l_pos i⟩, c)⟩) := by
      intro a c
      ext b
      simp [Family.funColM, coeff_hasseT]
    rw [hG a j, x4aJet_coeffPow_hasseT p _ k a.1 hk, hb j]
    exact x4aJet_core P B x
      (fun w : Fin (F.l i) × Fin (F.φ i).r => F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, w⟩)
      ⟨0, F.l_pos i⟩ (fun a c => hG a c) a j
  · intro x pq qq
    simp only [x4aJetM]
    split_ifs with h
    · exact x4aJet_frob_hasseDeriv p _ k hk (P pq.2 qq.2) (fun x' => hfP x' pq.2 qq.2) _ x
    · ext b
      simp [coeffPow, hQne]
  · intro x pq
    simp only [x4aJetB]
    exact x4aJet_frob_hasseDeriv p _ k hk (B pq.2) (fun x' => hfB x' pq.2) _ x
  · apply x4aJet_det_block (F.l i) (F.φ i).r P
    · intro s t h
      simp only [Matrix.of_apply, x4aJetM]
      rw [Fin.lt_def] at h
      rw [if_neg (by omega)]
    · intro a j c
      simp [Matrix.of_apply, x4aJetM, Polynomial.hasseDeriv_zero']

/-- **X4a-unit** (the coordinates `κ_r^{-1}` and `κ_r` of the transfer point are inverse). -/
theorem x4a_mod_unit (lI lK : Fin g) (h : ιK (γ lI) * ιK (γ lK) = 1) :
    aeval (transferPoint Gc a φ γ G ιc hιc u hu)
      (MvPolynomial.X (tIdxγ H g F.n m' lI) * MvPolynomial.X (tIdxγ H g F.n m' lK) - 1 :
        MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽) = 0 := by
  have hγ : γ lI * γ lK = 1 := by
    apply ιK.toRingHom.injective
    show ιK (γ lI * γ lK) = ιK 1
    rw [map_mul, h, map_one]
  have key : ∀ l : Fin g,
      transferPoint Gc a φ γ G ιc hιc u hu (tIdxγ H g F.n m' l) = ιc (γ l) := by
    intro l
    unfold transferPoint tIdxγ
    simp only [Fin.append_left, Fin.append_right]
  rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, key, key,
    sub_eq_zero, ← map_mul, hγ, map_one]

/-- **X4a-mod** (per-module system, `sec:transfer`: "For each module apply `J_{l_i-1}` to (comp)
and iterate until the coefficient Frobenius is `σ_Q`"). For the module at input `i` there are a
size `D`, a matrix `A`, a column `b` over the coordinates of `special`, and a row bijection
`coli` with the functional indices of input `i` such that
* (comp) at every `x` carrying the `θ`- and `γ`-coordinates of `η` and every input `u'` whose
  exponential values are the `v`-coordinates of `x`, the columns `𝒢_i(u')` satisfy
  `σ_Q 𝒢_i(u') = A(x,t) 𝒢_i(u') + b(x,t)`;
* (det) each `det A_N(x, x_0)` has the shape of `IsTransferSystem.det` relative to `η`.
Proof route: with `Q = Q₀^s` (`hQ`), iterate the M-level (comp) of E5d `comp_series`
(transported to `M` along `amb.ι ∘ ιc` from the coefficient identities in `Lc`, `hcf`, `hco`,
injectivity of `ιK`) `s` times: `A^{(s)} = σ^{s-1}(A_φ) ⋯ A_φ`; then the jet `J_{l_i-1}` (Hasse
derivatives `𝒟_t^{[a]}`, `a < l_i`, commute with coefficient Frobenius, Leibniz rule
`hasseT_mul`; block lower triangular with diagonal blocks `A^{(s)}`). The coefficients
`θ^{Q₀}`, `κ_j^{Q₀}`, `κ_r^{-Q₀}`, `v^{Q₀}` are monomials in the coordinates (indices from
`hγκ`, `hγinv`, `he`). (det): `det = (det A^{(s)})^{l_i}`, `det A^{(s)} = ∏_k σ^k(det A_φ)` and
E5e `det_Amat`, so `det A_N(x,x_0)` is `±∏ x_{κ_r^{-1}}^{e} ∏ (x_0 - x_0^{Q₀^{k}})`, the unit
coordinate `κ_r^{-1}` having inverse `κ_r` (`hγκ`, `hγinv`). -/
theorem x4a_module {M : Type u} [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] [IsAlgClosed M] [Algebra 𝔽 M] (amb : AmbientData 𝔽 L M) (i : Fin F.n) :
    ∃ (D : ℕ)
      (A : Matrix (Fin D) (Fin D)
        (Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽)))
      (b : Fin D → Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽))
      (coli : Fin D ≃ Fin (F.l i) × Fin (F.φ i).r),
      (∀ x : Fin (1 + (0 + H) + g + F.n + m') → M,
        x (tIdxθ H g F.n m') = amb.ι G.θ →
        (∀ l, x (tIdxγ H g F.n m' l) = amb.ι (ιc (γ l))) →
        ∀ u' : Fin F.n → M,
        (∀ k i', e k = F.expObs i' → x (tIdxObs H g F.n m' k) =
          addConst (F.φ i').Q0 (fun m => amb.ι (ιc (co (F.expObs i') m))) (u' i')) →
        ∀ d, coeffPow (Fintype.card 𝔽)
            (F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, coli d⟩) =
          ∑ d', ((Polynomial.mapRingHom (aeval x).toRingHom (A d d') : Polynomial M) :
              PowerSeries M) * F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, coli d'⟩ +
            ((Polynomial.mapRingHom (aeval x).toRingHom (b d) : Polynomial M) :
              PowerSeries M)) ∧
      (∀ N, 1 ≤ N → ∃ (c : 𝔽) (eu : Fin (1 + (0 + H) + g + F.n + m') → ℕ) (J : ℕ)
        (ex : ℕ → ℕ), c ≠ 0 ∧ (∀ j, 2 ≤ ex j) ∧
        (∀ l, eu l ≠ 0 → ∃ l', aeval (transferPoint Gc a φ γ G ιc hιc u hu)
          (X l * X l' - 1 : MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽) = 0) ∧
        (x4aSys 𝔽 H g F.n m' D A b 0).detANx0 (Fintype.card 𝔽) N =
          MvPolynomial.C c * (∏ l, X l ^ eu l) *
            ∏ j ∈ Finset.range J, (X ((x4aSys 𝔽 H g F.n m' D A b 0).mark 0) -
              X ((x4aSys 𝔽 H g F.n m' D A b 0).mark 0) ^ ex j)) := by
  classical
  obtain ⟨s, hs, hcard⟩ := hQ i
  haveI : CharP M p := charP_of_injective_ringHom (RingHom.injective amb.ι.toRingHom) p
  obtain ⟨P, B, hbase, hfP, hfB, hdetP⟩ := x4a_mod_transport F D₀ sel p hQ Gc ιK hιK hθ co hco
    cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb i
  obtain ⟨hjet, hfJM, hfJB, hdetJ⟩ := x4a_mod_jet F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
    ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb i P B hbase hfP hfB
  have hcharF : CharP 𝔽 p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff M p n, ← map_natCast (algebraMap 𝔽 M) n]
    exact (map_eq_zero_iff (algebraMap 𝔽 M) (RingHom.injective _)).symm
  have hQ0pow : ∃ k, (F.φ i).Q0 = p ^ k := by
    obtain ⟨n, hpn, hn⟩ := FiniteField.card 𝔽 p
    have hdvd : (F.φ i).Q0 ∣ p ^ (n : ℕ) := by
      rw [← hn, hcard]
      exact dvd_pow_self _ (by omega)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
    exact ⟨k, hk⟩
  have hQ0two : 2 ≤ (F.φ i).Q0 := by
    unfold DrinfeldData.Q0
    exact le_trans Fintype.one_lt_card (Nat.le_self_pow (F.φ i).s_pos.ne' _)
  obtain ⟨lI, hlI, hdetP⟩ := hdetP
  obtain ⟨lK, hlK⟩ := hγκ i (F.φ i).r
  let Ajet : Matrix (Fin (F.l i * (F.φ i).r)) (Fin (F.l i * (F.φ i).r))
      (Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽)) :=
    Matrix.of fun d d' => x4aJetM P (finProdFinEquiv.symm d) (finProdFinEquiv.symm d')
  let bjet : Fin (F.l i * (F.φ i).r) →
      Polynomial (MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽) :=
    fun d => x4aJetB B (finProdFinEquiv.symm d)
  have hAdet : Ajet.det = P.det ^ (F.l i) :=
    (Matrix.det_submatrix_equiv_self finProdFinEquiv.symm
      (Matrix.of fun p q : Fin (F.l i) × Fin (F.φ i).r => x4aJetM P p q)).trans hdetJ
  obtain ⟨bs, hbs⟩ := x4a_mod_iterate (M := M) p
    (x4aSys 𝔽 H g F.n m' (F.l i * (F.φ i).r) Ajet bjet 0) (F.φ i).Q0 s hQ0pow
    (fun x d d' => hfJM x (finProdFinEquiv.symm d) (finProdFinEquiv.symm d'))
    (fun x d => hfJB x (finProdFinEquiv.symm d))
  refine ⟨F.l i * (F.φ i).r, (x4aSys 𝔽 H g F.n m' (F.l i * (F.φ i).r) Ajet bjet 0).AN
    (F.φ i).Q0 s, bs, finProdFinEquiv.symm, ?_, ?_⟩
  · intro x hx1 hx2 u' hobs d
    rw [hcard]
    refine hbs x (fun d => F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, finProdFinEquiv.symm d⟩)
      ?_ d
    intro d₀
    refine (hjet x hx1 hx2 u' hobs (finProdFinEquiv.symm d₀).1 (finProdFinEquiv.symm d₀).2).trans ?_
    rw [← Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin (F.l i) × Fin (F.φ i).r =>
      ((Polynomial.mapRingHom (aeval x).toRingHom (x4aJetM P (finProdFinEquiv.symm d₀) p) :
        Polynomial M) : PowerSeries M) * F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨i, p⟩)]
    rfl
  · intro N hN
    obtain ⟨c, eu, J, ex, hc, hex, hu', hdet⟩ := x4a_mod_det H g F.n m' (F.l i * (F.φ i).r)
      (F.φ i).r (F.l i) (F.φ i).Q0 s hQ0two hs (tIdxθ H g F.n m') (tIdxγ H g F.n m' lI)
      (tIdxγ H g F.n m' lK) rfl Ajet bjet bs (transferPoint Gc a φ γ G ιc hιc u hu)
      (x4a_mod_unit F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
        hγinv hfun L G ιc hιc u hu hGθ hker hiso lI lK
        (by rw [hlI, hlK, inv_mul_cancel₀ (F.φ i).κ_top]))
      (by rw [hAdet, hdetP]) N hN
    exact ⟨c, eu, J, ex, hc, hex, hu', by rw [hcard]; exact hdet⟩

/-- **X4a** (`sec:transfer`, "We take `y` to be projection onto the evaluated Taylor columns.
For each module apply `J_{l_i-1}` to (comp) and iterate until the coefficient Frobenius is
`σ_Q` ... Taking the direct sum gives the required system with `G = 𝒢(u)`"). There are a
complete algebraically closed `M ⊇ L` (isometrically), a Frobenius system `S`, a Gauss field
structure `Gf` on `L` of dimension `S.h`, the point `ηS`, the columns `Gs` and a row bijection
`col` satisfying `IsTransferSystem`.
Proof route: `M` = completed algebraic closure of `L` (F2). For module `i` with
`Q = Q₀(φ_i)^{s_i}` (`hQ`): `A_i^{(s)} = σ^{s-1}(A_φ) ⋯ A_φ` and the matching `b` (iterating
E5d `comp_series`), then the jet `J_{l_i-1}` (block lower triangular with Hasse derivatives,
`hasseT_mul`); write `θ^{Q₀}`, `κ_j^{Q₀}`, `κ_r^{-Q₀}`, `v^{Q₀}` as monomials in the coordinates
(indices from `hγκ`, `hγinv`, `he`); direct sum over the modules. (det) from E5e `det_Amat`,
`det` of block triangular matrices and multiplicativity. -/
theorem exists_transferSystem :
    ∃ (M : Type u) (_ : NontriviallyNormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (_ : Algebra 𝔽 M)
      (amb : AmbientData 𝔽 L M) (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
      (ηS : Fin S.m → L) (Gs : Fin S.D → PowerSeries M) (col : Fin S.D ≃ F.FunIdx),
      IsTransferSystem F Gc a e φ γ G ιc hιc u hu co cf amb S Gf ηS Gs col := by
  classical
  haveI := G.ultrametric
  haveI := G.complete
  obtain ⟨M, iM, iU, iC, iAC, iA, ⟨amb⟩⟩ := x4a_ambient (𝔽 := 𝔽) L
  choose Dm Am bm coli hcomp hdet using fun i => x4a_module F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf
    a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb i
  have hm0 : 0 + H + 1 ≤ 1 + (0 + H) + g + F.n + m' := by omega
  obtain ⟨D, A, b, cs, hcs, hdets⟩ := x4a_directSum (𝔽 := 𝔽)
    (h := 0 + H) (m := 1 + (0 + H) + g + F.n + m') hm0 Dm Am bm
  let col : Fin D ≃ F.FunIdx := cs.trans (Equiv.sigmaCongrRight coli)
  let y : Fin D → MvPolynomial (Fin (1 + (0 + H) + g + F.n + m')) 𝔽 := fun d =>
    X (tIdxObs H g F.n m' (Classical.choose (he (F.colObs (col d)))))
  let S : FrobSystem 𝔽 := FrobSystem.mk (0 + H) (1 + (0 + H) + g + F.n + m') D hm0 A b y
  refine ⟨M, iM, iU, iC, iAC, iA, amb, S, G, transferPoint Gc a φ γ G ιc hιc u hu,
    fun d => F.funColM (amb.ι.comp ιc).toRingHom cf (fun i => amb.ι (u i)) (col d), col,
    { h_eq := zero_add H
      m_eq := rfl
      pt := fun j => rfl
      marking := fun i => rfl
      Gs_eq := fun d => rfl
      y_eq := fun d => ⟨_, Classical.choose_spec (he (F.colObs (col d))), rfl⟩
      comp := ?_
      det := ?_ }⟩
  · intro x hxθ hxγ u' hxv d
    exact hcs M (Fintype.card 𝔽) x
      (fun s => F.funColM (amb.ι.comp ιc).toRingHom cf u' ⟨s.1, coli s.1 s.2⟩)
      (fun i d => hcomp i x hxθ hxγ u' hxv d) d
  · intro N hN
    have hprod := x4a_detForm_prod (transferPoint Gc a φ γ G ιc hιc u hu) (S.mark 0)
      Finset.univ (fun i => (x4aSys 𝔽 H g F.n m' (Dm i) (Am i) (bm i) 0).detANx0
        (Fintype.card 𝔽) N) (fun i _ => hdet i N hN)
    have hS : S.detANx0 (Fintype.card 𝔽) N = ∏ i, (x4aSys 𝔽 H g F.n m' (Dm i) (Am i) (bm i) 0).detANx0
        (Fintype.card 𝔽) N :=
      (hdets (Fintype.card 𝔽) N y).trans (Finset.prod_congr rfl fun i _ => rfl)
    rw [hS]
    exact hprod

variable {M : Type u} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]
  (amb : AmbientData 𝔽 L M) (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
  (ηS : Fin S.m → L) (Gs : Fin S.D → PowerSeries M) (col : Fin S.D ≃ F.FunIdx)
  (hT : IsTransferSystem F Gc a e φ γ G ιc hιc u hu co cf amb S Gf ηS Gs col)

include hT

variable (hγ : ∀ l, ∃ μ : Polynomial (MvPolynomial (Fin (0 + 1)) 𝔽), μ ≠ 0 ∧
    (μ.map (MvPolynomial.aeval Gc.marking).toRingHom).eval (γ l) = 0)

/-- **X5a** ((L1) for the transfer system: "every determinant on substituting `t = x_0` is a
product of nonzero constants, powers of inverse leading coefficients and factors
`x_0 - x_0^{q^j}`"). Proof route: by `hT.det`, `det A_N(x, x_0) = c · ∏ x_l^{e_l} ·
∏ (x_0 - x_0^{e_j})`; each unit coordinate is nonzero on `X` (its inverse relation vanishes at
`η`, hence on `X`); `x_0 - x_0^{e}` is a nonzero polynomial in the marking, nonvanishing on a
dominant `V`; `V` irreducible, so the product does not vanish identically on `V`. -/
theorem transferSystem_L1 : ∀ N, 1 ≤ N → ∀ V : Set (Fin S.m → M), V ⊆ S.X amb ηS →
    Var.IsIrredOver 𝔽 M V → S.MarkDominant V →
    ∃ x ∈ V, aeval x (S.detANx0 (Fintype.card 𝔽) N) ≠ 0 := by
  classical
  intro N hN V hVsub hVirr hdom
  obtain ⟨c, eu, J, ex, hc, hex, hunit, hdet⟩ := hT.det N hN
  have hmap_amb : ∀ f : MvPolynomial (Fin S.m) 𝔽,
      amb.ι (MvPolynomial.aeval (R := 𝔽) ηS f) =
        MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j)) f := by
    intro f
    simpa using (MvPolynomial.comp_aeval_apply (R := 𝔽) (φ := amb.ι) ηS f)
  have hloc_eval : ∀ {x : Fin S.m → M}, x ∈ V → ∀ f : MvPolynomial (Fin S.m) 𝔽,
      MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j)) f = 0 →
        MvPolynomial.aeval (R := 𝔽) x f = 0 := by
    intro x hxV f hf
    have hxX : x ∈ S.X amb ηS := hVsub hxV
    change x ∈ MvPolynomial.zeroLocus M
      (RingHom.ker (MvPolynomial.aeval (R := 𝔽)
        (fun j => amb.ι (ηS j))).toRingHom) at hxX
    rw [MvPolynomial.mem_zeroLocus_iff] at hxX
    exact hxX f (by simpa using hf)
  have hU : ∀ x ∈ V,
      MvPolynomial.aeval (R := 𝔽) x (∏ l : Fin S.m, MvPolynomial.X l ^ eu l) ≠ 0 := by
    intro x hxV
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro l hl
    rw [map_pow]
    simp only [MvPolynomial.aeval_X]
    by_cases he : eu l = 0
    · simp [he]
    · obtain ⟨l', hl'⟩ := hunit l he
      have hzeroM : MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))
          (MvPolynomial.X l * MvPolynomial.X l' - 1) = 0 := by
        rw [← hmap_amb (MvPolynomial.X l * MvPolynomial.X l' - 1), hl', map_zero]
      have h := hloc_eval hxV (MvPolynomial.X l * MvPolynomial.X l' - 1) hzeroM
      have hx1 : x l * x l' = 1 := by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, map_one] at h
        exact sub_eq_zero.mp h
      apply pow_ne_zero
      intro hx0
      rw [hx0, zero_mul] at hx1
      norm_num at hx1
  let Pmark : MvPolynomial (Fin (S.h + 1)) 𝔽 :=
    ∏ j ∈ Finset.range J,
      (MvPolynomial.X (0 : Fin (S.h + 1)) -
        MvPolynomial.X (0 : Fin (S.h + 1)) ^ ex j)
  have hfactor_ne : ∀ e : ℕ, 2 ≤ e →
      (MvPolynomial.X (0 : Fin (S.h + 1)) -
        MvPolynomial.X (0 : Fin (S.h + 1)) ^ e : MvPolynomial (Fin (S.h + 1)) 𝔽) ≠ 0 := by
    intro e he h0
    have hcoeff : ((MvPolynomial.X (0 : Fin (S.h + 1)) -
        MvPolynomial.X (0 : Fin (S.h + 1)) ^ e : MvPolynomial (Fin (S.h + 1)) 𝔽)).coeff
          (Finsupp.single (0 : Fin (S.h + 1)) 1) = 0 := by
      rw [h0]
      simp
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      at hcoeff
    have hs : ¬ (Finsupp.single (0 : Fin (S.h + 1)) e =
        Finsupp.single (0 : Fin (S.h + 1)) 1) := by
      intro hh
      have := congrArg (fun f : Fin (S.h + 1) →₀ ℕ => f 0) hh
      simp at this
      omega
    simp only [if_pos rfl, if_neg hs, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hPmark_ne : Pmark ≠ 0 := by
    dsimp [Pmark]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => hfactor_ne (ex j) (hex j))
  have hexV : ∃ x ∈ V, MvPolynomial.aeval (R := 𝔽)
      (fun i => x (S.mark i)) Pmark ≠ 0 := by
    by_contra h
    push Not at h
    exact hPmark_ne (hdom Pmark h)
  obtain ⟨x, hxV, hxP⟩ := hexV
  refine ⟨x, hxV, ?_⟩
  let Qmark : MvPolynomial (Fin S.m) 𝔽 :=
    ∏ j ∈ Finset.range J,
      (MvPolynomial.X (S.mark 0) - MvPolynomial.X (S.mark 0) ^ ex j)
  have hrename : MvPolynomial.rename S.mark Pmark = Qmark := by
    dsimp [Pmark, Qmark]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simp
  have hQmark_eval : MvPolynomial.aeval (R := 𝔽) x Qmark ≠ 0 := by
    rw [← hrename, MvPolynomial.aeval_rename]
    simpa [Function.comp_def] using hxP
  rw [hdet]
  simp only [map_mul, map_prod]
  have hcM : MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.C c) ≠ 0 := by
    rw [MvPolynomial.aeval_C]
    intro h0
    exact hc ((RingHom.injective (algebraMap 𝔽 M)) (by simpa using h0))
  exact mul_ne_zero (mul_ne_zero hcM (by simpa only [map_prod] using hU x hxV))
    (by simpa [Qmark, map_prod] using hQmark_eval)

/-! ### X5b sub-helpers (`transferSystem_L2`)

Split (sonnet-x5): coefficient transport (`x5b_charP`, `x5b_Q0_pow`, `x5b_norm_theta`,
`x5b_co_entire`, `x5b_cf_rel`, `x5b_co_col`, `x5b_co_input`, `x5b_phi_eval`, `x5b_obs`), the
analytic branch `u^*` (`x5b_log_data`, `x5b_ustar_props`), bounds (`x5b_funcol_bounds`), the
evaluated column (`x5b_eval`), coordinates on `X` (`x5b_theta_coord`, `x5_gamma_fixed`), the inverse
(`x5b_Ainv`) and the Tate clause (`x5b_tate`). -/

/-- **X5-shared** `M` has characteristic `p` (`L ↪ M` injective, `CharP L p`). -/
theorem x5b_charP : CharP M p := by
  haveI : CharP L p := inferInstance
  exact charP_of_injective_ringHom (f := amb.ι.toRingHom) amb.ι.toRingHom.injective p

/-- **X5-shared** each `Q₀(φ_i)` is a power of `p` (`hQ`: `|𝔽| = Q₀^s`; `𝔽 ↪ Lc` with
`CharP Lc p` gives `|𝔽| = p^k`). -/
theorem x5b_Q0_pow : ∀ i, ∃ s, 1 ≤ s ∧ (F.φ i).Q0 = p ^ s := by
  intro i
  have hp0 : (p : 𝔽) = 0 := by
    apply (algebraMap 𝔽 Lc).injective
    rw [map_natCast, map_zero]
    exact CharP.cast_eq_zero Lc p
  obtain ⟨q, hq⟩ := CharP.exists 𝔽
  have hdvd : q ∣ p := (CharP.cast_eq_zero_iff 𝔽 q p).mp hp0
  haveI : CharP 𝔽 p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h1 | h1
    · rw [h1] at hq
      exact (one_ne_zero (by exact_mod_cast CharP.cast_eq_zero 𝔽 1 : (1 : 𝔽) = 0)).elim
    · rw [h1] at hq
      exact hq
  obtain ⟨s, hs, hcard⟩ := hQ i
  obtain ⟨n, hpn, hn⟩ := FiniteField.card 𝔽 p
  have hdvd : (F.φ i).Q0 ∣ p ^ (n : ℕ) := by
    rw [← hn, hcard]
    exact dvd_pow_self _ (by omega)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
  have hQ2 : 2 ≤ (F.φ i).Q0 := by
    unfold DrinfeldData.Q0
    exact le_trans Fintype.one_lt_card (Nat.le_self_pow (F.φ i).s_pos.ne' _)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hk
      omega
    · exact h0
  exact ⟨k, hk1, hk⟩

/-- **X5-shared** `‖Gf.θ‖ = q` (`hT.marking`, `hGθ`, `hιc`, `hθ`, `hιK`, `CinfField.norm_theta`). -/
theorem x5b_norm_theta : ‖Gf.θ‖ = (Fintype.card Fq : ℝ) := by
  have hθG : Gf.θ = G.θ := by
    have h0 := hT.marking 0
    simpa [GaussField.marking] using h0
  rw [hθG, hGθ, hιc, ← hιK Gc.θ, hθ, CinfField.norm_theta]

/-- **X5-shared** coefficient sequences of the observations are entire, `co (expObs i) 0 = 1`.
Proof route: `‖co j m‖ = ‖obsCoeff j m‖` (`hco`, `hιK`), then the K-level growth
(`exists_norm_expCoeff_le`, `exists_growth_colCoeff`, `inputCoeff` has finite support); entire
from tendsto as in `funCoeff_entire`. -/
theorem x5b_co_entire : (∀ (j : F.ObsIdx) (R : ℝ),
      Summable fun m => ‖co j m‖ * R ^ ((F.φ j.1).Q0 ^ m)) ∧
    ∀ i, co (F.expObs i) 0 = 1 := by
  haveI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hB : 1 < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hgrowth : ∀ j : F.ObsIdx, ∃ C : ℝ, ∀ m, ‖F.obsCoeff j m‖ ≤
      (Fintype.card Fq : ℝ) ^ (((F.φ j.1).Q0 : ℝ) ^ m * (C - m / (F.φ j.1).r)) := by
    rintro ⟨i, s | s | ⟨a, j⟩⟩
    · refine ⟨0, fun m => ?_⟩
      change ‖DrinfeldData.inputCoeff m‖ ≤ _
      unfold DrinfeldData.inputCoeff
      by_cases h : m = 0
      · subst h
        simp
      · simp only [h, if_false, norm_zero]
        exact Real.rpow_nonneg (by linarith) _
    · obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := F.φ i)
      exact ⟨C₂, fun m => hC₂ m⟩
    · obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_colCoeff (φ := F.φ i) a.1 j.1
      exact ⟨C, fun m => hC m⟩
  refine ⟨fun j R => ?_, fun i => ?_⟩
  · obtain ⟨C, hC⟩ := hgrowth j
    have hcoeq : ∀ m, ‖co j m‖ = ‖F.obsCoeff j m‖ := fun m => by
      rw [← hιK, hco]
    have hQ : 2 ≤ (F.φ j.1).Q0 := by
      unfold DrinfeldData.Q0
      exact le_trans Fintype.one_lt_card (Nat.le_self_pow (F.φ j.1).s_pos.ne' _)
    exact x5b_summable_growth hB hQ (F.φ j.1).r_pos (fun m => ‖co j m‖)
      (fun m => norm_nonneg _) (fun m => by show ‖co j m‖ ≤ _; rw [hcoeq m]; exact hC m) R
  · have key : ιK (co (F.expObs i) 0) = ιK 1 := by
      rw [hco, map_one]
      simp [Family.obsCoeff, Family.expObs, DrinfeldData.expCoeff]
    exact ιK.toRingHom.injective key

/-- **X5-shared** coefficient identity for the functional coefficients (injectivity of `ιK`):
`cf i b m = co (expObs i) m · θ^{-(b+1) Q₀^m}`. -/
theorem x5b_cf_rel : ∀ i b m, cf i b m = co (F.expObs i) m * (Gc.θ⁻¹) ^ ((b + 1) * (F.φ i).Q0 ^ m) := by
  intro i b m
  have key : ιK (cf i b m) =
      ιK (co (F.expObs i) m * (Gc.θ⁻¹) ^ ((b + 1) * (F.φ i).Q0 ^ m)) := by
    rw [hcf, map_mul, map_pow, map_inv₀, hco, hθ]
    rfl
  exact ιK.toRingHom.injective key

/-- **X5-shared** coefficient identity for the evaluated Taylor columns (injectivity of `ιK`,
`DrinfeldData.colCoeff`). -/
theorem x5b_co_col : ∀ (i : Fin F.n) (a : Fin (F.l i)) (j : Fin (F.φ i).r) (m : ℕ),
    co ⟨i, Sum.inr (Sum.inr (a, j))⟩ m =
      if j.1 + 1 ≤ m then
        co (F.expObs i) (m - (j.1 + 1)) ^ ((F.φ i).Q0 ^ (j.1 + 1)) /
          (Gc.θ ^ ((F.φ i).Q0 ^ m) - Gc.θ) ^ (a.1 + 1)
      else 0 := by
  intro i a j m
  have key : ιK (co ⟨i, Sum.inr (Sum.inr (a, j))⟩ m) = ιK (if j.1 + 1 ≤ m then
      co (F.expObs i) (m - (j.1 + 1)) ^ ((F.φ i).Q0 ^ (j.1 + 1)) /
        (Gc.θ ^ ((F.φ i).Q0 ^ m) - Gc.θ) ^ (a.1 + 1) else 0) := by
    by_cases h : j.1 + 1 ≤ m
    · simp only [h, if_true, map_div₀, map_pow, map_sub, hco, hθ, Family.obsCoeff,
        Family.expObs, DrinfeldData.colCoeff]
    · simp only [h, if_false, map_zero, hco, Family.obsCoeff, DrinfeldData.colCoeff]
  exact ιK.toRingHom.injective key

/-- **X5-shared** the input observation has coefficients `inputCoeff` (`co (inl) m = [m = 0]`). -/
theorem x5b_co_input : ∀ (i : Fin F.n) (m : ℕ),
    co ⟨i, Sum.inl ()⟩ m = if m = 0 then 1 else 0 := by
  intro i m
  have key : ιK (co ⟨i, Sum.inl ()⟩ m) = ιK (if m = 0 then 1 else 0) := by
    split_ifs with h
    · simp [hco, Family.obsCoeff, DrinfeldData.inputCoeff, h]
    · simp [hco, Family.obsCoeff, DrinfeldData.inputCoeff, h]
  exact ιK.toRingHom.injective key

/-- **X5-shared** (X0) the polydisc series `φ_k` evaluates to the additive series of its
observation coefficients, at every admissible point of `M`. Proof route: `hφ` and injectivity of
`ιK` (`hco`) give `φ k = addX Q₀ (co (e k)) (e k).1`; then `polydiscEval_addX_eval`. -/
theorem x5b_phi_eval (k : Fin m') (u' : Fin F.n → M)
    (hu' : ∀ i, ‖u' i‖ ≤ ‖Gc.θ‖ ^ (-a)) :
    letI := Gc.ultrametric
    polydiscEval (amb.ι.comp ιc).toRingHom
      (fun x => (amb.isometry (ιc x)).trans (hιc x)) u' hu' (φ k) =
      addConst (F.φ (e k).1).Q0 (fun m => amb.ι (ιc (co (e k) m))) (u' (e k).1) := by
  letI := Gc.ultrametric
  haveI := Gc.complete
  obtain ⟨s, hs, hc⟩ := hQ (e k).1
  have hser : (φ k : MvPowerSeries (Fin F.n) Lc) =
      addX (F.φ (e k).1).Q0 (co (e k)) (e k).1 :=
    phi_series_eq_addX ιK.toRingHom ιK.toRingHom.injective (F.φ (e k).1).Q0 (φ k) (co (e k))
      (e k).1 (F.obsSeries (e k)) (hφ k)
      (by unfold Family.obsSeries; congr 1; funext m; exact (hco (e k) m).symm)
  exact polydiscEval_eq_addConst_of_series (Q := (F.φ (e k).1).Q0) (f := φ k) (hf := hser)
    (two_le_of_card_eq_pow hs hc) (co (e k)) (e k).1 (amb.ι.comp ιc).toRingHom
    (fun x => (amb.isometry (ιc x)).trans (hιc x)) u' hu'

/-- **X5-shared** the observation coordinates of `ηS` (`hT.pt`, `x5b_phi_eval` at `ι u`, `ι`
continuous). -/
theorem x5b_obs (k : Fin m') :
    amb.ι (ηS (x5ObsIdx S hT.m_eq k)) =
      addConst (F.φ (e k).1).Q0 (fun m => amb.ι (ιc (co (e k) m))) (amb.ι (u (e k).1)) := by
  letI := Gc.ultrametric
  haveI := G.ultrametric
  haveI := G.complete
  haveI := Gc.complete
  obtain ⟨s, hs, hc⟩ := hQ (e k).1
  have htp : ηS (x5ObsIdx S hT.m_eq k) =
      transferPoint Gc a φ γ G ιc hιc u hu (tIdxObs H g F.n m' k) := by
    rw [hT.pt]
    rfl
  have htp' : transferPoint Gc a φ γ G ιc hιc u hu (tIdxObs H g F.n m' k) =
      polydiscEval ιc.toRingHom hιc u hu (φ k) := by
    simp [transferPoint, tIdxObs, Fin.append_right]
  have hser : (φ k : MvPowerSeries (Fin F.n) Lc) =
      addX (F.φ (e k).1).Q0 (co (e k)) (e k).1 :=
    phi_series_eq_addX ιK.toRingHom ιK.toRingHom.injective (F.φ (e k).1).Q0 (φ k) (co (e k))
      (e k).1 (F.obsSeries (e k)) (hφ k)
      (by unfold Family.obsSeries; congr 1; funext m; exact (hco (e k) m).symm)
  rw [htp, htp', polydiscEval_eq_addConst_of_series (Q := (F.φ (e k).1).Q0) (f := φ k)
    (hf := hser) (two_le_of_card_eq_pow hs hc) (co (e k)) (e k).1 ιc.toRingHom hιc u hu]
  exact map_addConst_ringHom amb.ι.toRingHom amb.isometry _ _ _

/-- **X5b-log** the analytic branch data: one observation index `kk i` with `e (kk i) = expObs i`
(`he`) and the `log` series `ℓ i` of `e_{φ_i}` (generic `x5b_log_exists` with `a = co (expObs i)`,
`x5b_co_entire`, `x5b_Q0_pow`, `x5b_charP`). -/
theorem x5b_log_data [CharP M p] :
    ∃ (ρ₁ : ℝ) (kk : Fin F.n → Fin m') (ℓ : Fin F.n → ℕ → M),
      (∀ i, e (kk i) = F.expObs i) ∧
      X5LogData (fun i => (F.φ i).Q0) (fun i m => amb.ι (ιc (co (F.expObs i) m))) ℓ ρ₁ := by
  classical
  have hent : ∀ (i : Fin F.n) (R : ℝ), Summable fun m =>
      ‖amb.ι (ιc (co (F.expObs i) m))‖ * R ^ ((F.φ i).Q0 ^ m) := by
    intro i R
    have := (x5b_co_entire (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)).1 (F.expObs i) R
    simp only [amb.isometry, hιc]
    exact this
  have ha0 : ∀ i : Fin F.n, amb.ι (ιc (co (F.expObs i) 0)) = 1 := fun i => by
    rw [(x5b_co_entire (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)).2 i]; simp
  have hlog : ∀ i : Fin F.n, ∃ (ρ : ℝ) (ℓ : ℕ → M), 0 < ρ ∧ ρ ≤ 1 ∧ ℓ 0 = 1 ∧
      Summable (fun m => ‖ℓ m‖ * ρ ^ ((F.φ i).Q0 ^ m)) ∧
      (∀ w, ‖w‖ ≤ ρ → ‖addConst (F.φ i).Q0 ℓ w‖ = ‖w‖ ∧
        addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m)))
          (addConst (F.φ i).Q0 ℓ w) = w) ∧
      (∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ →
        ‖addConst (F.φ i).Q0 ℓ w - addConst (F.φ i).Q0 ℓ w'‖ = ‖w - w'‖) := by
    intro i
    exact x5b_log_exists p (F.φ i).Q0 (x5b_Q0_pow (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i)
      (fun m => amb.ι (ιc (co (F.expObs i) m))) (ha0 i) (hent i)
  choose ρ ℓ hρ0 hρ1 hℓ0 hsum hiso1 hiso2 using hlog
  choose kk hkk using fun i : Fin F.n => he (F.expObs i)
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁le⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∀ i, ρ₁ ≤ ρ i := by
    rcases isEmpty_or_nonempty (Fin F.n) with h | h
    · exact ⟨1, one_pos, le_rfl, fun i => h.elim i⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_min ρ
      exact ⟨ρ i0, hρ0 i0, hρ1 i0, hi0⟩
  refine ⟨ρ₁, kk, ℓ, hkk, hρ₁0, hρ₁1, hℓ0, fun i => ?_, fun i w hw => hiso1 i w (hw.trans (hρ₁le i)),
    fun i w w' hw hw' => hiso2 i w w' (hw.trans (hρ₁le i)) (hw'.trans (hρ₁le i))⟩
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hsum i)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0.le (hρ₁le i) _) (norm_nonneg _)

/-- **X5b-u*** properties of `u^*_i(x) = u_i + ℓ_i(v'_i - e_{φ_i}(u_i))` (`v'_i` the observation
coordinate `kk i`): value at `η`, bound, Lipschitz (`log` isometric), and on `X` every observation
coordinate with `e k = expObs i` equals `e_{φ_i}(u^*_i)` (`e` additive, `x5_addConst_add`, and the
polynomial relation `X_k - X_{kk i}` vanishing at `η` by `x5b_obs`). -/
theorem x5b_ustar_props [CharP M p] (ρ₁ : ℝ) (kk : Fin F.n → Fin m') (ℓ : Fin F.n → ℕ → M)
    (hkk : ∀ i, e (kk i) = F.expObs i)
    (hlog : X5LogData (fun i => (F.φ i).Q0) (fun i m => amb.ι (ιc (co (F.expObs i) m))) ℓ ρ₁)
    (us : (Fin S.m → M) → Fin F.n → M)
    (hus : ∀ x i, us x i = amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i))))) :
    us (fun j => amb.ι (ηS j)) = (fun i => amb.ι (u i)) ∧
    (∃ R : ℝ, ∀ x ∈ S.fibreBall Gf amb ηS ρ₁, ∀ i, ‖us x i‖ ≤ R) ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₁, ∀ x' ∈ S.fibreBall Gf amb ηS ρ₁, ∀ i,
      ‖us x i - us x' i‖ ≤ ⨆ j, ‖x j - x' j‖) ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₁, x ∈ S.X amb ηS → ∀ (k : Fin m') (i : Fin F.n),
      e k = F.expObs i → x (x5ObsIdx S hT.m_eq k) =
        addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (us x i)) := by
  classical
  obtain ⟨hρ0, hρ1, hℓ0, hsum, hiso1, hiso2⟩ := hlog
  have hent : ∀ (i : Fin F.n) (R : ℝ), Summable fun m =>
      ‖amb.ι (ιc (co (F.expObs i) m))‖ * R ^ ((F.φ i).Q0 ^ m) := by
    intro i R
    have := (x5b_co_entire (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)).1 (F.expObs i) R
    simp only [amb.isometry, hιc]
    exact this
  have hobs : ∀ (k : Fin m') (i : Fin F.n), e k = F.expObs i →
      amb.ι (ηS (x5ObsIdx S hT.m_eq k)) =
        addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (amb.ι (u i)) := by
    intro k i hk
    have h := x5b_obs (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) k
    rw [hk] at h
    exact h
  have h0 : ∀ i : Fin F.n, addConst (F.φ i).Q0 (ℓ i) 0 = 0 := by
    intro i
    obtain ⟨s, hs, hQs⟩ := x5b_Q0_pow (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i
    have hpos : 0 < (F.φ i).Q0 := by
      rw [hQs]; exact pow_pos (Fact.out : p.Prime).pos s
    unfold addConst
    simp [zero_pow (pow_pos hpos _).ne']
  have hwle : ∀ x ∈ S.fibreBall Gf amb ηS ρ₁, ∀ i,
      ‖x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))‖ ≤ ρ₁ :=
    fun x hx i => hx.2 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    rw [hus]
    simp [h0 i]
  · refine ⟨∑ i, ‖amb.ι (u i)‖ + ρ₁, fun x hx i => ?_⟩
    rw [hus]
    have hn := (hiso1 i _ (hwle x hx i)).1
    have hle : ‖amb.ι (u i)‖ ≤ ∑ i, ‖amb.ι (u i)‖ :=
      Finset.single_le_sum (f := fun i => ‖amb.ι (u i)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    calc ‖amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i) _‖
        ≤ ‖amb.ι (u i)‖ + ‖addConst (F.φ i).Q0 (ℓ i) _‖ := norm_add_le _ _
      _ ≤ ∑ i, ‖amb.ι (u i)‖ + ρ₁ := by rw [hn]; exact add_le_add hle (hwle x hx i)
  · intro x hx x' hx' i
    rw [hus, hus]
    have hsub : amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
          (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) -
        (amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
          (x' (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i))))) =
        addConst (F.φ i).Q0 (ℓ i)
          (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) -
        addConst (F.φ i).Q0 (ℓ i)
          (x' (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) := by ring
    rw [hsub, hiso2 i _ _ (hwle x hx i) (hwle x' hx' i)]
    have : x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i))) -
        (x' (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) =
        x (x5ObsIdx S hT.m_eq (kk i)) - x' (x5ObsIdx S hT.m_eq (kk i)) := by ring
    rw [this]
    exact le_ciSup (f := fun j => ‖x j - x' j‖) (Set.finite_range _).bddAbove _
  · intro x hx hxX k i hk
    obtain ⟨s, hs, hQs⟩ := x5b_Q0_pow (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i
    have hQp : ∃ s, 1 ≤ s ∧ (F.φ i).Q0 = p ^ s := ⟨s, hs, hQs⟩
    -- the two observation coordinates agree on `X`
    have hrel : x (x5ObsIdx S hT.m_eq k) = x (x5ObsIdx S hT.m_eq (kk i)) := by
      have hk' : e (kk i) = F.expObs i := hkk i
      have hmem : (MvPolynomial.X (x5ObsIdx S hT.m_eq k) -
          MvPolynomial.X (x5ObsIdx S hT.m_eq (kk i)) : MvPolynomial (Fin S.m) 𝔽) ∈
          RingHom.ker (MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))).toRingHom := by
        rw [RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, MvPolynomial.aeval_X]
        rw [hobs k i hk, hobs (kk i) i hk', sub_self]
      have hxX' := hxX
      change x ∈ MvPolynomial.zeroLocus M
        (RingHom.ker (MvPolynomial.aeval (R := 𝔽)
          (fun j => amb.ι (ηS j))).toRingHom) at hxX'
      rw [MvPolynomial.mem_zeroLocus_iff] at hxX'
      have := hxX' _ hmem
      simp only [map_sub, MvPolynomial.aeval_X] at this
      exact sub_eq_zero.mp this
    rw [hrel, hus]
    have hkk' : e (kk i) = F.expObs i := hkk i
    rw [x5_addConst_add p (F.φ i).Q0 hQp (fun m => amb.ι (ιc (co (F.expObs i) m))) (hent i),
      (hiso1 i _ (hwle x hx i)).2, ← hobs (kk i) i hkk']
    ring

/-- **X5b-bounds** (E4b/E4c on `M`): the functional columns are discrete with bounded norm and
Lipschitz in the input, uniformly for `‖u'_i‖ ≤ R`. Proof route: `x5b_funSeries_bounds` with
`Q = Q₀`, `N = Q₀^{j+1}`, `q = ‖Gf.θ‖` (`x5b_norm_theta`), `aa m = ‖co (expObs i) m‖`
(`x5b_co_entire`), and `‖ι cf i b m‖ = ‖co (expObs i) m‖ q^{-(b+1)Q₀^m}` (`x5b_cf_rel`, `hιc`,
`amb.isometry`); `funColM ⟨i,(a,j)⟩ = x5Fun …` by `rfl`. -/
theorem x5b_funcol_bounds (R : ℝ) :
    ∃ B Λ : ℝ, ∀ u' u'' : Fin F.n → M, (∀ i, ‖u' i‖ ≤ R) → (∀ i, ‖u'' i‖ ≤ R) →
      ∀ d : F.FunIdx,
        IsDisc ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d) ∧
        discNorm ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d) ≤ B ∧
        discNorm ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d -
          F.funColM (amb.ι.comp ιc).toRingHom cf u'' d) ≤ Λ * ⨆ i, ‖u' i - u'' i‖ := by
  classical
  have hθeq : Gf.θ = ιc Gc.θ := by
    have h0 := hT.marking 0
    simp only [GaussField.marking, Fin.cons_zero] at h0
    rw [h0, ← hGθ]
    rfl
  have hq : 1 < ‖Gf.θ‖ := by
    rw [x5b_norm_theta (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hθc : ‖Gc.θ‖ = ‖Gf.θ‖ := by rw [hθeq, hιc]
  have key : ∀ d : F.FunIdx, ∃ B Λ : ℝ, ∀ u' u'' : Fin F.n → M, (∀ i, ‖u' i‖ ≤ R) →
      (∀ i, ‖u'' i‖ ≤ R) →
        IsDisc ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d) ∧
        discNorm ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d) ≤ B ∧
        discNorm ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf u' d -
          F.funColM (amb.ι.comp ιc).toRingHom cf u'' d) ≤ Λ * ‖u' d.1 - u'' d.1‖ := by
    rintro ⟨i, a', j⟩
    obtain ⟨s, hs, hQs⟩ := x5b_Q0_pow (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i
    have hQ2 : 2 ≤ (F.φ i).Q0 := by
      have hp := (Fact.out : p.Prime).one_lt
      have : 1 < p ^ s := Nat.one_lt_pow (by omega) hp
      omega
    have hN2 : 2 ≤ (F.φ i).Q0 ^ (j.1 + 1) := by
      calc 2 ≤ (F.φ i).Q0 := hQ2
        _ = (F.φ i).Q0 ^ 1 := (pow_one _).symm
        _ ≤ (F.φ i).Q0 ^ (j.1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hent := (x5b_co_entire (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)).1 (F.expObs i)
    obtain ⟨B, Λ, hBΛ⟩ := x5b_funSeries_bounds (F.φ i).Q0 hQ2 ((F.φ i).Q0 ^ (j.1 + 1)) hN2
      ‖Gf.θ‖ hq (fun m => ‖co (F.expObs i) m‖) (fun m => norm_nonneg _) hent
      (fun b m => amb.ι (ιc (cf i b m))) (fun b m => by
        rw [x5b_cf_rel (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i b m]
        refine le_of_eq ?_
        simp [amb.isometry, hιc, hθc])
      a'.1 R
    refine ⟨B, Λ, fun u' u'' hu' hu'' => ?_⟩
    exact hBΛ (u' i) (u'' i) (hu' i) (hu'' i)
  choose B Λ hBΛ using key
  refine ⟨∑ d, |B d|, ∑ d, |Λ d|, fun u' u'' hu' hu'' d => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hBΛ d u' u'' hu' hu''
  have hsup : ‖u' d.1 - u'' d.1‖ ≤ ⨆ i, ‖u' i - u'' i‖ :=
    le_ciSup (f := fun i => ‖u' i - u'' i‖) (Set.finite_range _).bddAbove d.1
  have hBle : B d ≤ ∑ d, |B d| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun d => |B d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ d))
  have hΛle : Λ d ≤ ∑ d, |Λ d| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun d => |Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ d))
  refine ⟨h1, h2.trans hBle, h3.trans ?_⟩
  have hn : 0 ≤ ‖u' d.1 - u'' d.1‖ := norm_nonneg _
  have hΛ0 : 0 ≤ ∑ d, |Λ d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Λ d * ‖u' d.1 - u'' d.1‖ ≤ (∑ d, |Λ d|) * ‖u' d.1 - u'' d.1‖ :=
        mul_le_mul_of_nonneg_right hΛle hn
    _ ≤ (∑ d, |Λ d|) * ⨆ i, ‖u' i - u'' i‖ := mul_le_mul_of_nonneg_left hsup hΛ0

/-- **X5b-eval** (M-level evaluated Taylor column, generalising the inner `x4b_eval` of
`isFrobPoint_transferSystem` from `u' = ι u` to every `u'`): evaluation of the functional column
`d` at `θ` is the additive series of the observation `colObs d` at `u'`. Proof route:
`x5b_psEval_funSeries` with `d = co (expObs i)`, `τ = ι Gf.θ`, `x5b_cf_rel`, `x5b_co_col`,
`hGθ`, `hT.marking`. -/
theorem x5b_eval [CharP M p] (u' : Fin F.n → M) (d : F.FunIdx) :
    psEval (F.funColM (amb.ι.comp ιc).toRingHom cf u' d) (amb.ι Gf.θ) =
      addConst (F.φ (F.colObs d).1).Q0 (fun m => amb.ι (ιc (co (F.colObs d) m)))
        (u' (F.colObs d).1) := by
  classical
  rcases d with ⟨i, a', j⟩
  have hQp := x5b_Q0_pow (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i
  have hθeq : Gf.θ = ιc Gc.θ := by
    have h0 := hT.marking 0
    simp only [GaussField.marking, Fin.cons_zero] at h0
    rw [h0, ← hGθ]
    rfl
  have hτnorm : 1 < ‖amb.ι Gf.θ‖ := by
    rw [amb.isometry, x5b_norm_theta (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hd : ∀ R : ℝ, Summable fun m => ‖amb.ι (ιc (co (F.expObs i) m))‖ *
      R ^ ((F.φ i).Q0 ^ m) := by
    intro R
    have := (x5b_co_entire (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)).1 (F.expObs i) R
    simp only [amb.isometry, hιc]
    exact this
  have hcrel : ∀ b m, amb.ι (ιc (cf i b m)) = amb.ι (ιc (co (F.expObs i) m)) *
      ((amb.ι Gf.θ)⁻¹) ^ ((b + 1) * (F.φ i).Q0 ^ m) := by
    intro b m
    rw [x5b_cf_rel (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i b m, hθeq]
    simp
  change psEval (x5Fun (F.φ i).Q0 ((F.φ i).Q0 ^ (j.1 + 1)) a'.1
      (fun b m => amb.ι (ιc (cf i b m))) (u' i)) (amb.ι Gf.θ) = _
  rw [x5b_psEval_funSeries p (F.φ i).Q0 hQp (amb.ι Gf.θ) hτnorm
    (fun m => amb.ι (ιc (co (F.expObs i) m))) hd _ hcrel a'.1 j.1 (u' i)]
  change _ = addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co ⟨i, Sum.inr (Sum.inr (a', j))⟩ m))) (u' i)
  unfold addConst
  refine tsum_congr fun m => ?_
  beta_reduce
  rw [x5b_co_col (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) i a' j m, hθeq]
  split_ifs <;> simp

/-- **X4b** (`def:point` for the transfer system). `ηS` is a Frobenius point with columns `Gs`.
Proof route: marking from `hT.pt`, `hT.marking`; `disc` from E4a `isDisc_Gcol` (radius
`‖Gf.θ‖ = ‖θ‖`); `diff` is `hT.comp` at `x = ι ηS`, `u' = ι u` (the `v`-coordinates are
`e(u_i)` by `hφ`, X0 and `hco`); `init` from `hT.y_eq`: the column at `t = θ` is the evaluated
Taylor column, i.e. the observation coordinate (E6 `eval_hasseT_Gcol`, `hφ`, X0). -/
theorem isFrobPoint_transferSystem : IsFrobPoint S Gf amb ηS Gs := by
  -- coordinates of the transfer point (proved)
  have x4b_tp_theta : transferPoint Gc a φ γ G ιc hιc u hu (tIdxθ H g F.n m') = G.θ := by
    have h0 : tIdxθ H g F.n m' = Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g
        (Fin.castAdd (0 + H) (0 : Fin 1)))) := rfl
    rw [h0]
    simp [transferPoint, Fin.append_left]
  have x4b_tp_zeta : ∀ k : Fin (0 + H), transferPoint Gc a φ γ G ιc hιc u hu
      (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1 k)))) = G.ζ k := by
    intro k
    simp [transferPoint, Fin.append_left, Fin.append_right]
  have x4b_tp_gamma : ∀ l : Fin g,
      transferPoint Gc a φ γ G ιc hιc u hu (tIdxγ H g F.n m' l) = ιc (γ l) := by
    intro l
    simp [transferPoint, tIdxγ, Fin.append_left, Fin.append_right]
  -- `ηS` is the transfer point, read through the reindexing `Fin.cast`
  have hpt : ∀ j : Fin (1 + (0 + H) + g + F.n + m'), ηS (Fin.cast hT.m_eq.symm j) =
      transferPoint Gc a φ γ G ιc hιc u hu j := by
    intro j
    rw [hT.pt]
    congr 1
  -- helper (sorry, X0 link): an observation coordinate of the transfer point is the additive
  -- series of its observation coefficients at `ι(u_j)`. Proof route: `φ k` has image
  -- `obsSeries (e k)` by `hφ`, and `ιK` is injective with `hco`, so `φ k` is the series
  -- `addX Q0 (co j) j.1`; evaluate the restricted series at `u` (`polydiscEval`) and apply `ι`
  -- (isometry, continuity of `ι` on the convergent sum).
  have x4b_obs : ∀ (k : Fin m') (j : F.ObsIdx), e k = j →
      amb.ι (transferPoint Gc a φ γ G ιc hιc u hu (tIdxObs H g F.n m' k)) =
        addConst (F.φ j.1).Q0 (fun m => amb.ι (ιc (co j m))) (amb.ι (u j.1)) := by
    intro k j hkj
    subst hkj
    letI := Gc.ultrametric
    haveI := G.ultrametric
    haveI := G.complete
    haveI := Gc.complete
    obtain ⟨s, hs, hc⟩ := hQ (e k).1
    have htp : transferPoint Gc a φ γ G ιc hιc u hu (tIdxObs H g F.n m' k) =
        polydiscEval ιc.toRingHom hιc u hu (φ k) := by
      simp [transferPoint, tIdxObs, Fin.append_right]
    have hser : (φ k : MvPowerSeries (Fin F.n) Lc) =
        addX (F.φ (e k).1).Q0 (co (e k)) (e k).1 :=
      phi_series_eq_addX ιK.toRingHom ιK.toRingHom.injective (F.φ (e k).1).Q0 (φ k) (co (e k))
        (e k).1 (F.obsSeries (e k)) (hφ k)
        (by unfold Family.obsSeries; congr 1; funext m; exact (hco (e k) m).symm)
    rw [htp, polydiscEval_eq_addConst_of_series (Q := (F.φ (e k).1).Q0) (f := φ k) (hf := hser)
      (two_le_of_card_eq_pow hs hc) (co (e k)) (e k).1 ιc.toRingHom hιc u hu]
    exact map_addConst_ringHom amb.ι.toRingHom amb.isometry _ _ _
  -- helper (sorry, M-level E6): evaluation at `θ` of the functional column `(i, a, j)` is the
  -- evaluated Taylor column. Proof route: the K-level identity `E4d` (`eval_hasseT_Gcol`),
  -- transported to `M` through `ιK`, `hcf`, `hco`, `hGθ` (all coefficient identities are
  -- inherited by isometric transport of convergent sums), and the Frobenius power
  -- `(∑ x_m)^{Q₀^{j+1}} = ∑ x_m^{Q₀^{j+1}}` in characteristic `p`.
  have x4b_eval : ∀ d : F.FunIdx,
      psEval (F.funColM (amb.ι.comp ιc).toRingHom cf (fun i => amb.ι (u i)) d) (amb.ι Gf.θ) =
        addConst (F.φ (F.colObs d).1).Q0 (fun m => amb.ι (ιc (co (F.colObs d) m)))
          (amb.ι (u (F.colObs d).1)) := by
    intro d
    haveI : CharP M p := x5b_charP (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT)
    exact x5b_eval (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) (fun i => amb.ι (u i)) d
  -- helper (sorry, M-level E4b): the functional columns are discrete. Proof route: `E4b`
  -- (`isDisc_Gcol`) with the coefficient norms `‖ιco (cf i b m)‖ = ‖funCoeff b m‖` (`hcf`,
  -- `hιK`, `hιc`, isometry of `amb.ι`) and `‖Gf.θ‖ = ‖θ‖ = card Fq` (`hGθ`, `hθ`, `hιK`,
  -- `CinfField.norm_theta`); the estimate of E4b uses only these norms and summability, so it
  -- transports to `M`.
  have x4b_disc : ∀ d : F.FunIdx,
      IsDisc ‖Gf.θ‖ (F.funColM (amb.ι.comp ιc).toRingHom cf (fun i => amb.ι (u i)) d) := by
    intro d
    obtain ⟨B, Λ, hBΛ⟩ := x5b_funcol_bounds (F := F) (D₀ := D₀) (sel := sel) (p := p) (hQ := hQ) (Gc := Gc) (ιK := ιK) (hιK := hιK) (hθ := hθ) (co := co) (hco := hco) (cf := cf) (hcf := hcf) (a := a) (m' := m') (e := e) (φ := φ) (ψ := ψ) (g := g) (γ := γ) (𝔓 := 𝔓) (H := H) (he := he) (hφ := hφ) (hψ := hψ) (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (L := L) (G := G) (ιc := ιc) (hιc := hιc) (u := u) (hu := hu) (hGθ := hGθ) (hker := hker) (hiso := hiso) (amb := amb) (S := S) (Gf := Gf) (ηS := ηS) (Gs := Gs) (col := col) (hT := hT) (∑ i, ‖amb.ι (u i)‖)
    have hle : ∀ i, ‖amb.ι (u i)‖ ≤ ∑ j, ‖amb.ι (u j)‖ := fun i =>
      Finset.single_le_sum (f := fun j => ‖amb.ι (u j)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    exact (hBΛ (fun i => amb.ι (u i)) (fun i => amb.ι (u i)) hle hle d).1
  have hmark : ∀ i : Fin (S.h + 1), ηS (S.mark i) = Gf.marking i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark 0) = tIdxθ H g F.n m' := by
        ext
        simp [FrobSystem.mark, tIdxθ]
      rw [hidx, x4b_tp_theta]
      simp [GaussField.marking]
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark k.succ) =
          Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1
            (Fin.cast (show S.h = 0 + H by rw [zero_add]; exact hT.h_eq) k)))) := by
        ext
        simp [FrobSystem.mark] <;> omega
      rw [hidx, x4b_tp_zeta]
      simp [GaussField.marking]
  have hx_θ : amb.ι (ηS (Fin.cast hT.m_eq.symm (tIdxθ H g F.n m'))) = amb.ι G.θ := by
    rw [hpt, x4b_tp_theta]
  have hx_γ : ∀ l : Fin g,
      amb.ι (ηS (Fin.cast hT.m_eq.symm (tIdxγ H g F.n m' l))) = amb.ι (ιc (γ l)) := by
    intro l
    rw [hpt, x4b_tp_gamma]
  have hx_obs : ∀ (k : Fin m') (i : Fin F.n), e k = F.expObs i →
      amb.ι (ηS (Fin.cast hT.m_eq.symm (tIdxObs H g F.n m' k))) =
        addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (amb.ι (u i)) := by
    intro k i hk
    rw [hpt]
    exact x4b_obs k (F.expObs i) hk
  have hcomp := hT.comp (fun j => amb.ι (ηS j)) hx_θ hx_γ (fun i => amb.ι (u i)) hx_obs
  refine { marking := hmark, disc := ?_, diff := ?_, init := ?_ }
  · intro d
    rw [hT.Gs_eq d]
    exact x4b_disc (col d)
  · intro i
    simp only [hT.Gs_eq]
    exact hcomp i
  · intro d
    obtain ⟨k, hk, hy⟩ := hT.y_eq d
    rw [hT.Gs_eq d, hy, MvPolynomial.aeval_X, hpt, x4b_obs k _ hk, x4b_eval]


/-- **X5b-θ** on the fibre ball the `θ`-coordinate is `ι G.θ` (`mark 0 = tIdxθ`,
`hT.marking`). -/
theorem x5b_theta_coord (ρ : ℝ) :
    ∀ x ∈ S.fibreBall Gf amb ηS ρ, x (x5ThIdx S hT.m_eq) = amb.ι G.θ := by
  intro x hx
  have h0 := hx.1 0
  have hm := hT.marking 0
  have hidx : x5ThIdx S hT.m_eq = S.mark 0 := by
    ext; simp [x5ThIdx, tIdxθ, FrobSystem.mark]
  rw [hidx, h0]
  congr 1

include hγ in
/-- **X5b-γ** (BRIDGE, uses the hypothesis `hγ`, now a section variable). On `X` near `η` at fixed marking the
`γ`-coordinates stay fixed: "since each satisfies a nonzero polynomial with the marking fixed".
Proof route (needs `hγ : ∀ l, ∃ μ ≠ 0, (μ.map (aeval Gc.marking).toRingHom).eval (γ l) = 0`, output
of `arith_germ`, threaded through `transfer_system`): the polynomial
`μ(X_θ, X_{γ_l})` lies in the kernel of `aeval η`, hence vanishes on `X`; its `Y`-polynomial at
`x_θ = ι θ` is nonzero (`θ` transcendental, `x0b2a_aeval_ne_zero`) with finitely many roots in `M`;
take `ρ₂` below the least distance between distinct roots. -/
theorem x5_gamma_fixed :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ x ∈ S.fibreBall Gf amb ηS ρ₂, x ∈ S.X amb ηS →
      ∀ l, x (x5GaIdx S hT.m_eq l) = amb.ι (ιc (γ l)) := by
  classical
  letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
  -- coordinates of `ηS`
  have hθη : ηS (x5ThIdx S hT.m_eq) = G.θ := by
    rw [x5ThIdx, hT.pt]
    have h0 : Fin.cast hT.m_eq (Fin.cast hT.m_eq.symm (tIdxθ H g F.n m')) =
        Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.castAdd (0 + H) (0 : Fin 1)))) := rfl
    rw [h0]
    simp [transferPoint, Fin.append_left]
  have hγη : ∀ l, ηS (x5GaIdx S hT.m_eq l) = ιc (γ l) := by
    intro l
    rw [x5GaIdx, hT.pt]
    have h0 : Fin.cast hT.m_eq (Fin.cast hT.m_eq.symm (tIdxγ H g F.n m' l)) = tIdxγ H g F.n m' l :=
      rfl
    rw [h0]
    simp [transferPoint, tIdxγ, Fin.append_left, Fin.append_right]
  -- per `l`: a polynomial over `M` with finitely many roots
  have hmarkc : ∀ i : Fin (0 + 1), ιc (Gc.marking i) = G.θ := by
    intro i
    fin_cases i
    simp [GaussField.marking, hGθ]
  let gg : Lc →ₐ[𝔽] M := amb.ι.comp ιc
  have key : ∀ l, ∃ p : Polynomial M, p ≠ 0 ∧
      (∀ x ∈ S.X amb ηS, x (x5ThIdx S hT.m_eq) = amb.ι G.θ →
        p.eval (x (x5GaIdx S hT.m_eq l)) = 0) ∧ p.eval (amb.ι (ιc (γ l))) = 0 := by
    intro l
    obtain ⟨μ, hμ0, hμ⟩ := hγ l
    let evθ : MvPolynomial (Fin (0 + 1)) 𝔽 →+* M :=
      (MvPolynomial.aeval (R := 𝔽) (fun _ : Fin (0 + 1) => amb.ι G.θ)).toRingHom
    have hevθ : ∀ P, evθ P = gg (MvPolynomial.aeval (R := 𝔽) Gc.marking P) := by
      intro P
      have h1 := congrArg (fun φ => φ P) (MvPolynomial.comp_aeval (R := 𝔽) Gc.marking gg)
      simp only [AlgHom.comp_apply] at h1
      rw [h1]
      show MvPolynomial.aeval (fun _ : Fin (0 + 1) => amb.ι G.θ) P = _
      exact congrArg (fun f => MvPolynomial.aeval (R := 𝔽) f P)
        (funext fun i => by simp [gg, hmarkc i])
    have h3 : (μ.map evθ).eval (amb.ι (ιc (γ l))) = 0 := by
      have hh : evθ = (gg : Lc →+* M).comp (MvPolynomial.aeval (R := 𝔽) Gc.marking).toRingHom := by
        exact RingHom.ext fun P => by simpa using hevθ P
      rw [Polynomial.eval_map, hh]
      have := Polynomial.hom_eval₂ μ (MvPolynomial.aeval (R := 𝔽) Gc.marking).toRingHom
        (gg : Lc →+* M) (γ l)
      have h4 : (gg : Lc →+* M) (γ l) = amb.ι (ιc (γ l)) := rfl
      rw [← h4, ← this, ← Polynomial.eval_map, hμ, map_zero]
    refine ⟨μ.map evθ, ?_, ?_, h3⟩
    · intro h0
      apply hμ0
      refine Polynomial.ext fun k => ?_
      have hk := congrArg (fun q => q.coeff k) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      rw [Polynomial.coeff_zero]
      by_contra hne
      have h1 := GaussField.one_le_norm_aeval_marking Gc
        (amb.ι.toRingHom.comp ιc.toRingHom) (fun x => by simp [amb.isometry, hιc])
        (𝔽' := 𝔽) (μ.coeff k) hne
      have h2 : MvPolynomial.aeval (fun i => (amb.ι.toRingHom.comp ιc.toRingHom) (Gc.marking i))
          (μ.coeff k) = evθ (μ.coeff k) := by
        show _ = MvPolynomial.aeval (fun _ : Fin (0 + 1) => amb.ι G.θ) _
        exact congrArg (fun f => MvPolynomial.aeval (R := 𝔽) f (μ.coeff k))
          (funext fun i => by simp [hmarkc i])
      rw [h2, hk, norm_zero] at h1
      linarith
    · intro x hx hxθ
      let Pl : MvPolynomial (Fin S.m) 𝔽 := ∑ k ∈ Finset.range (μ.natDegree + 1),
        MvPolynomial.rename (fun _ : Fin (0 + 1) => x5ThIdx S hT.m_eq) (μ.coeff k) *
          MvPolynomial.X (x5GaIdx S hT.m_eq l) ^ k
      have hPl : ∀ y : Fin S.m → M, y (x5ThIdx S hT.m_eq) = amb.ι G.θ →
          MvPolynomial.aeval y Pl = (μ.map evθ).eval (y (x5GaIdx S hT.m_eq l)) := by
        intro y hy
        rw [Polynomial.eval_eq_sum_range' (n := μ.natDegree + 1)
          (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
        simp only [Pl, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
          Polynomial.coeff_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
        have hyc : (y ∘ fun _ : Fin (0 + 1) => x5ThIdx S hT.m_eq) =
            fun _ : Fin (0 + 1) => amb.ι G.θ := funext fun _ => hy
        rw [hyc]
      have hker : Pl ∈ RingHom.ker (MvPolynomial.aeval (R := 𝔽)
          (fun j => amb.ι (ηS j))).toRingHom := by
        rw [RingHom.mem_ker]
        show MvPolynomial.aeval (fun j => amb.ι (ηS j)) Pl = 0
        rw [hPl _ (by rw [hθη])]
        have : amb.ι (ηS (x5GaIdx S hT.m_eq l)) = amb.ι (ιc (γ l)) := by rw [hγη]
        simpa [this] using h3
      have := hx Pl hker
      rw [hPl x hxθ] at this
      exact this
  have hsep : ∀ l, ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ (Classical.choose (key l)).roots.toFinset,
      r ≠ amb.ι (ιc (γ l)) → ρ < ‖r - amb.ι (ιc (γ l))‖ := fun l =>
    x5_sep_finset _ _
  choose ρl hρl hsepl using hsep
  obtain ⟨ρ₂, hρ₂, hle⟩ := x5_min_pos ρl hρl
  refine ⟨ρ₂, hρ₂, fun x hx hxX l => ?_⟩
  obtain ⟨hp0, hpx, -⟩ := Classical.choose_spec (key l)
  by_contra hne
  have hroot : x (x5GaIdx S hT.m_eq l) ∈ (Classical.choose (key l)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    exact hpx x hxX (x5b_theta_coord F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρ₂ x hx)
  have h1 := hsepl l _ hroot hne
  have h2 := hx.2 (x5GaIdx S hT.m_eq l)
  rw [hγη] at h2
  linarith [hle l]


/-- **X5b-Ainv** (clause 6 of (L2)): the inverse of `A(x,t)` in the Gauss completion with bounded
entries, and bounded `b(x,t)`, uniformly near `η`. Proof route: `A(x,t)⁻¹ = adj(A)/det`;
`hT.det` at `N = 1` (`AN Q 1 = A`) gives `det A(x, x_0) = c ∏ x_l^{e_l} ∏ (x_0 - x_0^{e_j})` with
`‖x_0‖ = q`, so `‖det A(x,t)‖_G ≥ |det A(x,x_0)| q^{-deg_t}` is bounded below near `η` (unit
coordinates have norm `‖η_l‖ ≠ 0` by the inverse relation); the entries of `adj(A)` and `b` are
polynomials in the coordinates `x`, bounded on the ball. -/
theorem x5b_Ainv :
    ∃ ρ₃ C₃ : ℝ, 0 < ρ₃ ∧ ∀ x ∈ S.fibreBall Gf amb ηS ρ₃,
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
      (Ainv * (S.A.map fun a => gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom) (X 0) a)) = 1) ∧
      (∀ i k, ‖Ainv i k‖ ≤ C₃) ∧
      (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
        (X (0 : Fin (S.h + 1))) (S.b i)) ≤ C₃) := by
  exact x5b_Ainv_gen S Gf amb ηS (by simpa using hT.det 1 le_rfl)

/-- **X5b-Tate** (clause 7 of (L2), T7): the evaluation at `θ` of `𝒢(u^*(x))` is Tate-analytic in
the tail coordinates, centred at `η`, on the ball of radius `‖ϖ₀‖`. Proof route:
`x5b_eval` and additivity give `psEval (𝒢(u^*)) θ = addConst Q c (ι u_i) + addConst Q c (ℓ_i(w))`
with `w = x_{kk i} - η_{kk i}`; `x5b_comp_addConst` makes the second term `addConst Q d w`
(`d` summable at `ρ₁`); take `g i` = `exists_addTate` (`Lc := M`, `r = 1`) applied to
`k ↦ d_k ϖ₀^{Q^k}` at the tail position of `x5ObsIdx (kk i')`, plus the constant
(a `Tate` constant); `tateEval` of the restricted additive series is `addConst`. -/
theorem x5b_tate [CharP M p] (ρ₁ : ℝ) (kk : Fin F.n → Fin m') (ℓ : Fin F.n → ℕ → M)
    (hkk : ∀ i, e (kk i) = F.expObs i)
    (hlog : X5LogData (fun i => (F.φ i).Q0) (fun i m => amb.ι (ιc (co (F.expObs i) m))) ℓ ρ₁)
    (us : (Fin S.m → M) → Fin F.n → M)
    (hus : ∀ x i, us x i = amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))))
    (ϖ₀ : M) (h0 : 0 < ‖ϖ₀‖) (hϖ : ‖ϖ₀‖ ≤ ρ₁) :
    ∃ g : Fin S.D → TateAlg M (S.m - (S.h + 1)), ∀ x ∈ S.fibreBall Gf amb ηS ‖ϖ₀‖, ∀ i,
      ∃ hy : ∀ k : Fin (S.m - (S.h + 1)),
          ‖(x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)) -
            amb.ι (ηS (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)))) / ϖ₀‖ ≤ 1,
        tateEval _ hy (g i) =
          psEval (F.funColM (amb.ι.comp ιc).toRingHom cf (us x) (col i)) (amb.ι Gf.θ) := by
  classical
  obtain ⟨hentire, -⟩ := x5b_co_entire F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hQ0 := x5b_Q0_pow F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hρ : 0 < ρ₁ := hlog.1
  have hmeq := hT.m_eq
  have hheq := hT.h_eq
  let tI : Fin F.n → Fin (S.m - (S.h + 1)) := fun j =>
    ⟨g + F.n + (kk j).val, by have := (kk j).2; omega⟩
  have hidx : ∀ j, (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) (tI j)) : Fin S.m) =
      x5ObsIdx S hT.m_eq (kk j) := by
    intro j
    ext
    simp [x5ObsIdx, tIdxObs, tI]
    omega
  have key : ∀ i : Fin S.D, ∃ gi : TateAlg M (S.m - (S.h + 1)),
      ∀ (y : Fin (S.m - (S.h + 1)) → M) (hy : ∀ k, ‖y k‖ ≤ 1),
        tateEval y hy gi = addConst (F.φ (F.colObs (col i)).1).Q0
          (fun m => amb.ι (ιc (co (F.colObs (col i)) m)))
          (amb.ι (u (F.colObs (col i)).1) + addConst (F.φ (F.colObs (col i)).1).Q0
            (ℓ (F.colObs (col i)).1) (ϖ₀ * y (tI (F.colObs (col i)).1))) := by
    intro i
    refine x5b_tate_core p (F.φ (F.colObs (col i)).1).Q0 (hQ0 _) _ _ ?_ ρ₁ hρ
      (hlog.2.2.2.1 _) ϖ₀ h0 hϖ _ _
    intro R
    simpa only [amb.isometry, hιc] using hentire (F.colObs (col i)) R
  choose gt hgt using key
  refine ⟨gt, fun x hx i => ?_⟩
  have hy : ∀ k : Fin (S.m - (S.h + 1)),
      ‖(x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)) -
        amb.ι (ηS (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)))) / ϖ₀‖ ≤ 1 := by
    intro k
    rw [norm_div, div_le_one h0]
    exact hx.2 _
  refine ⟨hy, ?_⟩
  rw [hgt i, x5b_eval F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT (us x) (col i), hus x]
  have hw : ϖ₀ * ((x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1)
        (tI (F.colObs (col i)).1))) - amb.ι (ηS (Fin.cast (by have := S.hm; omega)
        (Fin.natAdd (S.h + 1) (tI (F.colObs (col i)).1))))) / ϖ₀) =
      x (x5ObsIdx S hT.m_eq (kk (F.colObs (col i)).1)) -
        amb.ι (ηS (x5ObsIdx S hT.m_eq (kk (F.colObs (col i)).1))) := by
    have hne : ϖ₀ ≠ 0 := norm_pos_iff.mp h0
    rw [hidx]
    field_simp
  simp only [hw]

include hγ in
/-- **X5b** ((L2) for the transfer system: "use the analytic branch
`u_i^* = u_i + log_{φ_i}(v_i' - e_{φ_i}(u_i))`, `G_x = 𝒢(u^*)`"). Proof route: `log` = local
inverse of `e` (E3 `exists_local_isometry`), so `u^*` is defined and isometric in `v'` near
`v`; `Gx x = 𝒢(u^*(x))` (`funColM`); bounds and Lipschitz from E4b-c and E3; the difference
equation on `X` near `η` from `hT.comp` (the `γ`-coordinates are fixed on the fibre ball of `X`:
each is a root of a nonzero polynomial over the fixed marking, `special`-style root separation);
`A(x)⁻¹` bounded in Gauss norm by `hT.det`; Tate-analytic evaluation at `θ` from the
convergence of the additive series in `u^*` (T7). -/
theorem transferSystem_L2 :
    ∃ (ρ₀ C₀ : ℝ) (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ϖ₀ : M),
    0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ‖ϖ₀‖ = ρ₀ ∧ 1 ≤ C₀ ∧
    Gx (fun j => amb.ι (ηS j)) = Gs ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i) ∧
      discNorm ‖Gf.θ‖ (Gx x i) ≤ C₀) ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ x' ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖) ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, x ∈ S.X amb ηS → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M)) ∧
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀,
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
      (Ainv * (S.A.map fun a => gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom) (X 0) a)) = 1) ∧
      (∀ i k, ‖Ainv i k‖ ≤ C₀) ∧
      (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
        (X (0 : Fin (S.h + 1))) (S.b i)) ≤ C₀)) ∧
    (∃ g : Fin S.D → TateAlg M (S.m - (S.h + 1)), ∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i,
      ∃ hy : ∀ k : Fin (S.m - (S.h + 1)),
          ‖(x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)) -
            amb.ι (ηS (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)))) / ϖ₀‖ ≤ 1,
        tateEval _ hy (g i) = psEval (Gx x i) (amb.ι Gf.θ)) := by
  classical
  haveI : CharP M p := x5b_charP F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  obtain ⟨ρ₁, kk, ℓ, hkk, hlog⟩ := x5b_log_data F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  let us : (Fin S.m → M) → Fin F.n → M := fun x i =>
    amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i))))
  have hus : ∀ x i, us x i = amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) :=
    fun _ _ => rfl
  obtain ⟨hus0, ⟨R, hR⟩, hLip, hobsX⟩ := x5b_ustar_props F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρ₁ kk ℓ hkk hlog us hus
  obtain ⟨B, Λ, hBΛ⟩ := x5b_funcol_bounds F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT R
  obtain ⟨ρ₂, hρ₂, hγfix⟩ := x5_gamma_fixed F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ
  obtain ⟨ρ₃, C₃, hρ₃, hAinv⟩ := x5b_Ainv F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hρ₁pos : 0 < ρ₁ := hlog.1
  have hρ₁le : ρ₁ ≤ 1 := hlog.2.1
  set ρm : ℝ := min 1 (min ρ₁ (min ρ₂ ρ₃)) with hρm
  have hρm0 : 0 < ρm := lt_min one_pos (lt_min hρ₁pos (lt_min hρ₂ hρ₃))
  have hq := x5b_norm_theta F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hq1 : (1 : ℝ) < ‖amb.ι Gf.θ‖ := by
    rw [amb.isometry, hq]
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hθne : amb.ι Gf.θ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hq1; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρm0 (inv_lt_one_of_one_lt₀ hq1)
  set ϖ₀ : M := ((amb.ι Gf.θ)⁻¹) ^ N with hϖdef
  have hϖnorm : ‖ϖ₀‖ = (‖amb.ι Gf.θ‖⁻¹) ^ N := by
    rw [hϖdef, norm_pow, norm_inv]
  have hϖ0 : 0 < ‖ϖ₀‖ := by
    rw [hϖnorm]; exact pow_pos (inv_pos.mpr (lt_trans one_pos hq1)) _
  have hϖlt : ‖ϖ₀‖ < ρm := by rw [hϖnorm]; exact hN
  have hϖ1 : ‖ϖ₀‖ ≤ ρ₁ := (hϖlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hϖ2 : ‖ϖ₀‖ ≤ ρ₂ :=
    (hϖlt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))).le
  have hϖ3 : ‖ϖ₀‖ ≤ ρ₃ :=
    (hϖlt.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))).le
  have hϖ4 : ‖ϖ₀‖ ≤ 1 := (hϖlt.trans_le (min_le_left _ _)).le
  have hmono : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → ∀ x ∈ S.fibreBall Gf amb ηS ρ,
      x ∈ S.fibreBall Gf amb ηS ρ' := fun ρ ρ' h x hx => ⟨hx.1, fun j => (hx.2 j).trans h⟩
  obtain ⟨gT, hgT⟩ := x5b_tate F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρ₁ kk ℓ hkk hlog us hus ϖ₀ hϖ0 hϖ1
  set C₀ : ℝ := max 1 (max B (max Λ C₃)) with hC₀
  have hC1 : 1 ≤ C₀ := le_max_left _ _
  have hCB : B ≤ C₀ := (le_max_left B (max Λ C₃)).trans (le_max_right 1 _)
  have hCΛ : Λ ≤ C₀ := (le_max_left Λ C₃).trans ((le_max_right B _).trans (le_max_right 1 _))
  have hCC3 : C₃ ≤ C₀ := (le_max_right Λ C₃).trans ((le_max_right B _).trans (le_max_right 1 _))
  refine ⟨‖ϖ₀‖, C₀, fun x d => F.funColM (amb.ι.comp ιc).toRingHom cf (us x) (col d), ϖ₀,
    hϖ0, hϖ4, rfl, hC1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext d
    show F.funColM (amb.ι.comp ιc).toRingHom cf (us (fun j => amb.ι (ηS j))) (col d) = Gs d
    rw [hus0, hT.Gs_eq d]
  · intro x hx i
    have hxR := hR x (hmono _ _ hϖ1 x hx)
    obtain ⟨h1, h2, _⟩ := hBΛ (us x) (us x) hxR hxR (col i)
    exact ⟨h1, h2.trans hCB⟩
  · intro x hx x' hx' i
    have hxR := hR x (hmono _ _ hϖ1 x hx)
    have hxR' := hR x' (hmono _ _ hϖ1 x' hx')
    obtain ⟨_, _, h3⟩ := hBΛ (us x) (us x') hxR hxR' (col i)
    have hs2 : 0 ≤ ⨆ j, ‖x j - x' j‖ := Real.iSup_nonneg (fun _ => norm_nonneg _)
    have hs1 : (⨆ j, ‖us x j - us x' j‖) ≤ ⨆ j, ‖x j - x' j‖ :=
      Real.iSup_le (fun j => hLip x (hmono _ _ hϖ1 x hx) x' (hmono _ _ hϖ1 x' hx') j) hs2
    have hs0 : 0 ≤ ⨆ j, ‖us x j - us x' j‖ := Real.iSup_nonneg (fun _ => norm_nonneg _)
    refine h3.trans ?_
    by_cases hΛ0 : Λ ≤ 0
    · nlinarith
    · push_neg at hΛ0
      nlinarith
  · intro x hx hxX i
    exact hT.comp x (x5b_theta_coord F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ‖ϖ₀‖ x hx)
      (fun l => hγfix x (hmono _ _ hϖ2 x hx) hxX l) (us x)
      (fun k i' hk => hobsX x (hmono _ _ hϖ1 x hx) hxX k i' hk) i
  · intro x hx
    obtain ⟨Ainv, h1, h2, h3⟩ := hAinv x (hmono _ _ hϖ3 x hx)
    exact ⟨Ainv, h1, fun i k => (h2 i k).trans hCC3, fun i => (h3 i).trans hCC3⟩
  · exact ⟨gT, hgT⟩

/-- X6a bridge (`x6a_row_eq`): the row `Gs d` of the transfer system is the Hasse derivative
`hasseT a` of the `q`-th power `coeffPow (Q₀^(j+1))` of the series of `addConst`'s, where
`col d = ⟨i, (a, j)⟩`. This is the unfolded definition of `funColM` at `u' = ι ∘ u`, with
coefficients `ιco = ι ∘ ιc` (`hT.Gs_eq`). No Frobenius identity is needed here. -/
theorem x6a_row_eq (d : Fin S.D) (i : Fin F.n) (a : Fin (F.l i)) (j : Fin (F.φ i).r)
    (hd : col d = ⟨i, (a, j)⟩) :
    Gs d = hasseT a.1 (coeffPow ((F.φ i).Q0 ^ (j.1 + 1))
      (PowerSeries.mk fun b => addConst (F.φ i).Q0
        (fun m => (amb.ι.comp ιc).toRingHom (cf i b m)) (amb.ι (u i)))) := by
  rw [hT.Gs_eq d, hd]
  ext b
  simp [Family.funColM, hasseT, coeffPow, PowerSeries.coeff_mk]

-- X6a obstruction note (haiku-probe128, not a proof). `x6_row_approx` is stated with `hT`
-- omitted, so `Gs d` is an arbitrary `PowerSeries M` and nothing ties it to the Drinfeld data.
-- `exists_approximants` (Exponential/Basic.lean) needs `[KinfAlg Fq K]`, a `DrinfeldData Fq K`
-- and `u : K`, and it approximates `hasseT a (φ.Gcol u j)` only. Here `u` lives in `L`, which
-- has no `Fq`-algebra or `KinfAlg` structure, and `M` is unrelated to `K` except through `hT`.
-- A faithful route needs `hT` restored and an `L`-level (or `Lc`-level) version of E8.
-- Owner 2026-12-23: all section hypotheses (incl. `hT`) are now restored on `x6_row_approx`.
/-- X6 row helper: for a single row `d` of `Gs`, E8 over the closed coefficient subfield of `L`
gives uniform-degree rational approximants with unit denominator on the closed `Gf.θ`-disc,
whose error is `‖Gf.θ‖ ^ (-(lam ^ j))`. -/
theorem x6_row_approx (d : Fin S.D) :
    ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ j : ℕ,
      ∃ (A : Polynomial L) (β : Polynomial L) (γ : PowerSeries M),
        (A.natDegree : ℝ) ≤ cA * (j + 1) ∧ (β.natDegree : ℝ) ≤ cA * (j + 1) ∧
        (β.support.sup fun n => ‖β.coeff n‖₊) = 1 ∧
        (∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ → ‖(β.map amb.ι.toRingHom).eval τ‖ = 1) ∧
        ((β.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ = 1 ∧
        discNorm ‖Gf.θ‖
          ((((A.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ) - Gs d) ≤
          ‖Gf.θ‖ ^ (-(lam ^ j)) := by
  classical
  haveI hUL : IsUltrametricDist L := G.ultrametric
  haveI hCL : CompleteSpace L := G.complete
  rcases hd : col d with ⟨i, a, j⟩
  obtain ⟨s0, hs0, hcard⟩ := hQ i
  have hQ0def : (F.φ i).Q0 = Fintype.card Fq ^ (F.φ i).s := rfl
  obtain ⟨ε, hε⟩ := exists_constEmb (Fq := Fq) (𝔽 := 𝔽) (K := K)
    ⟨(F.φ i).s * s0, by rw [hcard, hQ0def, ← pow_mul]⟩
  set ρ := ratHom ε ιK Gc.θ hθ hε with hρ
  letI algL : Algebra (RatFunc Fq) L := ((ιc : Lc →+* L).comp ρ).toAlgebra
  let T : MTransport Fq K Lc L :=
    ⟨ρ, (ιK : Lc →+* K), (ιc : Lc →+* L), ιK_comp_ratHom ε ιK Gc.θ hθ hε, rfl⟩
  haveI hKinf : KinfAlg Fq L := T.kinfAlg (fun x => hιK x) (fun x => hιc x) hUL hCL
  choose lk hlk using hγκ i
  let κt : ℕ → Lc := fun j => γ (lk j)
  have hκt : ∀ j, T.ιK (κt j) = (F.φ i).κ j := hlk
  let φL : DrinfeldData Fq L := T.data (F.φ i) κt hκt
  have hθρ : T.ρ RatFunc.X = Gc.θ := ratHom_X ε ιK Gc.θ hθ hε
  have hexpc : ∀ m, T.ιK (co (F.expObs i) m) = (F.φ i).expCoeff m := fun m => hco _ m
  have hφfun : ∀ b m, φL.funCoeff b m = ιc (cf i b m) :=
    T.data_funCoeff (F.φ i) κt hκt Gc.θ hθρ _ hexpc (cf i) (fun b m => hcf i b m)
  -- the row is the image of `hasseT a (φL.Gcol (u i) j)`
  have hGs : Gs d = PowerSeries.map amb.ι.toRingHom (hasseT a.1 (φL.Gcol (u i) j)) := by
    rw [hT.Gs_eq d, hd]
    ext b
    simp only [Family.funColM, PowerSeries.coeff_map, coeff_hasseT, DrinfeldData.Gcol, coeffPow,
      DrinfeldData.fSeries, PowerSeries.coeff_mk, map_mul, map_natCast, map_pow]
    congr 2
    unfold addConst
    rw [tsum_map_isometry amb.ι.toRingHom amb.isometry]
    refine tsum_congr fun m => ?_
    rw [map_mul, map_pow, hφfun]
    rfl
  have hq : ‖Gf.θ‖ = (Fintype.card Fq : ℝ) := by
    have h1 : Gf.θ = G.θ := by
      have := hT.marking 0
      simpa [GaussField.marking] using this
    rw [h1, hGθ, hιc, ← hιK, hθ]
    exact CinfField.norm_theta
  obtain ⟨lam, cA, hlam, hcA, hall⟩ := φL.exists_approximants_good (u i) a.1 j
  refine ⟨lam, cA, hlam, hcA, fun jj => ?_⟩
  obtain ⟨A, β, γL, hA, hβ, hgood, hβγ, herr⟩ := hall jj
  have hq1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  refine ⟨A, β, PowerSeries.map amb.ι.toRingHom γL, hA, hβ, ?_, ?_, ?_, ?_⟩
  · -- sup norm
    apply le_antisymm
    · refine Finset.sup_le fun n hn => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [hgood.1]
      · have := hgood.2 n (Nat.one_le_iff_ne_zero.mpr hn0)
        have hqn : 1 ≤ (Fintype.card Fq : ℝ) ^ n := one_le_pow₀ hq1
        have : ‖β.coeff n‖ ≤ 1 := by nlinarith [norm_nonneg (β.coeff n)]
        exact_mod_cast this
    · have h0 : (0 : ℕ) ∈ β.support := by
        rw [Polynomial.mem_support_iff, hgood.1]; exact one_ne_zero
      refine le_trans ?_ (Finset.le_sup h0)
      simp [hgood.1]
  · intro τ hτ
    rw [hq] at hτ
    exact hgood.norm_eval hq1 amb.ι.toRingHom amb.isometry τ hτ
  · rw [Polynomial.polynomial_map_coe, ← map_mul, hβγ, map_one]
  · rw [hq, Polynomial.polynomial_map_coe, hGs, ← map_mul, ← map_sub,
      discNorm_map_isometry amb.ι.toRingHom amb.isometry, ← discNorm_neg', neg_sub]
    exact herr

/-- **X6** ((L3) for the transfer system: "truncate each partial fraction sum for
`𝒟_t^{[a]} σ^j f` at `n = s + s_0` ... This proves (L3)"). Proof route: for each row `d`, E8
`exists_approximants` (applied over a closed subfield of `L` containing `θ`, the `κ`'s and `u`,
which carries the `KinfAlg` structure) gives approximants of `Gs d` with coefficients in `L`;
take `λ = min λ_d`, the common denominator `β_j = ∏_d β_{d,j}` (degree `≤ D cA (j+1)`,
coefficient sup-norm `1` since `β_j(0)` is a unit and `‖β_j‖ = 1` on the disc) and numerators
`A_{d,j} ∏_{d' ≠ d} β_{d',j}`. -/
theorem transferSystem_L3 : ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ j : ℕ,
    ∃ (Aj : Fin S.D → Polynomial L) (βj : Polynomial L) (γj : PowerSeries M),
      (∀ i, ((Aj i).natDegree : ℝ) ≤ cA * (j + 1)) ∧ ((βj.natDegree : ℝ) ≤ cA * (j + 1)) ∧
      (βj.support.sup fun n => ‖βj.coeff n‖₊) = 1 ∧
      (∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ → ‖(βj.map amb.ι.toRingHom).eval τ‖ = 1) ∧
      ((βj.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj = 1 ∧
      ∀ i, discNorm ‖Gf.θ‖
        ((((Aj i).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj - Gs i) ≤
        ‖Gf.θ‖ ^ (-(lam ^ j)) := by
  classical
  letI : IsUltrametricDist L := Gf.ultrametric
  by_cases hD : Nonempty (Fin S.D)
  · have hrow : ∀ d : Fin S.D, ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ j : ℕ,
        ∃ (A : Polynomial L) (β : Polynomial L) (γ : PowerSeries M),
          (A.natDegree : ℝ) ≤ cA * (j + 1) ∧ (β.natDegree : ℝ) ≤ cA * (j + 1) ∧
          (β.support.sup fun n => ‖β.coeff n‖₊) = 1 ∧
          (∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ → ‖(β.map amb.ι.toRingHom).eval τ‖ = 1) ∧
          ((β.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ = 1 ∧
          discNorm ‖Gf.θ‖
            ((((A.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ) - Gs d) ≤
            ‖Gf.θ‖ ^ (-(lam ^ j)) := fun d =>
              x6_row_approx (amb := amb) (S := S) (Gf := Gf) (Gs := Gs) (p := p) (hQ := hQ)
                (hιK := hιK) (hθ := hθ) (hco := hco) (hcf := hcf) (he := he) (hφ := hφ) (hψ := hψ)
                (hγκ := hγκ) (hγinv := hγinv) (hfun := hfun) (hGθ := hGθ) (hker := hker)
                (hiso := hiso) (hT := hT) (d := d)
    choose lam cA hlam hcA hrow using hrow
    let im : Finset ℝ := Finset.univ.image lam
    have himne : im.Nonempty := by
      obtain ⟨d0⟩ := hD
      exact ⟨lam d0, Finset.mem_image.mpr ⟨d0, Finset.mem_univ _, rfl⟩⟩
    let lam0 : ℝ := im.min' himne
    let cA0 : ℝ := max 1 (∑ d : Fin S.D, cA d)
    have hcA_nonneg : ∀ d : Fin S.D, 0 ≤ cA d := fun d => le_trans zero_le_one (hcA d)
    have hcA_le_sum : ∀ d : Fin S.D, cA d ≤ ∑ d' : Fin S.D, cA d' :=
      fun d => Finset.single_le_sum (fun d _ => hcA_nonneg d) (Finset.mem_univ d)
    have hcA_le : ∀ d : Fin S.D, cA d ≤ cA0 := fun d =>
      (hcA_le_sum d).trans (le_max_right _ _)
    have hlam0_gt : 1 < lam0 := by
      have hmem := Finset.min'_mem im himne
      rcases Finset.mem_image.mp hmem with ⟨d, -, hd⟩
      have : lam0 = lam d := hd.symm
      rw [this]
      exact hlam d
    have hlam0_le : ∀ d : Fin S.D, lam0 ≤ lam d := fun d =>
      Finset.min'_le im (lam d) (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
    refine ⟨lam0, cA0, hlam0_gt, le_max_left 1 _, ?_⟩
    intro j
    choose A β γ hrowdata using fun d => hrow d j
    have hAdeg : ∀ d : Fin S.D, ((A d).natDegree : ℝ) ≤ cA d * (j + 1) := fun d => (hrowdata d).1
    have hβdeg : ∀ d : Fin S.D, ((β d).natDegree : ℝ) ≤ cA d * (j + 1) :=
      fun d => (hrowdata d).2.1
    have hβsup : ∀ d : Fin S.D,
        (β d).support.sup (fun n => ‖(β d).coeff n‖₊) = 1 := fun d => (hrowdata d).2.2.1
    have hβeval : ∀ d : Fin S.D, ∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ →
        ‖((β d).map amb.ι.toRingHom).eval τ‖ = 1 := fun d => (hrowdata d).2.2.2.1
    have hβγ : ∀ d : Fin S.D,
        (((β d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d = 1 :=
      fun d => (hrowdata d).2.2.2.2.1
    have hdisc : ∀ d : Fin S.D,
        discNorm ‖Gf.θ‖
          ((((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d - Gs d) ≤
          ‖Gf.θ‖ ^ (-(lam d ^ j)) := fun d => (hrowdata d).2.2.2.2.2
    let βj : Polynomial L := ∏ d : Fin S.D, β d
    let γj : PowerSeries M := ∏ d : Fin S.D, γ d
    let Aj : Fin S.D → Polynomial L := fun d =>
      A d * ∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, β d'
    have hcoeff_le_one : ∀ p : Polynomial L,
        p.support.sup (fun n => ‖p.coeff n‖₊) = 1 → ∀ n, ‖p.coeff n‖ ≤ 1 := by
      intro p hp n
      by_cases hn : n ∈ p.support
      · have h := Finset.le_sup (s := p.support)
          (f := fun k => ‖p.coeff k‖₊) hn
        rw [hp] at h
        exact NNReal.coe_le_coe.mp (by simpa using h)
      · have hzero : p.coeff n = 0 := by
          by_contra h
          exact hn ((Polynomial.mem_support_iff).mpr h)
        rw [hzero, norm_zero]
        exact zero_le_one
    have hnorm_mul_coeff : ∀ p q : Polynomial L,
        (∀ n, ‖p.coeff n‖ ≤ 1) → (∀ n, ‖q.coeff n‖ ≤ 1) →
        ∀ n, ‖(p * q).coeff n‖ ≤ 1 := by
      intro p q hp hq n
      rw [Polynomial.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num : (0:ℝ) ≤ 1) ?_
      intro x hx
      rw [norm_mul]
      exact mul_le_one₀ (hp x.1) (norm_nonneg _) (hq x.2)
    have hprod_coeff : ∀ s : Finset (Fin S.D), ∀ f : Fin S.D → Polynomial L,
        (∀ d ∈ s, ∀ n, ‖(f d).coeff n‖ ≤ 1) →
        ∀ n, ‖(∏ d ∈ s, f d).coeff n‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro f _ n
          rw [Finset.prod_empty]
          by_cases hn : n = 0 <;> simp [Polynomial.coeff_one, hn]
      | insert a s ha ih =>
          intro f hf n
          rw [Finset.prod_insert ha]
          exact hnorm_mul_coeff _ _ (hf a (Finset.mem_insert_self a s))
            (ih f (fun d hd => hf d (Finset.mem_insert_of_mem hd))) n
    have hβ_le : ∀ n, ‖βj.coeff n‖ ≤ 1 := by
      have h := hprod_coeff (Finset.univ : Finset (Fin S.D)) β
        (fun d _ n => hcoeff_le_one (β d) (hβsup d) n)
      intro n
      simpa [βj] using h n
    have hβ_sup_le : βj.support.sup (fun n => ‖βj.coeff n‖₊) ≤ 1 := by
      rw [Finset.sup_le_iff]
      intro n hn
      exact NNReal.coe_le_coe.mp (by simpa using hβ_le n)
    have hβ_coeff0 : ∀ d : Fin S.D, ‖(β d).coeff 0‖ = 1 := by
      intro d
      have hτ : ‖(0 : M)‖ ≤ ‖Gf.θ‖ := by
        rw [norm_zero]
        exact norm_nonneg _
      have h := hβeval d 0 hτ
      have heval : ((β d).map amb.ι.toRingHom).eval 0 = amb.ι ((β d).coeff 0) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_zero]
        rfl
      rw [heval, amb.isometry] at h
      exact h
    have hβ_coeff_zero : (βj).coeff 0 = ∏ d : Fin S.D, (β d).coeff 0 := by
      have hev : (Polynomial.constantCoeff βj) = ∏ d : Fin S.D,
          Polynomial.constantCoeff (β d) := by
        rw [show βj = ∏ d ∈ Finset.univ, β d from rfl]
        simp only [map_prod]
      simpa [Polynomial.constantCoeff_apply] using hev
    have hβ_constant_norm : ‖βj.coeff 0‖ = 1 := by
      rw [hβ_coeff_zero, norm_prod]
      exact Finset.prod_eq_one (fun d _ => hβ_coeff0 d)
    have hβ_sup_ge : (1 : NNReal) ≤ βj.support.sup (fun n => ‖βj.coeff n‖₊) := by
      have hmem : 0 ∈ βj.support := by
        rw [Polynomial.mem_support_iff]
        intro h0
        have := hβ_constant_norm
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      have h := Finset.le_sup (s := βj.support)
        (f := fun n => ‖βj.coeff n‖₊) hmem
      have hnorm : (‖βj.coeff 0‖₊ : NNReal) = 1 := by
        apply NNReal.coe_injective
        simpa using hβ_constant_norm
      simpa [hnorm] using h
    have hβ_sup : βj.support.sup (fun n => ‖βj.coeff n‖₊) = 1 :=
      le_antisymm hβ_sup_le hβ_sup_ge
    have hβj_eval : ∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ →
        ‖(βj.map amb.ι.toRingHom).eval τ‖ = 1 := by
      intro τ hτ
      rw [show βj = ∏ d ∈ Finset.univ, β d from rfl,
        Polynomial.map_prod, Polynomial.eval_prod]
      rw [norm_prod]
      exact Finset.prod_eq_one (fun d _ => hβeval d τ hτ)
    have hmapβ_coe : ∀ d : Fin S.D,
        (((β d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d = 1 :=
      fun d => hβγ d
    have hcoe_prod : ∀ (s : Finset (Fin S.D)) (f : Fin S.D → Polynomial M),
        (((∏ d ∈ s, f d : Polynomial M) : PowerSeries M)) =
          ∏ d ∈ s, (f d : PowerSeries M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro f; simp
      | insert a s ha ih =>
          intro f
          rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]
    have hβj_gamma : ((βj.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj = 1 := by
      rw [show βj = ∏ d ∈ Finset.univ, β d from rfl, Polynomial.map_prod]
      change (((∏ d ∈ Finset.univ, (β d).map amb.ι.toRingHom : Polynomial M) :
          Polynomial M) : PowerSeries M) * (∏ d ∈ Finset.univ, γ d) = 1
      rw [hcoe_prod Finset.univ (fun d => (β d).map amb.ι.toRingHom),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun d _ => hβγ d)
    refine ⟨Aj, βj, γj, ?_, ?_, hβ_sup, hβj_eval, hβj_gamma, ?_⟩
    · intro d
      have hdeg : (Aj d).natDegree ≤ (A d).natDegree +
          ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, (β d').natDegree := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have := Polynomial.natDegree_prod_le ((Finset.univ : Finset (Fin S.D)).erase d) (β)
        omega
      have hreal : ((Aj d).natDegree : ℝ) ≤ ((A d).natDegree : ℝ) +
          ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, ((β d').natDegree : ℝ) := by
        exact_mod_cast hdeg
      have htermA : ((A d).natDegree : ℝ) ≤ cA d * (j + 1) := hAdeg d
      have htermB : ∀ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
          ((β d').natDegree : ℝ) ≤ cA d' * (j + 1) := fun d' _ => hβdeg d'
      have hsumB : ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
          ((β d').natDegree : ℝ) ≤ (∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, cA d') *
              (j + 1) := by
        calc ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, ((β d').natDegree : ℝ)
            ≤ ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, cA d' * (j + 1) :=
                Finset.sum_le_sum htermB
          _ = (∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, cA d') * (j + 1) := by
                rw [Finset.sum_mul]
      calc ((Aj d).natDegree : ℝ)
          ≤ ((A d).natDegree : ℝ) +
              ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, ((β d').natDegree : ℝ) := hreal
        _ ≤ cA d * (j + 1) + (∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, cA d') *
              (j + 1) := add_le_add htermA hsumB
        _ = (cA d + ∑ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, cA d') *
              (j + 1) := by ring
        _ = (∑ d' : Fin S.D, cA d') * (j + 1) := by
              rw [Finset.add_sum_erase (Finset.univ : Finset (Fin S.D)) cA (Finset.mem_univ d)]
        _ ≤ cA0 * (j + 1) := by
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · -- βj degree
      have hnat : βj.natDegree ≤ ∑ d : Fin S.D, (β d).natDegree := by
        simpa [βj] using Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin S.D)) β
      have hreal : (βj.natDegree : ℝ) ≤
          ∑ d : Fin S.D, ((β d).natDegree : ℝ) := by
        exact_mod_cast hnat
      calc (βj.natDegree : ℝ)
          ≤ ∑ d : Fin S.D, ((β d).natDegree : ℝ) := hreal
        _ ≤ ∑ d : Fin S.D, cA d * (j + 1) := Finset.sum_le_sum (fun d _ => hβdeg d)
        _ = (∑ d : Fin S.D, cA d) * (j + 1) := by rw [Finset.sum_mul]
        _ ≤ cA0 * (j + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · intro d
      have hEq : (((Aj d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj =
          (((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d := by
        have hAjmap : (Aj d).map amb.ι.toRingHom =
            (A d).map amb.ι.toRingHom *
              ∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
                (β d').map amb.ι.toRingHom := by
          dsimp [Aj]
          rw [Polynomial.map_mul, Polynomial.map_prod]
        have hcoeAj : (((Aj d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) =
            (((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) *
              ∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
                (((β d').map amb.ι.toRingHom : Polynomial M) : PowerSeries M) := by
          rw [hAjmap, Polynomial.coe_mul, hcoe_prod]
        have hγj : γj = ∏ d' : Fin S.D, γ d' := rfl
        have hprod_one :
            (∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
                (((β d').map amb.ι.toRingHom : Polynomial M) : PowerSeries M)) *
              (∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, γ d') = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one (fun d' _ => hβγ d')
        rw [hcoeAj, hγj, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin S.D)) γ
          (Finset.mem_univ d)]
        calc
          (((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) *
                (∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
                  (((β d').map amb.ι.toRingHom : Polynomial M) : PowerSeries M)) *
              (γ d * ∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, γ d') =
            (((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d *
              ((∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d,
                  (((β d').map amb.ι.toRingHom : Polynomial M) : PowerSeries M)) *
                (∏ d' ∈ (Finset.univ : Finset (Fin S.D)).erase d, γ d')) := by ring
          _ = (((A d).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γ d := by
              rw [hprod_one, mul_one]
      rw [hEq]
      have hdisc_d := hdisc d
      have hpow_le : ‖Gf.θ‖ ^ (-(lam d ^ j)) ≤ ‖Gf.θ‖ ^ (-(lam0 ^ j)) := by
        have hpow : lam0 ^ j ≤ lam d ^ j :=
          pow_le_pow_left₀ (by linarith [hlam0_gt]) (hlam0_le d) j
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt Gf.one_lt_norm_theta)
          (neg_le_neg hpow)
      exact hdisc_d.trans hpow_le
  · -- empty index set
    refine ⟨2, 1, by norm_num, le_rfl, ?_⟩
    intro j
    have hsup1 : (1 : Polynomial L).support.sup (fun n => ‖(1 : Polynomial L).coeff n‖₊) = 1 := by
      have hsupp : (1 : Polynomial L).support = {0} := by
        ext n
        by_cases h : n = 0 <;> simp [Polynomial.mem_support_iff, Polynomial.coeff_one, h]
      rw [hsupp]
      simp [Polynomial.coeff_one]
    refine ⟨fun d => (hD ⟨d⟩).elim, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d
      exact (hD ⟨d⟩).elim
    · rw [Polynomial.natDegree_one]
      simp
      exact add_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ (j:ℝ)) zero_le_one
    · exact hsup1
    · intro τ hτ
      simp
    · simp
    · intro d
      exact (hD ⟨d⟩).elim

/-! ### X5c sub-helpers (`transferSystem_L4`)

Split (sonnet-x5): coordinates on `X` (`x5c_obs_same`, `x5c_input_rel`), the (tel) relation
(`x5c_tel_coeff`, `x5c_tel_M`, `x5c_tel_rel`), uniqueness of `Gx` (`x5c_unique`, from
`x5c_contract_core`) and the isolation `hiso` (`x5c_iso_apply`). Shared with X5b: `x5b_eval`,
`x5b_ustar_props`, `x5_gamma_fixed`. -/

/-- **X5c-obs** on `X`, observation coordinates with the same index are equal (the relation
`X_k - X_k'` vanishes at `η`: `x5b_obs`, `ι` injective). -/
theorem x5c_obs_same : ∀ x ∈ S.X amb ηS, ∀ k k' : Fin m', e k = e k' →
    x (x5ObsIdx S hT.m_eq k) = x (x5ObsIdx S hT.m_eq k') := by
  intro x hx k k' hek
  have h1 := x5b_obs F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
    hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT k
  have h2 := x5b_obs F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
    hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT k'
  rw [hek] at h1
  have hmem : (MvPolynomial.X (x5ObsIdx S hT.m_eq k) - MvPolynomial.X (x5ObsIdx S hT.m_eq k') :
      MvPolynomial (Fin S.m) 𝔽) ∈
      RingHom.ker (MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, h1, h2, sub_self]
  have hx' := hx _ hmem
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero] at hx'
  exact hx'

/-- **X5c-input** on `X`, an input observation equals the input coordinate (the relation
`X_k - X_{u_i}` vanishes at `η`: `x5b_obs`, `x5b_co_input`, `hT.pt`). -/
theorem x5c_input_rel : ∀ x ∈ S.X amb ηS, ∀ (k : Fin m') (i : Fin F.n),
    e k = ⟨i, Sum.inl ()⟩ → x (x5ObsIdx S hT.m_eq k) = x (x5UIdx S hT.m_eq i) := by
  intro x hx k i hek
  have h1 := x5b_obs F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
    hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT k
  rw [hek] at h1
  dsimp only at h1
  -- the input coordinate of the transfer point is `u i`
  have hU : amb.ι (ηS (x5UIdx S hT.m_eq i)) = amb.ι (u i) := by
    have hidx : Fin.cast hT.m_eq (x5UIdx S hT.m_eq i) = tIdxU H g F.n m' i := by
      ext
      simp [x5UIdx]
    rw [hT.pt, hidx]
    simp [transferPoint, tIdxU, Fin.append_left, Fin.append_right]
  -- the series of the input has coefficients `[m = 0]`, so `addConst` is the identity
  have hconst : addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co ⟨i, Sum.inl ()⟩ m)))
      (amb.ι (u i)) = amb.ι (u i) := by
    have hco0 : ∀ m, amb.ι (ιc (co ⟨i, Sum.inl ()⟩ m)) = if m = 0 then 1 else 0 := by
      intro m
      rw [x5b_co_input F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
        hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i m]
      split_ifs <;> simp
    simp only [addConst, hco0]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      simp [hm]
  have hmem : (MvPolynomial.X (x5ObsIdx S hT.m_eq k) - MvPolynomial.X (x5UIdx S hT.m_eq i) :
      MvPolynomial (Fin S.m) 𝔽) ∈
      RingHom.ker (MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, h1, hconst, hU, sub_self]
  have hx' := hx _ hmem
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero] at hx'
  exact hx'

/-- **X5c-tel-coeff** (E5c `tel_values`, termwise, over `Lc`): `∑_j γ_{l_j} · co(col (0,j)) m` is
`co (expObs) m` for `m ≥ 1` and `0` for `m = 0`. Proof route: injectivity of `ιK`, `hco`, `hlc`,
`DrinfeldData.colCoeff`, and the recurrence `expCoeff_recurrence_fin` (as in `hterm` of
`tel_values`). -/
theorem x5c_tel_coeff (i : Fin F.n) (lc : Fin (F.φ i).r → Fin g)
    (hlc : ∀ j, ιK (γ (lc j)) = (F.φ i).κ (j.1 + 1)) (m : ℕ) :
    ∑ j : Fin (F.φ i).r, γ (lc j) * co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m =
      if m = 0 then 0 else co (F.expObs i) m := by
  apply ιK.injective
  -- K-level (tel) coefficient identity: `∑_j κ_{j+1} colCoeff_0 j m = [m ≠ 0] expCoeff m`
  have hK : ∑ j : Fin (F.φ i).r, (F.φ i).κ (j.1 + 1) * (F.φ i).colCoeff 0 j.1 m =
      if m = 0 then 0 else (F.φ i).expCoeff m := by
    by_cases hm : m = 0
    · subst hm
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [DrinfeldData.colCoeff]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      rw [if_neg (by omega : ¬ (t + 1 = 0))]
      have hterm : ∀ j : Fin (F.φ i).r,
          (F.φ i).κ (j.1 + 1) * (F.φ i).colCoeff 0 j.1 (t + 1) =
            (if j.1 + 1 ≤ t + 1 then (F.φ i).κ (j.1 + 1) *
              (F.φ i).expCoeff (t + 1 - (j.1 + 1)) ^ ((F.φ i).Q0 ^ (j.1 + 1)) else 0) *
              (theta Fq K ^ ((F.φ i).Q0 ^ (t + 1)) - theta Fq K)⁻¹ := by
        intro j
        by_cases hj : j.1 + 1 ≤ t + 1
        · simp only [DrinfeldData.colCoeff, if_pos hj, zero_add, pow_one, div_eq_mul_inv]
          ring
        · simp only [DrinfeldData.colCoeff, if_neg hj]
          ring
      have hF := Fin.sum_univ_eq_sum_range (fun j : ℕ => if j + 1 ≤ t + 1 then
          (F.φ i).κ (j + 1) * (F.φ i).expCoeff (t + 1 - (j + 1)) ^ ((F.φ i).Q0 ^ (j + 1))
          else 0) (F.φ i).r
      have hfilt : ∑ j ∈ Finset.range (F.φ i).r, (if j + 1 ≤ t + 1 then
          (F.φ i).κ (j + 1) * (F.φ i).expCoeff (t + 1 - (j + 1)) ^ ((F.φ i).Q0 ^ (j + 1))
          else 0) = ∑ j ∈ Finset.range (min (t + 1) (F.φ i).r),
            (F.φ i).κ (j + 1) * (F.φ i).expCoeff (t + 1 - (j + 1)) ^ ((F.φ i).Q0 ^ (j + 1)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have hdef : (F.φ i).expCoeff (t + 1) = (theta Fq K ^ ((F.φ i).Q0 ^ (t + 1))
          - theta Fq K)⁻¹ * ∑ j ∈ Finset.range (min (t + 1) (F.φ i).r),
            (F.φ i).κ (j + 1) * (F.φ i).expCoeff (t - j) ^ ((F.φ i).Q0 ^ (j + 1)) := by
        rw [DrinfeldData.expCoeff]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hF, hfilt, hdef, mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show t + 1 - (j + 1) = t - j by omega]
  rw [map_sum]
  have hobs : ∀ j : Fin (F.φ i).r,
      ιK (γ (lc j) * co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m) =
        (F.φ i).κ (j.1 + 1) * (F.φ i).colCoeff 0 j.1 m := by
    intro j
    rw [map_mul, hlc j, hco] <;> rfl
  refine (Finset.sum_congr rfl fun j _ => hobs j).trans ?_
  rw [hK]
  split_ifs with hm
  · simp
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hco] <;> rfl

/-- **X5c-tel-M** (E5c on `M`): `∑_j κ_j F_j(u') = e(u') - u'` at every `u' ∈ M`. Proof route:
`x5c_tel_coeff` termwise (apply `amb.ι ∘ ιc`), entire summability `x5b_co_entire`, `tsum`
algebra (compare `tel_values`). -/
theorem x5c_tel_M (i : Fin F.n) (lc : Fin (F.φ i).r → Fin g)
    (hlc : ∀ j, ιK (γ (lc j)) = (F.φ i).κ (j.1 + 1)) (u' : M) :
    ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
        addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m))) u' =
      addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) u' - u' := by
  have hE0 : co (F.expObs i) 0 = 1 :=
    (x5b_co_entire F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
      hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT).2 i
  have hent := (x5b_co_entire F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ
    hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT).1
  -- summability of the observation series at `u'` in `M`
  have hS : ∀ j : F.ObsIdx,
      Summable (fun m => amb.ι (ιc (co j m)) * u' ^ ((F.φ j.1).Q0 ^ m)) := by
    intro j
    refine Summable.of_norm ?_
    refine (hent j ‖u'‖).congr fun m => ?_
    rw [norm_mul, norm_pow, (amb.isometry (ιc (co j m))).trans (hιc (co j m))]
  -- the (tel) coefficient identity, transported to `M`
  have hcoef0 : ∀ m, ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
      amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) =
      if m = 0 then 0 else amb.ι (ιc (co (F.expObs i) m)) := by
    intro m
    have hc := congrArg (fun z => amb.ι (ιc z))
      (x5c_tel_coeff F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
        hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i lc hlc m)
    simp only [map_sum, map_mul] at hc
    rw [hc]
    split_ifs <;> simp
  have hR : ∀ m, ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
      (amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) * u' ^ ((F.φ i).Q0 ^ m)) =
      if m = 0 then 0 else amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m) := by
    intro m
    have e1 : ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
        (amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) * u' ^ ((F.φ i).Q0 ^ m)) =
        (∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
          amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m))) * u' ^ ((F.φ i).Q0 ^ m) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, hcoef0 m]
    split_ifs <;> simp
  -- exchange the finite sum with the series
  have hL : ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
      ∑' m, amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) * u' ^ ((F.φ i).Q0 ^ m) =
      ∑' m, ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
        (amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) * u' ^ ((F.φ i).Q0 ^ m)) := by
    have key := Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun j m => amb.ι (ιc (γ (lc j))) *
        (amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)) * u' ^ ((F.φ i).Q0 ^ m)))
      (fun j _ => (hS (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩)).mul_left _)
    refine (Finset.sum_congr rfl fun j _ => tsum_mul_left.symm).trans key.symm
  have hG : Summable (fun m => amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m)) :=
    hS (F.expObs i)
  have hsplit : ∀ m, (if m = 0 then (0 : M) else
      amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m)) =
      amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m) - (if m = 0 then u' else 0) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [hE0]
    · simp [hm]
  have hGs : HasSum (fun m => amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m) -
      (if m = 0 then u' else 0)) (∑' m, amb.ι (ιc (co (F.expObs i) m)) * u' ^ ((F.φ i).Q0 ^ m) - u') :=
    hG.hasSum.sub (hasSum_ite_eq 0 u')
  simp only [addConst]
  rw [hL, tsum_congr hR, tsum_congr hsplit, hGs.tsum_eq]

/-- **X5c-tel-rel** (the polynomial relation (tel) on `X`): the input coordinate is
`v' - ∑_j κ_j w_j` in terms of the exponential coordinate `kx`, the `γ`-coordinates `lc j` and the
evaluated-column coordinates `kc j`. Proof route: pick `kx, kc` by `he`, `lc` by `hγκ`; the
polynomial relation vanishes at `η` by `x5c_tel_M` at `ι u_i`, `x5b_obs`, `hT.pt`; hence on `X`. -/
theorem x5c_tel_rel (i : Fin F.n) :
    ∃ (kx : Fin m') (kc : Fin (F.φ i).r → Fin m') (lc : Fin (F.φ i).r → Fin g),
      e kx = F.expObs i ∧ (∀ j, e (kc j) = F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) ∧
      (∀ j, ιK (γ (lc j)) = (F.φ i).κ (j.1 + 1)) ∧
      ∀ x ∈ S.X amb ηS, x (x5UIdx S hT.m_eq i) = x (x5ObsIdx S hT.m_eq kx) -
        ∑ j, x (x5GaIdx S hT.m_eq (lc j)) * x (x5ObsIdx S hT.m_eq (kc j)) := by
  obtain ⟨kx, hkx⟩ := he (F.expObs i)
  choose kc hkc using fun j : Fin (F.φ i).r => he (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩)
  choose lc hlc using fun j : Fin (F.φ i).r => hγκ i (j.1 + 1)
  refine ⟨kx, kc, lc, hkx, hkc, hlc, ?_⟩
  intro x hx
  -- coordinates of the transfer point: input, `γ`-coordinates and observations
  have hU : amb.ι (ηS (x5UIdx S hT.m_eq i)) = amb.ι (u i) := by
    have hidx : Fin.cast hT.m_eq (x5UIdx S hT.m_eq i) = tIdxU H g F.n m' i := by
      ext
      simp [x5UIdx]
    rw [hT.pt, hidx]
    simp [transferPoint, tIdxU, Fin.append_left, Fin.append_right]
  have hGa : ∀ j : Fin (F.φ i).r,
      amb.ι (ηS (x5GaIdx S hT.m_eq (lc j))) = amb.ι (ιc (γ (lc j))) := by
    intro j
    have hidx : Fin.cast hT.m_eq (x5GaIdx S hT.m_eq (lc j)) = tIdxγ H g F.n m' (lc j) := by
      ext
      simp [x5GaIdx]
    rw [hT.pt, hidx]
    simp [transferPoint, tIdxγ, Fin.append_left, Fin.append_right]
  have hobsE : amb.ι (ηS (x5ObsIdx S hT.m_eq kx)) =
      addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (amb.ι (u i)) := by
    have h1 := x5b_obs F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
      hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT kx
    rw [hkx] at h1
    exact h1
  have hobsC : ∀ j : Fin (F.φ i).r, amb.ι (ηS (x5ObsIdx S hT.m_eq (kc j))) =
      addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)))
        (amb.ι (u i)) := by
    intro j
    have h1 := x5b_obs F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ
      hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT (kc j)
    rw [hkc j] at h1
    exact h1
  have hprod : ∀ j : Fin (F.φ i).r,
      amb.ι (ηS (x5GaIdx S hT.m_eq (lc j))) * amb.ι (ηS (x5ObsIdx S hT.m_eq (kc j))) =
        amb.ι (ιc (γ (lc j))) * addConst (F.φ i).Q0
          (fun m => amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)))
          (amb.ι (u i)) := by
    intro j
    rw [hGa j, hobsC j]
  -- the polynomial relation vanishes at `η`, hence on `X`
  have hmem : (MvPolynomial.X (x5UIdx S hT.m_eq i) - MvPolynomial.X (x5ObsIdx S hT.m_eq kx) +
      ∑ j : Fin (F.φ i).r, MvPolynomial.X (x5GaIdx S hT.m_eq (lc j)) *
        MvPolynomial.X (x5ObsIdx S hT.m_eq (kc j)) : MvPolynomial (Fin S.m) 𝔽) ∈
      RingHom.ker (MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [map_add, map_sub, map_sum, map_mul, MvPolynomial.aeval_X]
    rw [hU, hobsE, Finset.sum_congr rfl fun j _ => hprod j,
      x5c_tel_M F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv
        hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i lc hlc (amb.ι (u i))]
    ring
  have hx' := hx _ hmem
  simp only [map_add, map_sub, map_sum, map_mul, MvPolynomial.aeval_X] at hx'
  linear_combination hx'

/-- **X5c-unique helper**: the point `ι ∘ ηS` lies in every fibre ball of nonnegative radius
(marking from `hT.pt`, `hT.marking`, as in `x5c_iso_apply`). -/
theorem x5c_eta_mem (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (fun j => amb.ι (ηS j)) ∈ S.fibreBall Gf amb ηS ρ := by
  have x4b_tp_theta : transferPoint Gc a φ γ G ιc hιc u hu (tIdxθ H g F.n m') = G.θ := by
    have h0 : tIdxθ H g F.n m' = Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g
        (Fin.castAdd (0 + H) (0 : Fin 1)))) := rfl
    rw [h0]
    simp [transferPoint, Fin.append_left]
  have x4b_tp_zeta : ∀ k : Fin (0 + H), transferPoint Gc a φ γ G ιc hιc u hu
      (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1 k)))) = G.ζ k := by
    intro k
    simp [transferPoint, Fin.append_left, Fin.append_right]
  have hmarkS : ∀ k : Fin (S.h + 1), ηS (S.mark k) = Gf.marking k := by
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark 0) = tIdxθ H g F.n m' := by
        ext
        simp [FrobSystem.mark, tIdxθ]
      rw [hidx, x4b_tp_theta]
      simp [GaussField.marking]
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark k'.succ) =
          Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1
            (Fin.cast (show S.h = 0 + H by rw [zero_add]; exact hT.h_eq) k')))) := by
        ext
        simp [FrobSystem.mark] <;> omega
      rw [hidx, x4b_tp_zeta]
      simp [GaussField.marking]
  exact ⟨fun i => by show amb.ι (ηS (S.mark i)) = _; rw [hmarkS], fun j => by simpa using hρ⟩

/-- **X5c-unique helper**: `|𝔽|` is a power of `p` (`𝔽 ↪ M`, `CharP M p`), so `coeffPow |𝔽|`
is additive. -/
theorem x5c_coeffPow_sub_sec [CharP M p] (f f' : PowerSeries M) :
    coeffPow (Fintype.card 𝔽) (f - f') = coeffPow (Fintype.card 𝔽) f - coeffPow (Fintype.card 𝔽) f' := by
  have hp0 : (p : 𝔽) = 0 := by
    apply (algebraMap 𝔽 M).injective
    rw [map_natCast, map_zero]
    exact CharP.cast_eq_zero M p
  obtain ⟨q, hq⟩ := CharP.exists 𝔽
  have hdvd : q ∣ p := (CharP.cast_eq_zero_iff 𝔽 q p).mp hp0
  haveI : CharP 𝔽 p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h1 | h1
    · rw [h1] at hq
      exact (one_ne_zero (by exact_mod_cast CharP.cast_eq_zero 𝔽 1 : (1 : 𝔽) = 0)).elim
    · rw [h1] at hq
      exact hq
  obtain ⟨n, -, hn⟩ := FiniteField.card 𝔽 p
  refine PowerSeries.ext fun b => ?_
  simp only [coeffPow, PowerSeries.coeff_mk, map_sub]
  rw [hn]
  exact sub_pow_char_pow (p := p) _ _ _

include hγ in
/-- **X5c-unique** (step (i) of X5c): near `η` on `X`, any `Gx` as in `L4` equals `𝒢(u^*(x))`, and
the observation coordinates with `e k = expObs i` are `e_{φ_i}(u^*_i)`. Proof route:
`Δ = Gx x - 𝒢(u^*(x))` has `σ_Q Δ = A(x,t) Δ` (`hdiff`, `hT.comp` with `x5b_ustar_props`,
`x5_gamma_fixed`, `x5b_theta_coord`; `coeffPow` additive, char `p`), `‖Δ‖_q ≤ (C₀ + Λ)‖x - η‖` (Lipschitz
of `Gx`, `x5b_funcol_bounds`, `u^*` Lipschitz), `x5b_Ainv` for the inverse bound, and
`x5c_contract_core` with `δ = (C₀ + Λ) ρ₁`, `C δ^{Q-1} < 1`. -/
theorem x5c_unique [CharP M p] (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M)
    (hGx : Gx (fun j => amb.ι (ηS j)) = Gs) (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hlip : ∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ x' ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hdiff : ∀ x ∈ S.fibreBall Gf amb ηS ρ₀, x ∈ S.X amb ηS → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M)) :
    ∃ (ρ₁ : ℝ) (us : (Fin S.m → M) → Fin F.n → M), 0 < ρ₁ ∧
      (∀ x ∈ S.fibreBall Gf amb ηS ρ₁, x ∈ S.X amb ηS → ∀ (k : Fin m') (i : Fin F.n),
        e k = F.expObs i → x (x5ObsIdx S hT.m_eq k) =
          addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (us x i)) ∧
      (∀ x ∈ S.fibreBall Gf amb ηS ρ₁, x ∈ S.X amb ηS → ∀ d : Fin S.D,
        Gx x d = F.funColM (amb.ι.comp ιc).toRingHom cf (us x) (col d)) := by
  classical
  -- data of the analytic branch `u^*` (as in `transferSystem_L2`)
  obtain ⟨ρl, kk, ℓ, hkk, hlog⟩ := x5b_log_data F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  let us : (Fin S.m → M) → Fin F.n → M := fun x i =>
    amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i))))
  have hus : ∀ x i, us x i = amb.ι (u i) + addConst (F.φ i).Q0 (ℓ i)
      (x (x5ObsIdx S hT.m_eq (kk i)) - amb.ι (ηS (x5ObsIdx S hT.m_eq (kk i)))) :=
    fun _ _ => rfl
  obtain ⟨hus0, ⟨R, hR⟩, hLip, hobsX⟩ := x5b_ustar_props F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρl kk ℓ hkk hlog us hus
  obtain ⟨B, Λ, hBΛ⟩ := x5b_funcol_bounds F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT R
  obtain ⟨ρ₂, hρ₂, hγfix⟩ := x5_gamma_fixed F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ
  obtain ⟨ρ₃, C₃, hρ₃, hAinv⟩ := x5b_Ainv F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hρl : 0 < ρl := hlog.1
  have hq := x5b_norm_theta F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hr1 : (1 : ℝ) ≤ ‖Gf.θ‖ := by
    rw [hq]; exact_mod_cast (Fintype.one_lt_card (α := Fq)).le
  have hQ2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  -- constants
  set C : ℝ := max 1 C₃ with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  set Kc : ℝ := max C₀ 0 + max Λ 0 + 1 with hKc
  have hKc0 : 0 < Kc := by positivity
  set ε : ℝ := min 1 (1 / (2 * C)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  set ρ₁ : ℝ := min (min ρ₀ ρl) (min (min ρ₂ ρ₃) (ε / Kc)) with hρ₁def
  have hρ₁ : 0 < ρ₁ :=
    lt_min (lt_min hρ₀ hρl) (lt_min (lt_min hρ₂ hρ₃) (div_pos hε0 hKc0))
  have hmono : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → ∀ x ∈ S.fibreBall Gf amb ηS ρ,
      x ∈ S.fibreBall Gf amb ηS ρ' := fun ρ ρ' h x hx => ⟨hx.1, fun j => (hx.2 j).trans h⟩
  have h10 : ρ₁ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h1l : ρ₁ ≤ ρl := (min_le_left _ _).trans (min_le_right _ _)
  have h12 : ρ₁ ≤ ρ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h13 : ρ₁ ≤ ρ₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h1ε : ρ₁ ≤ ε / Kc := (min_le_right _ _).trans (min_le_right _ _)
  set η' : Fin S.m → M := fun j => amb.ι (ηS j) with hη'
  have hη0 : η' ∈ S.fibreBall Gf amb ηS ρ₁ :=
    x5c_eta_mem F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρ₁ hρ₁.le
  refine ⟨ρ₁, us, hρ₁, fun x hx hxX k i hk => hobsX x (hmono _ _ h1l x hx) hxX k i hk, ?_⟩
  intro x hx hxX
  have hx0 := hmono _ _ h10 x hx
  have hxl := hmono _ _ h1l x hx
  have hη0' := hmono _ _ h10 η' hη0
  have hηl := hmono _ _ h1l η' hη0
  let GG : Fin S.D → PowerSeries M := fun d => F.funColM (amb.ι.comp ιc).toRingHom cf (us x) (col d)
  let Δ : Fin S.D → PowerSeries M := fun d => Gx x d - GG d
  -- difference equation for `𝒢(u^*(x))`
  have hcompx : ∀ d, coeffPow (Fintype.card 𝔽) (GG d) =
      ∑ k, ((S.atPt x (S.A d k) : Polynomial M) : PowerSeries M) * GG k +
        ((S.atPt x (S.b d) : Polynomial M) : PowerSeries M) := fun d =>
    hT.comp x (x5b_theta_coord F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT ρ₁ x hx)
      (fun l => hγfix x (hmono _ _ h12 x hx) hxX l) (us x)
      (fun k i' hk => hobsX x hxl hxX k i' hk) d
  have heq : ∀ d, coeffPow (Fintype.card 𝔽) (Δ d) =
      ∑ k, ((S.A.map (S.atPt x) d k : Polynomial M) : PowerSeries M) * Δ k := by
    intro d
    simp only [Δ, Matrix.map_apply]
    rw [x5c_coeffPow_sub_sec F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT,
      hdiff x hx0 hxX d, hcompx d]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  -- smallness of `Δ`
  have hsup : ∀ y y' : Fin S.m → M, y ∈ S.fibreBall Gf amb ηS ρ₁ → y' = η' →
      (⨆ j, ‖y j - y' j‖) ≤ ρ₁ := by
    intro y y' hy hy'
    subst hy'
    exact Real.iSup_le (fun j => hy.2 j) hρ₁.le
  have hsup' : (⨆ j, ‖η' j - x j‖) ≤ ρ₁ :=
    Real.iSup_le (fun j => by rw [norm_sub_rev]; exact hx.2 j) hρ₁.le
  have hRx := hR x hxl
  have hRη := hR η' hηl
  have hΔdisc : ∀ d, IsDisc ‖Gf.θ‖ (Δ d) := fun d =>
    (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).sub_mem (hdisc x hx0 d)
      (hBΛ (us x) (us x) hRx hRx (col d)).1
  have hΔn : ∀ d, discNorm ‖Gf.θ‖ (Δ d) ≤ Kc * ρ₁ := by
    intro d
    have hsplit : Δ d = (Gx x d - Gx η' d) +
        (F.funColM (amb.ι.comp ιc).toRingHom cf (us η') (col d) - GG d) := by
      have h1 : Gx η' d = F.funColM (amb.ι.comp ιc).toRingHom cf (us η') (col d) := by
        rw [hGx, hus0, hT.Gs_eq d]
      simp only [Δ]; rw [h1]; ring
    have hd1 : IsDisc ‖Gf.θ‖ (Gx x d - Gx η' d) :=
      (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).sub_mem (hdisc x hx0 d) (hdisc η' hη0' d)
    have hd2 : IsDisc ‖Gf.θ‖
        (F.funColM (amb.ι.comp ιc).toRingHom cf (us η') (col d) - GG d) :=
      (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).sub_mem
        (hBΛ (us η') (us η') hRη hRη (col d)).1 (hBΛ (us x) (us x) hRx hRx (col d)).1
    have hb1 : discNorm ‖Gf.θ‖ (Gx x d - Gx η' d) ≤ Kc * ρ₁ := by
      have hs := hsup x η' hx rfl
      have hs0 : 0 ≤ ⨆ j, ‖x j - η' j‖ := Real.iSup_nonneg (fun _ => norm_nonneg _)
      refine (hlip x hx0 η' hη0' d).trans ?_
      calc C₀ * ⨆ j, ‖x j - η' j‖ ≤ max C₀ 0 * ⨆ j, ‖x j - η' j‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
        _ ≤ max C₀ 0 * ρ₁ := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
        _ ≤ Kc * ρ₁ := mul_le_mul_of_nonneg_right (by
              have := le_max_right Λ 0; rw [hKc]; linarith) hρ₁.le
    have hb2 : discNorm ‖Gf.θ‖
        (F.funColM (amb.ι.comp ιc).toRingHom cf (us η') (col d) - GG d) ≤ Kc * ρ₁ := by
      have hu1 : (⨆ i, ‖us η' i - us x i‖) ≤ ρ₁ :=
        Real.iSup_le (fun i => (hLip η' hηl x hxl i).trans hsup') hρ₁.le
      have hs0 : 0 ≤ ⨆ i, ‖us η' i - us x i‖ := Real.iSup_nonneg (fun _ => norm_nonneg _)
      refine (hBΛ (us η') (us x) hRη hRx (col d)).2.2.trans ?_
      calc Λ * ⨆ i, ‖us η' i - us x i‖ ≤ max Λ 0 * ⨆ i, ‖us η' i - us x i‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
        _ ≤ max Λ 0 * ρ₁ := mul_le_mul_of_nonneg_left hu1 (le_max_right _ _)
        _ ≤ Kc * ρ₁ := mul_le_mul_of_nonneg_right (by
              have := le_max_right C₀ 0; rw [hKc]; linarith) hρ₁.le
    rw [hsplit]
    exact (discNorm_add_le (lt_of_lt_of_le one_pos hr1) hd1 hd2).trans (max_le hb1 hb2)
  -- pass to the unit disc
  have hΔ1 : ∀ d, IsDisc 1 (Δ d) := fun d => (isDisc_mono one_pos hr1 (hΔdisc d)).1
  have hΔ1n : ∀ d, discNorm 1 (Δ d) ≤ Kc * ρ₁ := fun d =>
    (isDisc_mono one_pos hr1 (hΔdisc d)).2.trans (hΔn d)
  have hδ0 : 0 ≤ Kc * ρ₁ := by positivity
  have hδε : Kc * ρ₁ ≤ ε := by
    have := mul_le_mul_of_nonneg_left h1ε hKc0.le
    rwa [mul_div_cancel₀ _ hKc0.ne'] at this
  have hδ1 : Kc * ρ₁ ≤ 1 := hδε.trans (min_le_left _ _)
  have hCδ : C * (Kc * ρ₁) ^ (Fintype.card 𝔽 - 1) < 1 := by
    have hp : (Kc * ρ₁) ^ (Fintype.card 𝔽 - 1) ≤ Kc * ρ₁ :=
      pow_le_of_le_one hδ0 hδ1 (by omega)
    have h2 : Kc * ρ₁ ≤ 1 / (2 * C) := hδε.trans (min_le_right _ _)
    have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
    calc C * (Kc * ρ₁) ^ (Fintype.card 𝔽 - 1) ≤ C * (1 / (2 * C)) :=
          mul_le_mul_of_nonneg_left (hp.trans h2) hC0.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  obtain ⟨Ainv, hA, hAb, -⟩ := hAinv x (hmono _ _ h13 x hx)
  have hA' : Ainv * ((S.A.map (S.atPt x)).map fun a => gaussPoly M (S.h + 1)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) a)) = 1 := by
    convert hA using 2
    ext i k
    simp only [Matrix.map_apply, FrobSystem.atPt, Polynomial.coe_mapRingHom, Polynomial.eval₂_map]
  have hzero := x5c_contract_core S.h S.D (Fintype.card 𝔽) hQ2 C (Kc * ρ₁) hC1 hδ0 hCδ
    (S.A.map (S.atPt x)) Ainv hA' (fun i k => (hAb i k).trans (le_max_right _ _)) Δ hΔ1 hΔ1n heq
  intro d
  exact sub_eq_zero.mp (hzero d)

/-- **X5c-iso** (`hiso` for `M`, `amb.ι`): a point of `X` near `η` with the marking fixed, whose
observation coordinates are the additive series at its input coordinates, is `η`.
Proof route: `hiso M amb.ι amb.isometry` gives `ρ`; `x ∈ X = Var.locus` is `x ∈ locus (ι ∘ η)` by
`hT.pt`; marking coordinates by `fibreBall` and the index casts; the obs condition for every
`hu'` is `x5b_phi_eval` at `x_U`. -/
theorem x5c_iso_apply :
    ∃ ρ₄ : ℝ, 0 < ρ₄ ∧ ∀ x ∈ S.fibreBall Gf amb ηS ρ₄, x ∈ S.X amb ηS →
      (∀ k : Fin m', x (x5ObsIdx S hT.m_eq k) =
        addConst (F.φ (e k).1).Q0 (fun m => amb.ι (ιc (co (e k) m)))
          (x (x5UIdx S hT.m_eq (e k).1))) →
      x = fun j => amb.ι (ηS j) := by
  obtain ⟨ρ, hρ, hiso'⟩ := hiso M amb.ι amb.isometry
  refine ⟨ρ, hρ, fun x hxF hxX hobs => ?_⟩
  -- coordinates of the transfer point (as in `isFrobPoint_transferSystem`)
  have x4b_tp_theta : transferPoint Gc a φ γ G ιc hιc u hu (tIdxθ H g F.n m') = G.θ := by
    have h0 : tIdxθ H g F.n m' = Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g
        (Fin.castAdd (0 + H) (0 : Fin 1)))) := rfl
    rw [h0]
    simp [transferPoint, Fin.append_left]
  have x4b_tp_zeta : ∀ k : Fin (0 + H), transferPoint Gc a φ γ G ιc hιc u hu
      (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1 k)))) = G.ζ k := by
    intro k
    simp [transferPoint, Fin.append_left, Fin.append_right]
  have hmarkS : ∀ k : Fin (S.h + 1), ηS (S.mark k) = Gf.marking k := by
    intro k
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark 0) = tIdxθ H g F.n m' := by
        ext
        simp [FrobSystem.mark, tIdxθ]
      rw [hidx, x4b_tp_theta]
      simp [GaussField.marking]
    · rw [hT.pt, hT.marking]
      have hidx : Fin.cast hT.m_eq (S.mark k'.succ) =
          Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g (Fin.natAdd 1
            (Fin.cast (show S.h = 0 + H by rw [zero_add]; exact hT.h_eq) k')))) := by
        ext
        simp [FrobSystem.mark] <;> omega
      rw [hidx, x4b_tp_zeta]
      simp [GaussField.marking]
  have hpt' : ∀ k : Fin (1 + (0 + H) + g + F.n + m'),
      ηS (Fin.cast hT.m_eq.symm k) = transferPoint Gc a φ γ G ιc hιc u hu k := by
    intro k
    rw [hT.pt]
    simp
  -- the transported point `y = x ∘ cast`
  let y : Fin (1 + (0 + H) + g + F.n + m') → M := fun k => x (Fin.cast hT.m_eq.symm k)
  have hloc : y ∈ Var.locus 𝔽 M (fun k => amb.ι (transferPoint Gc a φ γ G ιc hιc u hu k)) := by
    intro P hP
    have hP2 : MvPolynomial.aeval (R := 𝔽)
        (fun k => amb.ι (transferPoint Gc a φ γ G ιc hιc u hu k)) P = 0 := hP
    have hcomp : (fun j => amb.ι (ηS j)) ∘ Fin.cast hT.m_eq.symm =
        fun k => amb.ι (transferPoint Gc a φ γ G ιc hιc u hu k) :=
      funext fun k => by simp only [Function.comp, hpt']
    have hP' : MvPolynomial.rename (Fin.cast hT.m_eq.symm) P ∈
        RingHom.ker (MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))).toRingHom := by
      show MvPolynomial.aeval (R := 𝔽) (fun j => amb.ι (ηS j))
        (MvPolynomial.rename (Fin.cast hT.m_eq.symm) P) = 0
      rw [MvPolynomial.aeval_rename, hcomp]
      exact hP2
    have hx2 := hxX _ hP'
    rw [MvPolynomial.aeval_rename] at hx2
    exact hx2
  -- the θ- and ζ-coordinates agree with the marking
  have hcoord : ∀ i' : Fin (1 + (0 + H)),
      y (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i'))) =
        amb.ι (transferPoint Gc a φ γ G ιc hιc u hu
          (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i')))) := by
    intro i'
    have hidx2 : Fin.cast hT.m_eq.symm (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i'))) =
        S.mark (Fin.cast (by rw [hT.h_eq]; omega) i') := by
      ext
      simp [FrobSystem.mark] <;> omega
    have hidx3 : Fin.cast hT.m_eq (S.mark (Fin.cast (by rw [hT.h_eq]; omega) i')) =
        Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i')) := by
      ext
      simp [FrobSystem.mark] <;> omega
    show x (Fin.cast hT.m_eq.symm (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i')))) = _
    rw [hidx2, hxF.1, ← hmarkS, hT.pt, hidx3]
  have hbound : ∀ k : Fin (1 + (0 + H) + g + F.n + m'),
      ‖y k - amb.ι (transferPoint Gc a φ γ G ιc hιc u hu k)‖ ≤ ρ := by
    intro k
    have h1 := hxF.2 (Fin.cast hT.m_eq.symm k)
    rw [hpt'] at h1
    exact h1
  have hobsH : letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete;
      ∀ (hu' : ∀ i, ‖y (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))‖ ≤
        ‖Gc.θ‖ ^ (-a)) (k : Fin m'),
      y (Fin.natAdd (1 + (0 + H) + g + F.n) k) =
        polydiscEval (amb.ι.comp ιc).toRingHom (fun x => (amb.isometry (ιc x)).trans (hιc x))
          (fun i => y (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))) hu' (φ k) := by
    letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
    intro hu' k
    have hφk := x5b_phi_eval F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ
      hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT k
      (fun i => y (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))) hu'
    refine Eq.trans ?_ hφk.symm
    exact hobs k
  have hconc := hiso' y hloc hcoord hbound hobsH
  funext j
  have h := congrFun hconc (Fin.cast hT.m_eq j)
  have hy : y (Fin.cast hT.m_eq j) = x j := by
    simp [y, Fin.cast_cast]
  rw [hy] at h
  exact h.trans (congrArg amb.ι (hT.pt j).symm)

include hγ in
/-- **X5c** ((L4) for the transfer system, with the restricted L4 of `IsAdmissible`: "If
`E(x) = 0` on `X`, then (tel) forces each input coordinate to equal `u_i^*` ... All graph
equations then hold, so the isolation in Proposition `prop:special` proves (L4)"). Proof route:
(i) any Lipschitz `Gx` with `Gx η = Gs` solving the difference equation on `X` near `η` equals
`𝒢(u^*(x))` there: the difference `Δ` satisfies `Δ = A(x)⁻¹ σ_Q Δ` with `‖σ_Q Δ‖ ≤ ‖Δ‖^Q`
and `‖Δ‖ ≤ C ‖x - η‖` small, so `Δ = 0`; (ii) `E(x) = 0` makes the `w`-coordinates the
evaluated columns at `u^*`; (tel) (E5c `tel_values`, a polynomial relation over `𝔽` vanishing at
`η`, hence on `X`) gives `u' = u^*`; so `v' = e(u')` and all observation coordinates are
`φ_k(u')` (X0); conclude with `hiso` for `M`, `amb.ι`. -/
theorem transferSystem_L4 :
    ∀ Gx : (Fin S.m → M) → Fin S.D → PowerSeries M, Gx (fun j => amb.ι (ηS j)) = Gs →
    ∀ (ρ₀ C₀ : ℝ), 0 < ρ₀ →
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i)) →
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, ∀ x' ∈ S.fibreBall Gf amb ηS ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖) →
    (∀ x ∈ S.fibreBall Gf amb ηS ρ₀, x ∈ S.X amb ηS → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M)) →
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ x ∈ S.fibreBall Gf amb ηS ρ₁, x ∈ S.X amb ηS →
      (∀ i, aeval x (S.y i) = psEval (Gx x i) (amb.ι Gf.θ)) → x = fun j => amb.ι (ηS j) := by
  classical
  haveI : CharP M p := x5b_charP F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  intro Gx hGx0 ρ₀ C₀ hρ₀ hdisc hlip hdiff
  obtain ⟨ρ₁, us, hρ₁, hobs, huniq⟩ := x5c_unique F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ Gx hGx0 ρ₀ C₀ hρ₀ hdisc hlip hdiff
  obtain ⟨ρ₂, hρ₂, hγfix⟩ := x5_gamma_fixed F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT hγ
  obtain ⟨ρ₄, hρ₄, hisoA⟩ := x5c_iso_apply F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT
  have hmono : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → ∀ x ∈ S.fibreBall Gf amb ηS ρ,
      x ∈ S.fibreBall Gf amb ηS ρ' := fun ρ ρ' h x hx => ⟨hx.1, fun j => (hx.2 j).trans h⟩
  refine ⟨min ρ₁ (min ρ₂ ρ₄), lt_min hρ₁ (lt_min hρ₂ hρ₄), ?_⟩
  intro x hx hxX hE
  have hx1 := hmono _ _ (min_le_left _ _) x hx
  have hx2 := hmono _ _ ((min_le_right _ _).trans (min_le_left _ _)) x hx
  have hx4 := hmono _ _ ((min_le_right _ _).trans (min_le_right _ _)) x hx
  -- evaluated-column coordinates are the evaluated columns at `u^*`
  have hcol : ∀ (k : Fin m') (d : F.FunIdx), e k = F.colObs d →
      x (x5ObsIdx S hT.m_eq k) =
        addConst (F.φ (F.colObs d).1).Q0 (fun m => amb.ι (ιc (co (F.colObs d) m)))
          (us x (F.colObs d).1) := by
    intro k d hk
    obtain ⟨k', hk', hy⟩ := hT.y_eq (col.symm d)
    rw [Equiv.apply_symm_apply] at hk'
    have h1 := hE (col.symm d)
    rw [hy, MvPolynomial.aeval_X, huniq x hx1 hxX (col.symm d), Equiv.apply_symm_apply,
      x5b_eval F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT (us x) d] at h1
    rw [x5c_obs_same F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT x hxX k k' (hk.trans hk'.symm)]
    exact h1
  -- (tel) forces the input coordinates to be `u^*`
  have hU : ∀ i, x (x5UIdx S hT.m_eq i) = us x i := by
    intro i
    obtain ⟨kx, kc, lc, hkx, hkc, hlc, hrel⟩ := x5c_tel_rel F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i
    rw [hrel x hxX, hobs x hx1 hxX kx i hkx]
    have hsum : ∑ j, x (x5GaIdx S hT.m_eq (lc j)) * x (x5ObsIdx S hT.m_eq (kc j)) =
        ∑ j : Fin (F.φ i).r, amb.ι (ιc (γ (lc j))) *
          addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.colObs ⟨i, (⟨0, F.l_pos i⟩, j)⟩) m)))
            (us x i) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγfix x (hmono _ _ ((min_le_right _ _).trans (min_le_left _ _)) x hx) hxX (lc j),
        hcol (kc j) ⟨i, (⟨0, F.l_pos i⟩, j)⟩ (hkc j)]
      try rfl
    rw [hsum, x5c_tel_M F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i lc hlc (us x i)]
    ring
  refine hisoA x hx4 hxX fun k => ?_
  rcases hek : e k with ⟨i, s | s | ⟨a', j'⟩⟩
  · rcases s
    rw [x5c_input_rel F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT x hxX k i hek]
    have : (fun m => amb.ι (ιc (co ⟨i, Sum.inl ()⟩ m))) = DrinfeldData.inputCoeff := by
      funext m
      rw [x5b_co_input F D₀ sel p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ ψ g γ 𝔓 H he hφ hψ hγκ hγinv hfun L G ιc hιc u hu hGθ hker hiso amb S Gf ηS Gs col hT i m]
      by_cases hm : m = 0 <;> simp [DrinfeldData.inputCoeff, hm]
    simp only [this]
    exact (x2a1_addConst_inputCoeff _ _).symm
  · rcases s
    show x (x5ObsIdx S hT.m_eq k) =
      addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co (F.expObs i) m))) (x (x5UIdx S hT.m_eq i))
    rw [hU i]
    exact hobs x hx1 hxX k i hek
  · show x (x5ObsIdx S hT.m_eq k) =
      addConst (F.φ i).Q0 (fun m => amb.ι (ιc (co ⟨i, Sum.inr (Sum.inr (a', j'))⟩ m)))
        (x (x5UIdx S hT.m_eq i))
    rw [hU i]
    exact hcol k ⟨i, (a', j')⟩ hek

/-- **X4f** (`sec:transfer`, second inequality of (topbound): `trdeg_{M(t)} M(t)(𝒢(u)) ≥ D₀`,
"since `D_b ∉ 𝔓` for every `b`"). Some `D₀` rows of `Gs` are algebraically independent over
`M(t)`. Proof route: apply `hfun` with `E = M` and `ev = amb.ι ∘ polydiscEval_u`, whose kernel
is `𝔓` by `hker` (`amb.ι` injective); `ev (ψ i b)` is the `t^b`-coefficient of
`Gs (col.symm (sel i))` by `hψ`, `hcf`, X0 and `hT.Gs_eq`; `sel` is injective since the family
is independent; take `s = image of col.symm ∘ sel`. -/
theorem transferSystem_funIndep : ∃ s : Finset (Fin S.D), s.card = D₀ ∧
    AlgebraicIndependent (RatFunc M)
      (fun i : s => (HahnSeries.ofPowerSeries ℤ M (Gs i.1) : LaurentSeries M)) := by
  classical
  letI : IsUltrametricDist Lc := Gc.ultrametric
  letI : CompleteSpace Lc := Gc.complete
  letI : IsUltrametricDist L := G.ultrametric
  letI : CompleteSpace L := G.complete
  let r : ℝ := ‖Gc.θ‖ ^ (-a)
  let evL : PolydiscAlg Lc F.n r →+* L :=
    polydiscEval ιc.toRingHom hιc u hu
  let evM : PolydiscAlg Lc F.n r →+* M :=
    amb.ι.toRingHom.comp evL
  have hamb_inj : Function.Injective amb.ι := by
    intro x y hxy
    have hsub : amb.ι (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hnorm : ‖x - y‖ = 0 := by
      rw [← amb.isometry (x - y), hsub, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hkerM : RingHom.ker evM = 𝔓 := by
    ext f
    rw [RingHom.mem_ker]
    change amb.ι (polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓
    constructor
    · intro h
      exact (hker f).mp (hamb_inj (by simpa using h))
    · intro hf
      rw [(hker f).mpr hf, map_zero]
  have hIndep := hfun M evM hkerM
  have hcoeff : ∀ (i : Fin D₀) (b : ℕ),
      evM (ψ i b) = PowerSeries.coeff b (Gs (col.symm (sel i))) := by
    intro i b
    have hψib := hψ i b
    set mu : F.FunIdx := sel i with hmu
    rcases mu with ⟨i0, a0, j0⟩
    let Q0 : ℕ := (F.φ i0).Q0
    have hQ2 : 2 ≤ Q0 := by
      dsimp [Q0, DrinfeldData.Q0]
      have hq2 : 2 ≤ Fintype.card Fq := by
        have := Fintype.one_lt_card (α := Fq); omega
      exact le_trans hq2 (Nat.le_self_pow (Nat.ne_of_gt (F.φ i0).s_pos) (Fintype.card Fq))
    have hθpos : 0 < ‖Gc.θ‖ := lt_trans zero_lt_one Gc.one_lt_norm_theta
    have hrpos : 0 < r := zpow_pos hθpos (-a)
    have hιK_inj : Function.Injective ιK := by
      intro x y hxy
      have hsub : ιK (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hnorm : ‖x - y‖ = 0 := by
        rw [← hιK (x - y), hsub, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    let c0 : Lc := (((b + a0.1).choose a0.1 : ℕ) : Lc)
    let f0 : MvPowerSeries (Fin F.n) Lc :=
      MvPowerSeries.C c0 * addX Q0 (cf i0 (b + a0.1)) i0 ^ (Q0 ^ (j0.1 + 1))
    have hmap_add : MvPowerSeries.map (ιK : Lc →+* K)
        (addX Q0 (cf i0 (b + a0.1)) i0) =
        addX Q0 ((F.φ i0).funCoeff (b + a0.1)) i0 := by
      rw [map_addX]
      congr 1
      funext m
      exact hcf i0 (b + a0.1) m
    have hmap_f0 : MvPowerSeries.map (ιK : Lc →+* K) f0 =
        F.funSeries (⟨i0, a0, j0⟩ : F.FunIdx) b := by
      dsimp [f0, c0]
      rw [map_mul, map_pow, MvPowerSeries.map_C]
      simp only [hmap_add]
      have hscalar : MvPowerSeries.C ((ιK : Lc →+* K)
            (((b + a0.1).choose a0.1 : ℕ) : Lc)) =
          (((b + a0.1).choose a0.1 : ℕ) : MvPowerSeries (Fin F.n) K) := by
        rw [show (ιK : Lc →+* K) (((b + a0.1).choose a0.1 : ℕ) : Lc) =
            (((b + a0.1).choose a0.1 : ℕ) : K) by exact map_natCast _ _]
        rw [MvPowerSeries.c_eq_algebraMap]
        simp
      rw [hscalar]
      rfl
    have hψval : ((ψ i b : PolydiscAlg Lc F.n r) : MvPowerSeries (Fin F.n) Lc) = f0 := by
      apply mvps_map_injective (σ := Fin F.n) (φ := (ιK : Lc →+* K)) hιK_inj
      have hψib' : MvPowerSeries.map (ιK : Lc →+* K) (ψ i b) =
          F.funSeries (⟨i0, a0, j0⟩ : F.FunIdx) b := by
        simpa using hψib
      rw [hψib', hmap_f0]
    have hcf_entire : ∀ R : ℝ, 0 < R →
        Filter.Tendsto (fun m => ‖cf i0 (b + a0.1) m‖ * R ^ (Q0 ^ m)) Filter.atTop (nhds 0) := by
      intro R hR
      have hfun := funCoeff_entire (K := K) (F.φ i0) (b + a0.1) R hR
      have hEq : (fun m => ‖cf i0 (b + a0.1) m‖ * R ^ (Q0 ^ m)) =
          (fun m => ‖(F.φ i0).funCoeff (b + a0.1) m‖ * R ^ ((F.φ i0).Q0 ^ m)) := by
        funext m
        dsimp [Q0]
        rw [← hcf i0 (b + a0.1) m, hιK]
      rw [hEq]
      exact hfun
    let g : PolydiscAlg Lc F.n r :=
      ⟨addX Q0 (cf i0 (b + a0.1)) i0,
       addX_isRestricted Q0 hQ2 (cf i0 (b + a0.1)) hcf_entire i0 r hrpos⟩
    let cg : PolydiscAlg Lc F.n r :=
      ⟨MvPowerSeries.C c0, MvPowerSeries.isRestricted_C (fun _ : Fin F.n => r) c0⟩
    have hpair : ψ i b = cg * g ^ (Q0 ^ (j0.1 + 1)) := by
      apply Subtype.ext
      change (ψ i b : MvPowerSeries (Fin F.n) Lc) =
        MvPowerSeries.C c0 * (addX Q0 (cf i0 (b + a0.1)) i0) ^ (Q0 ^ (j0.1 + 1))
      rw [hψval]
    have hcg_eval : polydiscEval ιc.toRingHom hιc u hu cg = ιc c0 := by
      have hmono : cg = (⟨MvPowerSeries.monomial 0 c0,
          MvPowerSeries.isRestricted_monomial (fun _ : Fin F.n => r) 0 c0⟩ :
            PolydiscAlg Lc F.n r) := by
        apply Subtype.ext
        simp [cg, MvPowerSeries.monomial_zero_eq_C_apply]
      rw [hmono]
      rw [show polydiscEval ιc.toRingHom hιc u hu
          (⟨MvPowerSeries.monomial 0 c0,
            MvPowerSeries.isRestricted_monomial (fun _ : Fin F.n => r) 0 c0⟩ :
              PolydiscAlg Lc F.n r) =
          MvPowerSeries.restrictedEval₂ ιc.toRingHom u (fun x => (hιc x).le) hu
            ⟨MvPowerSeries.monomial 0 c0,
              MvPowerSeries.isRestricted_monomial (fun _ : Fin F.n => r) 0 c0⟩ from rfl]
      rw [MvPowerSeries.restrictedEval₂_monomial]
      simp
    have hevalL : evL (ψ i b) =
        ιc c0 * (addConst Q0 (fun m => ιc (cf i0 (b + a0.1) m)) (u i0)) ^ (Q0 ^ (j0.1 + 1)) := by
      change polydiscEval ιc.toRingHom hιc u hu (ψ i b) = _
      rw [hpair]
      rw [map_mul, map_pow]
      rw [hcg_eval]
      rw [polydiscEval_addX_eval (Q := Q0) (hQ := hQ2)
        (a := cf i0 (b + a0.1)) (ha := hcf_entire) (i := i0) (r := r) (hr := hrpos)
        ιc.toRingHom hιc u hu]
      rfl
    have hmap_addConst : amb.ι (addConst Q0 (fun m => ιc (cf i0 (b + a0.1) m)) (u i0)) =
        addConst Q0 (fun m => (amb.ι.comp ιc).toRingHom (cf i0 (b + a0.1) m))
          (amb.ι (u i0)) := by
      simpa using map_addConst_ringHom amb.ι.toRingHom amb.isometry Q0
        (fun m => ιc (cf i0 (b + a0.1) m)) (u i0)
    have hGs := hT.Gs_eq (col.symm (⟨i0, a0, j0⟩ : F.FunIdx))
    have hcol : col (col.symm (⟨i0, a0, j0⟩ : F.FunIdx)) = ⟨i0, a0, j0⟩ :=
      col.apply_symm_apply _
    change evM (ψ i b) = PowerSeries.coeff b (Gs (col.symm (⟨i0, a0, j0⟩ : F.FunIdx)))
    rw [hGs, hcol]
    dsimp [Family.funColM]
    rw [PowerSeries.coeff_mk]
    change evM (ψ i b) = ((b + a0.1).choose a0.1 : M) *
      addConst Q0 (fun m => (amb.ι.comp ιc).toRingHom (cf i0 (b + a0.1) m)) (amb.ι (u i0)) ^
        (Q0 ^ (j0.1 + 1))
    change amb.ι (evL (ψ i b)) = _
    rw [hevalL]
    rw [map_mul, map_pow]
    rw [hmap_addConst]
    have hscalarM : amb.ι (ιc c0) = (((b + a0.1).choose a0.1 : ℕ) : M) := by
      dsimp [c0]
      rw [show ιc (((b + a0.1).choose a0.1 : ℕ) : Lc) =
          (((b + a0.1).choose a0.1 : ℕ) : L) by exact map_natCast _ _]
      exact map_natCast amb.ι _
    rw [hscalarM]
  have hF1 : (fun i : Fin D₀ =>
      (HahnSeries.ofPowerSeries ℤ M (PowerSeries.mk fun b => evM (ψ i b)) : LaurentSeries M)) =
      (fun i : Fin D₀ =>
        (HahnSeries.ofPowerSeries ℤ M (Gs (col.symm (sel i))) : LaurentSeries M)) := by
    funext i
    congr 1
    ext b
    rw [PowerSeries.coeff_mk]
    exact hcoeff i b
  rw [hF1] at hIndep
  let f : Fin D₀ → Fin S.D := fun i => col.symm (sel i)
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hIndep.injective
    change (HahnSeries.ofPowerSeries ℤ M (Gs (f i)) : LaurentSeries M) =
      (HahnSeries.ofPowerSeries ℤ M (Gs (f j)) : LaurentSeries M)
    rw [show f i = f j from hij]
  let s : Finset (Fin S.D) := Finset.univ.image f
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj]
    simp
  · let e : Fin D₀ ≃ s := Equiv.ofBijective
      (fun i : Fin D₀ => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun i j h => hfinj (Subtype.ext_iff.mp h),
       fun x => by
         obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2
         exact ⟨i, Subtype.ext hi⟩⟩
    have hcomp : (fun x : s =>
        (HahnSeries.ofPowerSeries ℤ M (Gs x.1) : LaurentSeries M)) ∘ e =
        (fun i : Fin D₀ =>
          (HahnSeries.ofPowerSeries ℤ M (Gs (f i)) : LaurentSeries M)) := rfl
    exact (algebraicIndependent_equiv' e hcomp).mp hIndep

end TransferSystem

end DenisAxSchanuel
