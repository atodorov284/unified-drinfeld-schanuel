module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCJoint
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCDescent
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCNorm
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCKummerSpan

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase C assembly and wave-2 split for `thm:main`(a)

Preprint `main.tex`: §`sec:norm` (Lemma `isog`, eq. `sep`, normalization, eq. `midentity`,
Lemma `reshape`), §`sec:galois` and §`sec:joint` (Theorem `joint`).

Structure:
1. **Assembly** (`mainA_drinfeld_arith_assembly`, `mainA_drinfeld_rel_assembly`): Theorem A
   (`theoremA_arithmetic`, `theoremA_relative`, frozen in `Statement.lean`) plus the functional
   lower bound of Theorem `joint` (`joint_functional_*`, wave 3). These have exactly the
   statements of `mainA_drinfeld_arith/rel` of `StatementC.lean`; when the statements are frozen
   the owner moves those two theorems here (assemblies live downstream) and deletes the sorried
   copies.
2. **Wave 3** (single sorried lemmas, split later): `joint_functional_arith`, `joint_functional_rel`
   (§`sec:galois`, §`sec:joint`: Proposition `columns`, Proposition `translate`, Lemma `kum`,
   Lemma `twistsep`, period part, basis bookkeeping).
3. **Wave 2** (exact statements, routes in the docstrings): bridge lemmas, Lemma `isog`,
   eq. `sep`, existence of normalization and classes, eq. `midentity`, Lemma `reshape`,
   finiteness of `g`.

This part proves the lower bound `≥ Δ` of the functional transcendence degree, which is all
that `thm:main` uses. The upper bound of eq. `exactfunc`, and with it the equality and the
independence of `Δ` from the choices, is proved in `Drinfeld/PhaseCUpper.lean`.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

/-! ### Wave 3 and the assembly

The functional lower bound of Theorem `joint` (`joint_functional_arith`, `joint_functional_rel`)
and the assemblies `mainA_drinfeld_*_assembly` are at the end of this file, after the wave-2
lemmas they use. The wave-3 pieces independent of wave 2 are in `Drinfeld/PhaseCJoint.lean`. -/

/-! ### Wave 2 statements

Setting (N): `K` is `C_∞`-like. The constant part of an additive series is `arithEv1 = addConst`.
Setting (F): `C` is algebraically closed, constant part `0` (`relEv1`); only the lemmas that
involve evaluation are repeated (`*_rel`). In all of these `𝔭` is a prime ideal so that `L` is a
field, and observations/columns are those of `StatementC.lean` (`obsAt`, `funColAt`). -/

section Wave2

variable {Fq : Type*} [Field Fq] [Fintype Fq]

-- `arithEv1` (setting (N)) and `relEv1` (setting (F)) are defined in `PhaseCJoint.lean`.

/-! #### Bridge between `Family.obs`/`Family.funCol` and `obsAt`/`funColAt` (size S) -/

theorem DrinfeldData.two_le_Q0G {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) : 2 ≤ φ.Q0 := by
  unfold DrinfeldData.Q0
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ Fintype.card Fq ^ 1 := Nat.pow_le_pow_left hq 1
    _ ≤ Fintype.card Fq ^ φ.s := Nat.pow_le_pow_right (by omega) φ.s_pos

theorem addSubst_X_eq_addX {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C)
    (i : Fin n) : addSubst Q a (MvPowerSeries.X i) = addX Q a i := by
  funext μ
  simp only [addSubst, addX, MvPowerSeries.coeff_X_pow]
  have hinj : Function.Injective (fun k : ℕ => Q ^ k) := Nat.pow_right_injective hQ
  split_ifs with h
  · have hk := Nat.find_spec h
    set k := Nat.find h
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk, mul_one]
    · intro m _ hm
      rw [if_neg, mul_zero]
      intro h'
      rw [hk] at h'
      exact hm (hinj (Finsupp.single_injective i h').symm)
    · intro hk'
      exfalso; apply hk'
      rw [Finset.mem_range, hk, Finsupp.degree_single]
      have := Nat.lt_pow_self (n := k) (by omega : 1 < Q)
      omega
  · apply Finset.sum_eq_zero
    intro m _
    rw [if_neg, mul_zero]
    intro h'; exact h ⟨m, h'⟩

omit [Fintype Fq] in
theorem Family.addVal_eq_valAt {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (ev1 : ℕ → (ℕ → C) → C → C) (c : Fin F.n → C)
    (hev : ∀ Q a i, ev Q a i = ev1 Q a (c i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) (i : Fin F.n) :
    F.addVal ev 𝔭 Q a i = valAt ev1 𝔭 Q a (F.arg c i) := by
  simp only [Family.addVal, valAt, Family.arg, hev, addSubst_X_eq_addX Q hQ]

/-- **W2-0a (S).** `Family.obs` is `obsAt` at the argument `ξ_i = c_i + X_i`. Route: unfold
`Family.addVal`, `addVal`; the formal part `addSubst Q a (X i) = addX Q a i` coefficientwise
(`coeff μ (X_i^{Q^m})` is `1` iff `μ = single i (Q^m)`), the constant part is `ev Q a i`. -/
theorem Family.obs_eq_obsAt {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (ev1 : ℕ → (ℕ → C) → C → C) (c : Fin F.n → C)
    (hev : ∀ Q a i, ev Q a i = ev1 Q a (c i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) (idx : ObsIdxAt (F.φ i) (F.l i)) :
    F.obs ev 𝔭 ⟨i, idx⟩ = obsAt ev1 𝔭 (F.φ i) (F.l i) (F.arg c i) idx := by
  rcases idx with _ | _ | ⟨a, j⟩ <;>
    simp only [Family.obs, obsAt, F.addVal_eq_valAt ev ev1 c hev 𝔭 _ (F.φ i).two_le_Q0G]

/-- **W2-0b (S).** `Family.funCol` is `funColAt` at `ξ_i = c_i + X_i`. Same route as W2-0a. -/
theorem Family.funCol_eq_funColAt {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (ev : ℕ → (ℕ → C) → Fin F.n → C) (ev1 : ℕ → (ℕ → C) → C → C)
    (c : Fin F.n → C) (hev : ∀ Q a i, ev Q a i = ev1 Q a (c i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) (aj : Fin (F.l i) × Fin (F.φ i).r) :
    F.funCol ev 𝔭 ⟨i, aj⟩ = funColAt ev1 𝔭 (F.φ i) (F.l i) (F.arg c i) aj := by
  obtain ⟨a, j⟩ := aj
  simp only [Family.funCol, funColAt, F.addVal_eq_valAt ev ev1 c hev 𝔭 _ (F.φ i).two_le_Q0G]

/-- **W2-0c (S).** At a constant argument `⟨x, 0⟩` the observations `obsAt` are the images of the
constant observations `obsConst` (used to compare `g`, defined in `K`, with observations in `L`).
Route: `addSubst Q a 0 = 0` (every `0 ^ (Q ^ m)` vanishes) and `arithEv1 = addConst`. -/
theorem obsAt_const {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (ψ : DrinfeldData Fq K) {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) (len : ℕ) (x : K)
    (idx : ObsIdxAt ψ len) :
    obsAt arithEv1 𝔭 ψ len ⟨x, 0, by simp⟩ idx =
      algebraMap (SS K n 𝔭) (LL K n 𝔭) (algebraMap K (SS K n 𝔭) (obsConst ψ len x idx)) := by
  have h0 : ∀ (a : ℕ → K), addSubst ψ.Q0 a (0 : MvPowerSeries (Fin n) K) = 0 := by
    intro a; funext μ
    simp only [addSubst]
    apply Finset.sum_eq_zero
    intro m _
    rw [zero_pow (pow_ne_zero _ (by have := ψ.two_le_Q0G; omega : ψ.Q0 ≠ 0)), map_zero, mul_zero]
  rcases idx with _ | _ | ⟨a, j⟩ <;>
    simp only [obsAt, valAt, obsConst, arithEv1, h0, map_zero, add_zero]

/-! #### Basic facts on endomorphism fields and the Tate hypothesis -/

-- `endDiffs_mul_kerExp`, `kSpanLattice`, `stabAlg`, `endField_finiteDimensional` and helpers
-- moved to `Drinfeld/PhaseCEnd.lean` (imported via `PhaseCPeriod.lean`).

section EndLattice2
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

theorem adjoin_le_stabAlg (V : Submodule (RatFunc Fq) K) [FiniteDimensional (RatFunc Fq) V]
    (hV : V ≠ ⊥) (S : Set K) (hS : ∀ x ∈ S, ∀ v ∈ V, x * v ∈ V) :
    ∀ x ∈ IntermediateField.adjoin (RatFunc Fq) S, ∀ v ∈ V, x * v ∈ V := by
  have hfin : FiniteDimensional (RatFunc Fq) (stabAlg V) :=
    Module.Finite.of_injective _ (stabAlgMul_injective hV)
  have hSst : S ⊆ stabAlg V := fun x hx => hS x hx
  have halg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    have : IsIntegral (RatFunc Fq) (⟨x, hSst hx⟩ : stabAlg V) := Algebra.IsIntegral.isIntegral _
    exact (this.map (stabAlg V).val).isAlgebraic
  intro x hx
  have hx' : x ∈ (IntermediateField.adjoin (RatFunc Fq) S).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx'
  exact Algebra.adjoin_le hSst hx'

/-- `kΛ` is a `k`-space of dimension `r` (for `s = 1`). -/
theorem kSpanLattice_finrank [KinfAlg Fq K] [IsAlgClosed K] (φ : DrinfeldData Fq K)
    (hs : φ.s = 1) :
    FiniteDimensional (RatFunc Fq) (kSpanLattice φ) ∧
      Module.finrank (RatFunc Fq) (kSpanLattice φ) = φ.r := by
  obtain ⟨ω, hind, hΛ⟩ := exists_basis_kerExp φ hs
  have hmem : ∀ i, ω i ∈ φ.kerExp := by
    intro i
    rw [hΛ]
    refine ⟨Pi.single i 1, ?_⟩
    simp [Pi.single_apply]
  have hV : kSpanLattice φ = Submodule.span (RatFunc Fq) (Set.range ω) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro u hu
      rw [hΛ] at hu
      obtain ⟨c, rfl⟩ := hu
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (hmem i)
  let _ : Algebra (Polynomial Fq) K :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
  have : IsScalarTower (Polynomial Fq) (RatFunc Fq) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hliA : LinearIndependent (Polynomial Fq) ω := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Algebra.smul_def] at hg
    have := hind g hg
    intro i; exact congrFun this i
  have hli : LinearIndependent (RatFunc Fq) ω :=
    (LinearIndependent.iff_fractionRing (R := Polynomial Fq) (K := RatFunc Fq)).1 hliA
  rw [hV]
  exact ⟨FiniteDimensional.span_of_finite _ (Set.finite_range ω),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩

end EndLattice2

set_option synthInstance.maxHeartbeats 200000 in
/-- **W2-2 (M).** `dim_{E_φ} P_φ = r / [E_φ : k]`, with `P_φ = k Λ_φ`
(`sec:norm`, after the definition of `E_φ`). Route: `Λ` is a free `A`-module of rank `r`
(`exists_basis_kerExp`); `kΛ` is a `k`-space of dimension `r` stable under `E`, hence an
`E`-space of dimension `r/[E:k]`; stable under `E` because `Λ` is stable under every
endomorphism differential (`eval_expVal`). -/
theorem endField_period_dim {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    Module.finrank (endField φ) (Submodule.span (endField φ) φ.kerExp) *
      Module.finrank (RatFunc Fq) (endField φ) = φ.r := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  obtain ⟨hfd, hr⟩ := kSpanLattice_finrank φ hs
  have hne : kSpanLattice φ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hr; exact φ.r_pos.ne hr
  have hstab := adjoin_le_stabAlg (kSpanLattice φ) hne (endDiffs φ)
    (fun x hx v hv => endDiffs_mul_kSpan hx hv)
  set M := Submodule.span (endField φ) φ.kerExp
  have hM : M.restrictScalars (RatFunc Fq) = kSpanLattice φ := by
    apply le_antisymm
    · intro v hv
      change v ∈ M at hv
      induction hv using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx => exact hstab a a.2 x hx
    · apply Submodule.span_le.2
      intro x hx
      exact Submodule.subset_span hx
  have : Module.Free (endField φ) M := Module.Free.of_divisionRing _ _
  have : Module.Free (RatFunc Fq) (endField φ) := Module.Free.of_divisionRing _ _
  rw [mul_comm, Module.finrank_mul_finrank]
  rw [← hr, ← hM]
  rfl

section GenericComp
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem two_le_card_G : 2 ≤ Fintype.card Fq := by
  have h := Fintype.one_lt_card (α := Fq)
  omega


theorem charP_ringChar_G : CharP C (ringChar Fq) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have : CharP (RatFunc Fq) (ringChar Fq) := inferInstance
  exact charP_of_injective_algebraMap
    (RingHom.injective (algebraMap (RatFunc Fq) C)) (ringChar Fq)

variable (Fq) in
theorem add_pow_card_pow_G (x y : C) (n : ℕ) :
    (x + y) ^ (Fintype.card Fq ^ n) =
      x ^ (Fintype.card Fq ^ n) + y ^ (Fintype.card Fq ^ n) := by
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  rw [hq, ← pow_mul]
  exact add_pow_char_pow x y (ringChar Fq) ((n' : ℕ) * n)

variable (Fq) in
theorem sum_pow_card_pow_G {ι : Type*} (s : Finset ι) (f : ι → C) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (Fintype.card Fq ^ n) = ∑ i ∈ s, (f i) ^ (Fintype.card Fq ^ n) := by
  induction s using Finset.induction_on with
  | empty =>
      have hq : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
      simp [zero_pow (pow_ne_zero n hq)]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_card_pow_G, ih, Finset.sum_insert ha]

theorem sum_range_triangle_G {M : ℕ} (f : ℕ → ℕ → C) :
    (∑ n ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (n + 1), f n i) =
      ∑ i ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M - i + 1), f (i + k) i := by
  induction M with
  | zero => simp
  | succ m ih =>
      calc
        (∑ n ∈ Finset.range (m + 1 + 1), ∑ i ∈ Finset.range (n + 1), f n i)
            = (∑ n ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1), f n i)
                + ∑ i ∈ Finset.range (m + 1 + 1), f (m + 1) i := by
              rw [Finset.sum_range_succ]
          _ = (∑ i ∈ Finset.range (m + 1),
                  ∑ k ∈ Finset.range (m - i + 1), f (i + k) i)
                + ∑ i ∈ Finset.range (m + 1 + 1), f (m + 1) i := by
              rw [ih]
          _ = ∑ i ∈ Finset.range (m + 1 + 1),
                ∑ k ∈ Finset.range (m + 1 - i + 1), f (i + k) i := by
              conv_rhs => rw [Finset.sum_range_succ]
              have hlast : m + 1 - (m + 1) + 1 = 1 := by omega
              rw [hlast, Finset.sum_range_one]
              have hsplit : ∀ i ∈ Finset.range (m + 1),
                  (∑ k ∈ Finset.range (m + 1 - i + 1), f (i + k) i) =
                    (∑ k ∈ Finset.range (m - i + 1), f (i + k) i) + f (m + 1) i := by
                intro i hi
                rw [Finset.mem_range] at hi
                have hrange : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
                rw [hrange, Finset.sum_range_succ]
                congr 1
                have hidx : i + (m - i + 1) = m + 1 := by omega
                rw [hidx]
              rw [Finset.sum_congr rfl hsplit]
              rw [Finset.sum_add_distrib]
              have hC : (∑ i ∈ Finset.range (m + 1 + 1), f (m + 1) i) =
                  (∑ i ∈ Finset.range (m + 1), f (m + 1) i) + f (m + 1) (m + 1) := by
                rw [Finset.sum_range_succ]
              rw [hC]
              ring


variable (Fq) in
theorem addCompG_assoc (a b c : ℕ → C) :
    addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) a b) c =
      addCompG (Fintype.card Fq) a (addCompG (Fintype.card Fq) b c) := by
  funext n
  unfold addCompG
  have hL : (∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1), a j * b (i - j) ^ (Fintype.card Fq ^ j)) *
          c (n - i) ^ (Fintype.card Fq ^ i)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        a j * b (i - j) ^ (Fintype.card Fq ^ j) * c (n - i) ^ (Fintype.card Fq ^ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [hL]
  have hR : (∑ j ∈ Finset.range (n + 1),
        a j * (∑ k ∈ Finset.range (n - j + 1),
          b k * c (n - j - k) ^ (Fintype.card Fq ^ k)) ^ (Fintype.card Fq ^ j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1),
        a j * b k ^ (Fintype.card Fq ^ j) * c (n - j - k) ^
          (Fintype.card Fq ^ (j + k)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_pow_card_pow_G Fq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm k j]
    ring
  rw [hR]
  refine (sum_range_triangle_G (M := n)
    (f := fun i j => a j * b (i - j) ^ (Fintype.card Fq ^ j) *
      c (n - i) ^ (Fintype.card Fq ^ i))).trans ?_
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hj hk
  have h1 : j + k - j = k := by omega
  have h2 : n - (j + k) = n - j - k := by omega
  rw [h1, h2]

variable (Fq) in
theorem addCompG_support_le {c d : ℕ → C} {A B : ℕ}
    (hc : ∀ i, A < i → c i = 0) (hd : ∀ j, B < j → d j = 0) {n : ℕ} (hn : A + B < n) :
    addCompG (Fintype.card Fq) c d n = 0 := by
  unfold addCompG
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hle : i ≤ A
  · have hgt : B < n - i := by omega
    have hpow : Fintype.card Fq ^ i ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
    simp [hd (n - i) hgt, hpow]
  · simp [hc i (by omega)]

variable (Fq) in
theorem addCompG_coeff_top {c d : ℕ → C} {A B : ℕ}
    (hc : ∀ i, A < i → c i = 0) (hd : ∀ j, B < j → d j = 0) :
    addCompG (Fintype.card Fq) c d (A + B) = c A * d B ^ (Fintype.card Fq ^ A) := by
  unfold addCompG
  rw [Finset.sum_eq_single A]
  · rw [Nat.add_sub_cancel_left]
  · intro i hi hne
    have hi_le : i ≤ A + B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlt : i < A
    · have hgt : B < A + B - i := by omega
      have hpow : Fintype.card Fq ^ i ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
      simp [hd (A + B - i) hgt, hpow]
    · simp [hc i (by omega)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- A nonzero finitely supported sequence has a top nonzero coefficient. -/
theorem exists_top_coeff {b : ℕ → C} (hb : ∃ N, ∀ i, N < i → b i = 0) (hne : b ≠ 0) :
    ∃ A, b A ≠ 0 ∧ ∀ i, A < i → b i = 0 := by
  let A := Nat.find hb
  refine ⟨A, ?_, Nat.find_spec hb⟩
  intro hA
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · apply hne; funext i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; rw [← h0]; exact hA
    · exact Nat.find_spec hb i (by omega)
  · have := Nat.find_min hb (m := A - 1) (by omega)
    apply this
    intro i hi
    rcases Nat.lt_or_ge A i with h | h
    · exact Nat.find_spec hb i h
    · have : i = A := by omega
      rw [this]; exact hA

end GenericComp

section AddPoly
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem IsMorphG.coeff_zero_ne_zero {φ ψ : DrinfeldData Fq C} {b : ℕ → C}
    (h : IsMorphG φ ψ b) (hb : b ≠ 0) : b 0 ≠ 0 := by
  classical
  intro hb0
  have hex : ∃ i, b i ≠ 0 := by
    by_contra hx
    push Not at hx
    exact hb (funext hx)
  let m := Nat.find hex
  have hbm : b m ≠ 0 := Nat.find_spec hex
  have hmpos : 1 ≤ m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    exact hbm (by rw [hm0]; exact hb0)
  have hmin : ∀ i < m, b i = 0 := by
    intro i hi
    by_contra hbi
    have := Nat.find_min' hex hbi
    omega
  have hq1 : 1 < Fintype.card Fq := by
    have : Nontrivial Fq := inferInstance
    exact Fintype.one_lt_card
  have heq := congrFun h.2.2.2 m
  have hL : addCompG (Fintype.card Fq) b φ.phiCoeffsG m =
      b m * (theta Fq C) ^ (Fintype.card Fq ^ m) := by
    rw [addCompG, Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range m, b i * φ.phiCoeffsG (m - i) ^ (Fintype.card Fq ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < m := Finset.mem_range.mp hi
      simp [hmin i hi']
    rw [hzero, zero_add]
    simp [DrinfeldData.phiCoeffsG]
  have hR : addCompG (Fintype.card Fq) ψ.phiCoeffsG b m =
      theta Fq C * b m := by
    rw [addCompG, Finset.sum_range_succ']
    have hzero : ∑ x ∈ Finset.range m,
        ψ.phiCoeffsG (x + 1) * b (m - (x + 1)) ^ (Fintype.card Fq ^ (x + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x < m := Finset.mem_range.mp hx
      have hlt : m - (x + 1) < m := by omega
      simp [hmin _ hlt]
    rw [hzero, zero_add]
    simp [DrinfeldData.phiCoeffsG]
  have hrel : b m * (theta Fq C) ^ (Fintype.card Fq ^ m) = theta Fq C * b m := by
    rw [← hL, ← hR]
    exact heq
  have htheta_eq : (theta Fq C) ^ (Fintype.card Fq ^ m) = theta Fq C := by
    have h1 : b m * ((theta Fq C) ^ (Fintype.card Fq ^ m) - theta Fq C) = 0 := by
      rw [mul_sub, hrel, mul_comm (theta Fq C) (b m)]
      exact sub_self _
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hbm)
  -- this contradicts the transcendence of theta over Fq
  let N := Fintype.card Fq ^ m
  have hN2 : 1 < N := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    dsimp [N]
    rw [hk, pow_succ]
    have hqpos : 0 < Fintype.card Fq := by omega
    have hqk : 1 ≤ Fintype.card Fq ^ k := pow_pos hqpos k
    have h1 : Fintype.card Fq ≤ Fintype.card Fq ^ k * Fintype.card Fq := by
      simpa using Nat.mul_le_mul_right (Fintype.card Fq) hqk
    exact lt_of_lt_of_le hq1 h1
  let P : Polynomial Fq := Polynomial.X ^ N - Polynomial.X
  have hPne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hN2
  let fpoly : Polynomial Fq →+* C :=
    (algebraMap (RatFunc Fq) C).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
  have hmaps : fpoly P = 0 := by
    have hP' : algebraMap (Polynomial Fq) (RatFunc Fq) P =
        RatFunc.X ^ N - RatFunc.X := by
      simp [P, map_pow, map_sub]
    simp only [fpoly, RingHom.comp_apply, hP', map_sub, map_pow]
    change (algebraMap (RatFunc Fq) C RatFunc.X) ^ N -
      algebraMap (RatFunc Fq) C RatFunc.X = 0
    rw [show algebraMap (RatFunc Fq) C RatFunc.X = theta Fq C from rfl, htheta_eq, sub_self]
  have hinj : Function.Injective fpoly := by
    have h1 : Function.Injective (algebraMap (RatFunc Fq) C) :=
      RingHom.injective (algebraMap (RatFunc Fq) C)
    have h2 : Function.Injective (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
      RatFunc.algebraMap_injective (K := Fq)
    exact h1.comp h2
  exact hPne (hinj (by rw [hmaps, map_zero]))

variable (Fq) in
/-- Value at `x` of the additive polynomial `∑_{i ≤ N} b_i Z^{q^i}`. -/
def evA (N : ℕ) (b : ℕ → C) (x : C) : C :=
  ∑ i ∈ Finset.range (N + 1), b i * x ^ (Fintype.card Fq ^ i)

theorem evA_eq_of_le {b : ℕ → C} {A N : ℕ} (hb : ∀ i, A < i → b i = 0) (hAN : A ≤ N) (x : C) :
    evA Fq N b x = evA Fq A b x := by
  unfold evA
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_).symm
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [hb i (by omega), zero_mul]

theorem evA_add_x (N : ℕ) (b : ℕ → C) (x y : C) :
    evA Fq N b (x + y) = evA Fq N b x + evA Fq N b y := by
  unfold evA
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_card_pow_G Fq, mul_add]

theorem evA_zero_x (N : ℕ) (b : ℕ → C) : evA Fq N b 0 = 0 := by
  unfold evA
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

theorem evA_sub (N : ℕ) (b c : ℕ → C) (x : C) :
    evA Fq N (b - c) x = evA Fq N b x - evA Fq N c x := by
  unfold evA
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, sub_mul]

theorem evA_comp {b c : ℕ → C} {A B : ℕ} (hb : ∀ i, A < i → b i = 0)
    (hc : ∀ j, B < j → c j = 0) (x : C) :
    evA Fq (A + B) (addCompG (Fintype.card Fq) b c) x = evA Fq A b (evA Fq B c x) := by
  set q := Fintype.card Fq
  let G : ℕ → ℕ → C := fun i k => b i * c k ^ (q ^ i) * x ^ (q ^ (i + k))
  have hR : evA Fq A b (evA Fq B c x) =
      ∑ i ∈ Finset.range (A + 1), ∑ k ∈ Finset.range (B + 1), G i k := by
    unfold evA
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_pow_card_pow_G Fq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G]
    rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_comm k i]
    ring
  have hL : evA Fq (A + B) (addCompG q b c) x =
      ∑ i ∈ Finset.range (A + B + 1), ∑ k ∈ Finset.range (A + B - i + 1), G i k := by
    unfold evA addCompG
    simp_rw [Finset.sum_mul]
    rw [sum_range_triangle_G (M := A + B)
      (f := fun n i => b i * c (n - i) ^ (q ^ i) * x ^ (q ^ n))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [G, Nat.add_sub_cancel_left]
  have hq : q ≠ 0 := Fintype.card_ne_zero
  rw [hL, hR]
  have h1 : ∀ i ∈ Finset.range (A + 1),
      ∑ k ∈ Finset.range (B + 1), G i k = ∑ k ∈ Finset.range (A + B - i + 1), G i k := by
    intro i hi
    rw [Finset.mem_range] at hi
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    simp only [G, hc k (by omega), zero_pow (pow_ne_zero _ hq), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h1]
  symm
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega : A + 1 ≤ A + B + 1)) ?_)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [G, hb i (by omega), zero_mul]

theorem addCompG_sub_left (b b' c : ℕ → C) :
    addCompG (Fintype.card Fq) (b - b') c =
      addCompG (Fintype.card Fq) b c - addCompG (Fintype.card Fq) b' c := by
  funext n
  simp only [addCompG, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem addCompG_add_left (b b' c : ℕ → C) :
    addCompG (Fintype.card Fq) (b + b') c =
      addCompG (Fintype.card Fq) b c + addCompG (Fintype.card Fq) b' c := by
  funext n
  simp only [addCompG, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem addCompG_zero_left (c : ℕ → C) : addCompG (Fintype.card Fq) (0 : ℕ → C) c = 0 := by
  funext n; simp [addCompG]

theorem addCompG_sub_right (c b b' : ℕ → C) :
    addCompG (Fintype.card Fq) c (b - b') =
      addCompG (Fintype.card Fq) c b - addCompG (Fintype.card Fq) c b' := by
  funext n
  simp only [addCompG, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := add_pow_card_pow_G Fq (b (n - i) - b' (n - i)) (b' (n - i)) i
  rw [sub_add_cancel] at h
  rw [← mul_sub, eq_sub_of_add_eq h.symm]

theorem phiCoeffsG_support (φ : DrinfeldData Fq C) : ∀ i, φ.r < i → φ.phiCoeffsG i = 0 := by
  intro i hi
  have : i ≠ 0 := by have := φ.r_pos; omega
  simp only [DrinfeldData.phiCoeffsG, if_neg this]
  exact φ.κ_supp i (Or.inr hi)

theorem phiCoeffsG_top (φ : DrinfeldData Fq C) : φ.phiCoeffsG φ.r ≠ 0 := by
  have : φ.r ≠ 0 := φ.r_pos.ne'
  simp only [DrinfeldData.phiCoeffsG, if_neg this]
  exact φ.κ_top

theorem addCompPowG_support_top (D : ℕ → C) {d : ℕ} (hD : ∀ i, d < i → D i = 0) (hDt : D d ≠ 0)
    (j : ℕ) : (∀ i, d * j < i → addCompPowG (Fintype.card Fq) D j i = 0) ∧
      addCompPowG (Fintype.card Fq) D j (d * j) ≠ 0 := by
  induction j with
  | zero =>
    refine ⟨fun i hi => ?_, ?_⟩
    · simp [addCompPowG, addIdG]; omega
    · simp [addCompPowG, addIdG]
  | succ j ih =>
    have hdj : d * (j + 1) = d + d * j := by ring
    refine ⟨fun i hi => ?_, ?_⟩
    · exact addCompG_support_le Fq hD ih.1 (by omega)
    · simp only [addCompPowG]
      rw [hdj, addCompG_coeff_top Fq hD ih.1]
      exact mul_ne_zero hDt (pow_ne_zero _ ih.2)

theorem evA_addCompPowG (D : ℕ → C) {d : ℕ} (hD : ∀ i, d < i → D i = 0) (j : ℕ) (x : C) :
    evA Fq (d * j) (addCompPowG (Fintype.card Fq) D j) x = (evA Fq d D)^[j] x := by
  have hD1 : ∀ j, ∀ i, d * j < i → addCompPowG (Fintype.card Fq) D j i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; simp [addCompPowG, addIdG]; omega
    | succ j ih =>
      intro i hi
      exact addCompG_support_le Fq hD ih (by rw [Nat.mul_succ] at hi; omega)
  induction j generalizing x with
  | zero => simp [evA, addCompPowG, addIdG]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [addCompPowG]
    rw [show d * (j + 1) = d + d * j by ring, evA_comp hD (hD1 j)]

theorem addCompPowG_comm (D : ℕ → C) (j : ℕ) :
    addCompG (Fintype.card Fq) (addCompPowG (Fintype.card Fq) D j) D =
      addCompG (Fintype.card Fq) D (addCompPowG (Fintype.card Fq) D j) := by
  induction j with
  | zero =>
    funext n
    simp only [addCompPowG, addCompG, addIdG]
    rw [Finset.sum_eq_single 0 (by intro i _ hi; simp [hi]) (by simp)]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hin
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
    · simp
  | succ j ih =>
    simp only [addCompPowG]
    rw [addCompG_assoc Fq, ih]


variable (Fq) in
/-- The polynomial `∑_{i ≤ N} b_i X^{q^i}`. -/
def polA (N : ℕ) (b : ℕ → C) : Polynomial C :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (Fintype.card Fq ^ i) (b i)

theorem polA_eval (N : ℕ) (b : ℕ → C) (x : C) : (polA Fq N b).eval x = evA Fq N b x := by
  simp [polA, evA, Polynomial.eval_finsetSum]

theorem polA_coeff (N : ℕ) (b : ℕ → C) {i : ℕ} (hi : i ≤ N) :
    (polA Fq N b).coeff (Fintype.card Fq ^ i) = b i := by
  have hinj : Function.Injective (fun k : ℕ => Fintype.card Fq ^ k) :=
    Nat.pow_right_injective (two_le_card_G (Fq := Fq))
  simp only [polA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [if_neg]
    exact fun h => hj (hinj h)
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem polA_natDegree_le (N : ℕ) (b : ℕ → C) :
    (polA Fq N b).natDegree ≤ Fintype.card Fq ^ N := by
  unfold polA
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  exact Nat.pow_le_pow_right Fintype.card_pos (by rw [Finset.mem_range] at hi; omega)

theorem polA_derivative (N : ℕ) (b : ℕ → C) :
    Polynomial.derivative (polA Fq N b) = Polynomial.C (b 0) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have hcast : ∀ i, ((Fintype.card Fq ^ (i + 1) : ℕ) : C) = 0 := by
    intro i
    rw [CharP.cast_eq_zero_iff C (ringChar Fq), hq]
    exact dvd_pow (dvd_pow_self _ n'.ne_zero) (Nat.succ_ne_zero i)
  unfold polA
  rw [Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_monomial]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i _
    rw [hcast i, mul_zero, Polynomial.monomial_zero_right]

theorem evA_vanish_imp_zero [IsAlgClosed C] {P h : ℕ → C} {A : ℕ}
    (hPs : ∀ i, A < i → P i = 0) (hPA : P A ≠ 0) (hP0 : P 0 ≠ 0) (hA : 1 ≤ A)
    (hvan : ∀ x, evA Fq A P x = 0 → evA Fq (A - 1) h x = 0) : ∀ i ≤ A - 1, h i = 0 := by
  set p := polA Fq A P
  have hpc : p.coeff (Fintype.card Fq ^ A) ≠ 0 := by rw [polA_coeff A P le_rfl]; exact hPA
  have hp0 : p ≠ 0 := fun h => hpc (by rw [h, Polynomial.coeff_zero])
  have hdeg : p.natDegree = Fintype.card Fq ^ A :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polA_natDegree_le A P) hpc
  have hsep : p.Separable := by
    rw [Polynomial.separable_def, polA_derivative]
    refine ⟨0, Polynomial.C (P 0)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hP0, Polynomial.C_1]
  have hcard : p.roots.toFinset.card = Fintype.card Fq ^ A := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  set p' := polA Fq (A - 1) h
  have hp'0 : p' = 0 := by
    by_contra hne
    have hsub : p.roots.toFinset ⊆ p'.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, polA_eval] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, polA_eval]
      exact hvan x hx
    have h1 := Finset.card_le_card hsub
    have h2 := Multiset.toFinset_card_le p'.roots
    have h3 := Polynomial.card_roots' p'
    have h4 : p'.natDegree ≤ Fintype.card Fq ^ (A - 1) := polA_natDegree_le (Fq := Fq) (A - 1) h
    have h5 : Fintype.card Fq ^ (A - 1) < Fintype.card Fq ^ A :=
      Nat.pow_lt_pow_right (two_le_card_G (Fq := Fq)) (by omega)
    omega
  intro i hi
  rw [← polA_coeff (Fq := Fq) (A - 1) h hi]
  show p'.coeff _ = 0
  rw [hp'0, Polynomial.coeff_zero]

/-- Right division of additive polynomials by `P` (top coefficient at `A`). -/
theorem addCompG_right_div {P : ℕ → C} {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (hPA : P A ≠ 0) :
    ∀ (M : ℕ) (f : ℕ → C), (∀ i, M ≤ i → f i = 0) → ∃ g : ℕ → C,
      (∃ N, ∀ i, N < i → g i = 0) ∧ ∀ n, A ≤ n → (f - addCompG (Fintype.card Fq) g P) n = 0 := by
  intro M
  induction M with
  | zero =>
    intro f hf
    exact ⟨0, ⟨0, fun _ _ => rfl⟩, fun n _ => by
      simp [addCompG_zero_left, hf n (Nat.zero_le _)]⟩
  | succ M ih =>
    intro f hf
    by_cases hMA : M < A
    · exact ⟨0, ⟨0, fun _ _ => rfl⟩, fun n hn => by
        simp [addCompG_zero_left, hf n (by omega)]⟩
    push Not at hMA
    set c := f M / P A ^ (Fintype.card Fq ^ (M - A))
    set g1 : ℕ → C := fun i => if i = M - A then c else 0
    have hg1s : ∀ i, M - A < i → g1 i = 0 := fun i hi => by simp [g1]; omega
    have htop : addCompG (Fintype.card Fq) g1 P M = f M := by
      have := addCompG_coeff_top Fq hg1s hPs
      rw [show M - A + A = M by omega] at this
      rw [this]
      simp only [g1, if_pos rfl, c]
      field_simp
    set f' := f - addCompG (Fintype.card Fq) g1 P
    have hf' : ∀ i, M ≤ i → f' i = 0 := by
      intro i hi
      simp only [f', Pi.sub_apply]
      rcases hi.lt_or_eq with h | h
      · rw [hf i (by omega), addCompG_support_le Fq hg1s hPs (by omega), sub_zero]
      · rw [← h, htop, sub_self]
    obtain ⟨g', ⟨N', hN'⟩, hg'⟩ := ih f' hf'
    refine ⟨g1 + g', ⟨M - A + N', fun i hi => ?_⟩, fun n hn => ?_⟩
    · simp only [Pi.add_apply, hg1s i (by omega), hN' i (by omega), add_zero]
    · have := hg' n hn
      simp only [f', Pi.sub_apply, addCompG_add_left, Pi.add_apply] at this ⊢
      rw [← this]; ring

end AddPoly

/-- Reverse isogeny with explicit composite: `Q ∘ P = φ_{T^j} - φ_{T^i}` for some `i < j`. -/
theorem exists_reverse_isogeny_phi {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0) :
    ∃ (Q : ℕ → C) (i j : ℕ), i < j ∧ IsMorphG ψ φ Q ∧ Q ≠ 0 ∧
      addCompG (Fintype.card Fq) Q P = addCompPowG (Fintype.card Fq) φ.phiCoeffsG j -
        addCompPowG (Fintype.card Fq) φ.phiCoeffsG i := by
  have hP0 : P 0 ≠ 0 := IsMorphG.coeff_zero_ne_zero hP hne
  obtain ⟨hφs, hψs, ⟨NP, hNP⟩, hPc⟩ := hP
  obtain ⟨A, hPA, hPs⟩ := exists_top_coeff ⟨NP, hNP⟩ hne
  set φc := φ.phiCoeffsG
  set ψc := ψ.phiCoeffsG
  have hφcs := phiCoeffsG_support φ
  have hψcs := phiCoeffsG_support ψ
  set r := φ.r
  set p := polA Fq A P
  have hpc : p.coeff (Fintype.card Fq ^ A) ≠ 0 := by rw [polA_coeff A P le_rfl]; exact hPA
  have hp0 : p ≠ 0 := fun h => hpc (by rw [h, Polynomial.coeff_zero])
  set S := p.roots.toFinset
  have hmemS : ∀ x, x ∈ S ↔ evA Fq A P x = 0 := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, polA_eval]
  -- composite evaluation identities
  have hPφ : ∀ x, evA Fq A P (evA Fq r φc x) = evA Fq ψ.r ψc (evA Fq A P x) := by
    intro x
    rw [← evA_comp hPs hφcs, ← evA_comp hψcs hPs,
      ← evA_eq_of_le (N := A + r + ψ.r) (fun n hn => addCompG_support_le Fq hPs hφcs hn)
        (by omega),
      ← evA_eq_of_le (N := A + r + ψ.r) (fun n hn => addCompG_support_le Fq hψcs hPs hn)
        (by omega), hPc]
  have hstab : ∀ x ∈ S, evA Fq r φc x ∈ S := by
    intro x hx
    rw [hmemS] at hx ⊢
    rw [hPφ, hx, evA_zero_x]
  let F : S → S := fun x => ⟨evA Fq r φc x, hstab x x.2⟩
  have hiter : ∀ (n : ℕ) (x : S), ((F^[n] x : S) : C) = (evA Fq r φc)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨i0, j0, hij, hFij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F^[n])
  obtain ⟨i, j, hlt, hF⟩ : ∃ i j, i < j ∧ F^[i] = F^[j] := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨_, _, h, hFij⟩
    · exact ⟨_, _, h, hFij.symm⟩
  have hφtop := phiCoeffsG_top φ
  have hsj := addCompPowG_support_top (Fq := Fq) φc hφcs hφtop j
  have hsi := addCompPowG_support_top (Fq := Fq) φc hφcs hφtop i
  have hrij : r * i < r * j := Nat.mul_lt_mul_of_pos_left hlt φ.r_pos
  set R := addCompPowG (Fintype.card Fq) φc j - addCompPowG (Fintype.card Fq) φc i with hRdef
  have hRs : ∀ n, r * j < n → R n = 0 := by
    intro n hn
    simp only [R, Pi.sub_apply, hsj.1 n hn, hsi.1 n (by omega), sub_zero]
  have hRne : R ≠ 0 := by
    intro h
    have := congrFun h (r * j)
    simp only [R, Pi.sub_apply, Pi.zero_apply, hsi.1 _ hrij, sub_zero] at this
    exact hsj.2 this
  have hRvan : ∀ x ∈ S, evA Fq (r * j) R x = 0 := by
    intro x hx
    rw [evA_sub, evA_addCompPowG φc hφcs j,
      evA_eq_of_le hsi.1 hrij.le, evA_addCompPowG φc hφcs i]
    have := congrArg (fun f => ((f ⟨x, hx⟩ : S) : C)) hF
    simp only [hiter] at this
    rw [this, sub_self]
  have hRcomm : addCompG (Fintype.card Fq) R φc = addCompG (Fintype.card Fq) φc R := by
    rw [hRdef, addCompG_sub_left, addCompG_sub_right, addCompPowG_comm (Fq := Fq), addCompPowG_comm (Fq := Fq)]
  -- division
  obtain ⟨Q, ⟨NQ, hNQ⟩, hdiv⟩ := addCompG_right_div (Fq := Fq) hPs hPA (r * j + 1) R
    (fun n hn => hRs n (by omega))
  have hQPs : ∀ n, NQ + A < n → addCompG (Fintype.card Fq) Q P n = 0 :=
    fun n hn => addCompG_support_le Fq hNQ hPs hn
  have hRQ : R = addCompG (Fintype.card Fq) Q P := by
    rcases Nat.eq_zero_or_pos A with hA0 | hApos
    · funext n
      exact sub_eq_zero.1 (hdiv n (by omega))
    · have hvan : ∀ x, evA Fq A P x = 0 →
          evA Fq (A - 1) (R - addCompG (Fintype.card Fq) Q P) x = 0 := by
        intro x hx
        have hsupp : ∀ n, A - 1 < n → (R - addCompG (Fintype.card Fq) Q P) n = 0 :=
          fun n hn => hdiv n (by omega)
        rw [← evA_eq_of_le (N := r * j + NQ + A) hsupp (by omega), evA_sub,
          evA_eq_of_le hRs (by omega), evA_eq_of_le hQPs (by omega), evA_comp hNQ hPs, hx,
          evA_zero_x, hRvan x ((hmemS x).2 hx), sub_zero]
      have hz := evA_vanish_imp_zero (Fq := Fq) hPs hPA hP0 hApos hvan
      funext n
      apply sub_eq_zero.1
      rcases Nat.lt_or_ge n A with hn | hn
      · exact hz n (by omega)
      · exact hdiv n hn
  have hQne : Q ≠ 0 := by
    rintro rfl
    rw [addCompG_zero_left] at hRQ
    exact hRne hRQ
  refine ⟨Q, i, j, hlt, ⟨hψs, hφs, ⟨NQ, hNQ⟩, ?_⟩, hQne, hRQ.symm⟩
  set X := addCompG (Fintype.card Fq) Q ψc - addCompG (Fintype.card Fq) φc Q
  have hXP : addCompG (Fintype.card Fq) X P = 0 := by
    rw [addCompG_sub_left, addCompG_assoc Fq, addCompG_assoc Fq, ← hPc, ← addCompG_assoc Fq,
      ← hRQ, hRcomm, sub_self]
  have hXs : ∃ N, ∀ n, N < n → X n = 0 := ⟨NQ + ψ.r + r, fun n hn => by
    have h1 : addCompG (Fintype.card Fq) Q ψc n = 0 :=
      addCompG_support_le Fq hNQ hψcs (by omega : NQ + ψ.r < n)
    have h2 : addCompG (Fintype.card Fq) φc Q n = 0 :=
      addCompG_support_le Fq hφcs hNQ (by omega : r + NQ < n)
    simp only [X, Pi.sub_apply, h1, h2, sub_zero]⟩
  by_contra hX
  have hXne : X ≠ 0 := fun h => hX (sub_eq_zero.1 h)
  obtain ⟨B, hXB, hXBs⟩ := exists_top_coeff hXs hXne
  have := addCompG_coeff_top Fq hXBs hPs
  rw [hXP] at this
  exact mul_ne_zero hXB (pow_ne_zero _ hPA) this.symm

/-- **W2-3 (M).** Reverse isogenies: a nonzero morphism `φ → ψ` has a nonzero morphism `ψ → φ`
(whose composite is multiplication by a nonzero `a ∈ A`). Route: the kernel of `P` is a finite
`φ_T`-stable `𝔽_q`-space, killed by some `a ∈ A`; `φ_a` factors through `P` (Euclidean division of
additive polynomials, `IsAlgClosed`). -/
theorem exists_reverse_isogeny {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0) :
    ∃ Q : ℕ → C, IsMorphG ψ φ Q ∧ Q ≠ 0 := by
  obtain ⟨Q, -, -, -, hQ, hQne, -⟩ := exists_reverse_isogeny_phi hP hne
  exact ⟨Q, hQ, hQne⟩


/-- **W2-4 (S).** Composites of nonzero morphisms are nonzero (top coefficients multiply). -/
theorem isMorphG_comp {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {φ ψ χ : DrinfeldData Fq C} {P Q : ℕ → C} (hP : IsMorphG φ ψ P) (hQ : IsMorphG ψ χ Q)
    (hPne : P ≠ 0) (hQne : Q ≠ 0) :
    IsMorphG φ χ (addCompG (Fintype.card Fq) Q P) ∧ addCompG (Fintype.card Fq) Q P ≠ 0 := by
  obtain ⟨hφ, -, ⟨NP, hNP⟩, hPc⟩ := hP
  obtain ⟨-, hχ, ⟨NQ, hNQ⟩, hQc⟩ := hQ
  obtain ⟨A, hA, hAs⟩ := exists_top_coeff ⟨NP, hNP⟩ hPne
  obtain ⟨B, hB, hBs⟩ := exists_top_coeff ⟨NQ, hNQ⟩ hQne
  refine ⟨⟨hφ, hχ, ⟨B + A, fun n hn => addCompG_support_le Fq hBs hAs hn⟩, ?_⟩, ?_⟩
  · rw [addCompG_assoc, hPc, ← addCompG_assoc, hQc, addCompG_assoc]
  · intro h
    have := addCompG_coeff_top Fq hBs hAs
    rw [h] at this
    exact (mul_ne_zero hB (pow_ne_zero _ hA)) this.symm

/-- **`H_Tate` consequence (S).** A nonzero equivariant map between Tate modules comes from a
nonzero morphism over `K₀`, i.e. an isogeny (the form used in Lemma `twistsep`). -/
theorem H_Tate.nonzero_morphism (hT : H_Tate.{w} Fq) (K₀ : Type w) [Field K₀]
    [Algebra (RatFunc Fq) K₀] (hfg : (⊤ : IntermediateField (RatFunc Fq) K₀).FG)
    (φ ψ : DrinfeldData Fq K₀) (hφ : φ.s = 1) (hψ : ψ.s = 1)
    (f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀))
    (hmaps : Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ))
    (hadd : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
      f (x + y) = f x + f y)
    (hFq : ∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      f (towerConst _ c x) = towerConst _ c (f x))
    (hT' : ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
      f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG x) =
        mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (f x))
    (hGal : ∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
      ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b))
    (hne : ∃ x ∈ TateTower (AlgebraicClosure K₀) φ, f x ≠ 0) :
    ∃ e : ℕ → K₀, IsMorphG φ ψ e ∧ e ≠ 0 := by
  obtain ⟨k, e, α, he, hf⟩ := hT K₀ hfg φ ψ hφ hψ f hmaps hadd hFq hT' hGal
  by_contra hcon
  push Not at hcon
  have hzero : ∀ i, e i = 0 := fun i => hcon (e i) (he i)
  obtain ⟨x, hx, hfx⟩ := hne
  apply hfx
  rw [hf x hx]
  have hev0 : ∀ z : AlgebraicClosure K₀, evalAdd (Fintype.card Fq) (0 : ℕ → K₀) z = 0 := by
    intro z; simp [evalAdd]
  have hevz : ∀ (a : ℕ → K₀), evalAdd (Fintype.card Fq) a (0 : AlgebraicClosure K₀) = 0 := by
    intro a
    have hq : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
    simp [evalAdd, zero_pow (pow_ne_zero _ hq)]
  have hit : ∀ j, (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] 0
      = 0 := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hevz]
  apply Finset.sum_eq_zero
  intro i _
  funext b
  simp [actPS, mapPoly, hzero i, hev0, hit]

/-! #### Lemma `isog` (`sec:norm`, "Comparison of columns") -/

section GenericExp
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem addCompG_assoc' (a b c : ℕ → C) (n : ℕ) :
    addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) a b) c n =
      addCompG (Fintype.card Fq) a (addCompG (Fintype.card Fq) b c) n := by
  rw [addCompG_assoc Fq]

theorem theta_pow_sub_theta_ne_zero_G {m : ℕ} (hm : 1 < m) :
    theta Fq C ^ m - theta Fq C ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (RatFunc Fq) C) :=
    RingHom.injective (algebraMap (RatFunc Fq) C)
  have hzero : algebraMap (RatFunc Fq) C (RatFunc.X ^ m - RatFunc.X) = 0 := by
    have h1 : algebraMap (RatFunc Fq) C (RatFunc.X ^ m - RatFunc.X) =
        theta Fq C ^ m - theta Fq C := by
      rw [map_sub, map_pow]
      rfl
    rw [h1, h]
  have hpoly : (Polynomial.X ^ m - Polynomial.X : Polynomial Fq) = 0 := by
    refine RatFunc.algebraMap_injective Fq ?_
    apply hinj
    rw [map_zero]
    simpa [map_sub, map_pow, RatFunc.algebraMap_X] using hzero
  exact Polynomial.X_pow_sub_X_ne_zero hm hpoly


theorem addCompG_phiCoeffsG_apply (φ : DrinfeldData Fq C) (hs : φ.s = 1) (c : ℕ → C)
    (N : ℕ) :
    addCompG (Fintype.card Fq) φ.phiCoeffsG c N =
      theta Fq C * c N +
        ∑ j ∈ Finset.range (min N φ.r),
          φ.κ (j + 1) * c (N - 1 - j) ^ (Fintype.card Fq ^ (j + 1)) := by
  classical
  unfold addCompG
  rw [Finset.sum_range_succ']
  have h0 : φ.phiCoeffsG 0 * c (N - 0) ^ (Fintype.card Fq ^ 0) =
      theta Fq C * c N := by
    simp [DrinfeldData.phiCoeffsG]
  rw [h0, add_comm]
  congr 1
  have hsub : Finset.range (min N φ.r) ⊆ Finset.range N :=
    Finset.range_subset_range.mpr (min_le_left _ _)
  refine (Finset.sum_subset hsub ?_).symm.trans ?_
  · intro i hiN hiMin
    rw [Finset.mem_range] at hiN hiMin
    have hsupp : φ.κ (i + 1) = 0 := φ.κ_supp (i + 1) (Or.inr (by omega))
    have hne : i + 1 ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, if_neg hne]
    rw [hsupp, zero_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hmem := Finset.mem_range.mp hi
    have hne : i + 1 ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, if_neg hne]
    have hidx : N - (i + 1) = N - 1 - i := by omega
    rw [hidx]


theorem phiCoeffsG_expCoeff_functional (φ : DrinfeldData Fq C) (hs : φ.s = 1) :
    addCompG (Fintype.card Fq) φ.phiCoeffsG φ.expCoeff =
      fun N => φ.expCoeff N * theta Fq C ^ (Fintype.card Fq ^ N) := by
  funext N
  have hQ0 : φ.Q0 = Fintype.card Fq := by
    rw [DrinfeldData.Q0, hs, pow_one]
  rw [addCompG_phiCoeffsG_apply φ hs φ.expCoeff N]
  rcases N with _ | m
  · simp [DrinfeldData.expCoeff]
  · have hden : theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C ≠ 0 := by
      apply theta_pow_sub_theta_ne_zero_G (Fq := Fq) (C := C)
      have hcard : 2 ≤ Fintype.card Fq := two_le_card_G
      calc 1 < 2 := by norm_num
        _ ≤ Fintype.card Fq := hcard
        _ = Fintype.card Fq ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card Fq ^ (m + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    have hrec : (theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C) *
        φ.expCoeff (m + 1) =
        ∑ j ∈ Finset.range (min (m + 1) φ.r),
          φ.κ (j + 1) * φ.expCoeff (m - j) ^ (Fintype.card Fq ^ (j + 1)) := by
      rw [DrinfeldData.expCoeff]
      rw [hQ0]
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
    have hidx : ∀ j : ℕ, m + 1 - 1 - j = m - j := by intro j; omega
    simp only [hidx]
    rw [← hrec]
    ring


theorem addCompG_mul_right_pow (b c : ℕ → C) (A : C) (n : ℕ) :
    addCompG (Fintype.card Fq) b (fun m => c m * A ^ (Fintype.card Fq ^ m)) n =
      addCompG (Fintype.card Fq) b c n * A ^ (Fintype.card Fq ^ n) := by
  unfold addCompG
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hexp : Fintype.card Fq ^ (n - i) * Fintype.card Fq ^ i =
      Fintype.card Fq ^ n := by
    rw [← pow_add]
    congr 1
    omega
  calc
    b i * (c (n - i) * A ^ (Fintype.card Fq ^ (n - i))) ^ (Fintype.card Fq ^ i)
        = b i * (c (n - i) ^ (Fintype.card Fq ^ i) *
            (A ^ (Fintype.card Fq ^ (n - i))) ^ (Fintype.card Fq ^ i)) := by
          rw [mul_pow]
    _ = b i * (c (n - i) ^ (Fintype.card Fq ^ i) *
            A ^ (Fintype.card Fq ^ (n - i) * Fintype.card Fq ^ i)) := by
          rw [← pow_mul]
    _ = b i * c (n - i) ^ (Fintype.card Fq ^ i) * A ^ (Fintype.card Fq ^ n) := by
          rw [hexp]; ring


theorem functional_unique_G (φ : DrinfeldData Fq C) (hs : φ.s = 1) (c : ℕ → C)
    (hc : addCompG (Fintype.card Fq) φ.phiCoeffsG c =
      fun n => c n * theta Fq C ^ (Fintype.card Fq ^ n)) :
    c = fun n => φ.expCoeff n * c 0 ^ (Fintype.card Fq ^ n) := by
  funext N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | m
    · simp [DrinfeldData.expCoeff]
    · have hQ0 : φ.Q0 = Fintype.card Fq := by
        rw [DrinfeldData.Q0, hs, pow_one]
      have hden : theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C ≠ 0 := by
        apply theta_pow_sub_theta_ne_zero_G (Fq := Fq) (C := C)
        have hcard := two_le_card_G (Fq := Fq)
        calc 1 < 2 := by norm_num
          _ ≤ Fintype.card Fq := hcard
          _ = Fintype.card Fq ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card Fq ^ (m + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
      have hidx1 : ∀ j : ℕ, m + 1 - 1 - j = m - j := by intro j; omega
      have hcm := congrFun hc (m + 1)
      rw [addCompG_phiCoeffsG_apply φ hs c (m + 1)] at hcm
      simp only [hidx1] at hcm
      have hSc : (theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C) * c (m + 1) =
          ∑ j ∈ Finset.range (min (m + 1) φ.r),
            φ.κ (j + 1) * c (m - j) ^ (Fintype.card Fq ^ (j + 1)) := by
        have hsub := congrArg (fun x => x - theta Fq C * c (m + 1)) hcm
        rw [add_sub_cancel_left] at hsub
        rw [hsub]
        ring
      have hrec_exp : (theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C) *
          φ.expCoeff (m + 1) =
          ∑ j ∈ Finset.range (min (m + 1) φ.r),
            φ.κ (j + 1) * φ.expCoeff (m - j) ^ (Fintype.card Fq ^ (j + 1)) := by
        rw [DrinfeldData.expCoeff, hQ0]
        rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
      have hSc_factor :
          (∑ j ∈ Finset.range (min (m + 1) φ.r),
            φ.κ (j + 1) * c (m - j) ^ (Fintype.card Fq ^ (j + 1))) =
          c 0 ^ (Fintype.card Fq ^ (m + 1)) *
            ∑ j ∈ Finset.range (min (m + 1) φ.r),
              φ.κ (j + 1) * φ.expCoeff (m - j) ^ (Fintype.card Fq ^ (j + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hij := ih (m - j) (by omega)
        rw [hij]
        rw [mul_pow, ← pow_mul]
        have hmn : Fintype.card Fq ^ (m - j) * Fintype.card Fq ^ (j + 1) =
            Fintype.card Fq ^ (m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hmn]
        ring
      have hfinal : (theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C) * c (m + 1) =
          (theta Fq C ^ (Fintype.card Fq ^ (m + 1)) - theta Fq C) *
            (φ.expCoeff (m + 1) * c 0 ^ (Fintype.card Fq ^ (m + 1))) := by
        rw [hSc, hSc_factor, ← hrec_exp]
        ring
      exact mul_left_cancel₀ hden hfinal


theorem IsMorphG.addCompG_expCoeff {φ ψ : DrinfeldData Fq C} {b : ℕ → C}
    (h : IsMorphG φ ψ b) :
    addCompG (Fintype.card Fq) b φ.expCoeff =
      fun n => ψ.expCoeff n * b 0 ^ (Fintype.card Fq ^ n) := by
  obtain ⟨hφs, hψs, _hbsupp, hmorph⟩ := h
  have hφeq := phiCoeffsG_expCoeff_functional φ hφs
  have hchain : addCompG (Fintype.card Fq) ψ.phiCoeffsG
      (addCompG (Fintype.card Fq) b φ.expCoeff) =
      fun n => addCompG (Fintype.card Fq) b φ.expCoeff n *
        theta Fq C ^ (Fintype.card Fq ^ n) := by
    funext n
    rw [← addCompG_assoc' ψ.phiCoeffsG b φ.expCoeff, ← hmorph,
      addCompG_assoc' b φ.phiCoeffsG φ.expCoeff, hφeq]
    exact addCompG_mul_right_pow b φ.expCoeff (theta Fq C) n
  have huniq := functional_unique_G ψ hψs
    (addCompG (Fintype.card Fq) b φ.expCoeff) hchain
  have h0 : addCompG (Fintype.card Fq) b φ.expCoeff 0 = b 0 := by
    simp [addCompG, DrinfeldData.expCoeff]
  simpa only [h0] using huniq


theorem addCompPowG_zero (D : ℕ → C) (j : ℕ) :
    addCompPowG (Fintype.card Fq) D j 0 = D 0 ^ j := by
  induction j with
  | zero => simp [addCompPowG, addIdG]
  | succ j ih => simp [addCompPowG, addCompG, ih, pow_succ, mul_comm]

/-- The inseparable degree of a finite extension of `k` is a power of `p = char Fq`. -/
theorem finInsepDegree_eq_ringChar_pow (E : IntermediateField (RatFunc Fq) C)
    (hE : FiniteDimensional (RatFunc Fq) E) :
    ∃ k, Field.finInsepDegree (RatFunc Fq) E = ringChar Fq ^ k := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP (RatFunc Fq) (ringChar Fq) := inferInstance
  have : ExpChar (RatFunc Fq) (ringChar Fq) := ExpChar.prime hp
  exact finInsepDegree_eq_pow (F := RatFunc Fq) (E := E) (ringChar Fq)


end GenericExp

section AddSubst
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}

variable (Fq) in
theorem charP_mvPowerSeries : CharP (MvPowerSeries (Fin n) C) (ringChar Fq) := by
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  exact charP_of_injective_algebraMap (R := C) MvPowerSeries.C_injective (ringChar Fq)

variable (Fq) in
theorem add_pow_card_pow_MvPS (x y : MvPowerSeries (Fin n) C) (k : ℕ) :
    (x + y) ^ (Fintype.card Fq ^ k) = x ^ (Fintype.card Fq ^ k) + y ^ (Fintype.card Fq ^ k) := by
  have := charP_mvPowerSeries (C := C) (n := n) Fq
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  rw [hq, ← pow_mul]
  exact add_pow_char_pow x y (ringChar Fq) ((n' : ℕ) * k)

variable (Fq) in
theorem sum_pow_card_pow_MvPS {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) C)
    (k : ℕ) : (∑ i ∈ s, f i) ^ (Fintype.card Fq ^ k) = ∑ i ∈ s, (f i) ^ (Fintype.card Fq ^ k) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (Fintype.card_ne_zero (α := Fq)))]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_card_pow_MvPS, ih, Finset.sum_insert ha]

theorem addSubst_add_arg (a : ℕ → C) (g h : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) a (g + h) =
      addSubst (Fintype.card Fq) a g + addSubst (Fintype.card Fq) a h := by
  funext μ
  show _ = MvPowerSeries.coeff μ (addSubst _ a g + addSubst _ a h)
  rw [map_add]
  simp only [addSubst, add_pow_card_pow_MvPS Fq, map_add, mul_add, Finset.sum_add_distrib]
  rfl

theorem addSubst_smul_arg (a : ℕ → C) (d : C) (g : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) a (MvPowerSeries.C d * g) =
      addSubst (Fintype.card Fq) (fun m => a m * d ^ (Fintype.card Fq ^ m)) g := by
  funext μ
  simp only [addSubst, mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul, mul_assoc]

theorem addSubst_add_coeff (a a' : ℕ → C) (g : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) (a + a') g =
      addSubst (Fintype.card Fq) a g + addSubst (Fintype.card Fq) a' g := by
  funext μ
  show _ = MvPowerSeries.coeff μ (addSubst _ a g + addSubst _ a' g)
  rw [map_add]
  simp only [addSubst, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rfl

/-- Coefficients of degree `≤ deg μ` of `addSubst` are those of a finite partial sum. -/
theorem coeff_addSubst_eq_partial (a : ℕ → C) {g : MvPowerSeries (Fin n) C}
    (hg : MvPowerSeries.constantCoeff g = 0) (D : ℕ) {μ : Fin n →₀ ℕ} (hμ : μ.degree ≤ D) :
    MvPowerSeries.coeff μ (addSubst (Fintype.card Fq) a g) =
      MvPowerSeries.coeff μ (∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.C (a m) * g ^ (Fintype.card Fq ^ m)) := by
  show addSubst _ a g μ = _
  simp only [addSubst, map_sum, MvPowerSeries.coeff_C_mul]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
  intro m _ hm
  rw [Finset.mem_range, not_lt] at hm
  rw [MvPowerSeries.coeff_of_lt_order, mul_zero]
  refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hg)
  have := Nat.lt_pow_self (n := m) (by have := two_le_card_G (Fq := Fq); omega :
    1 < Fintype.card Fq)
  exact_mod_cast (show μ.degree < Fintype.card Fq ^ m by omega)

theorem coeff_pow_congr {H H' : MvPowerSeries (Fin n) C} {D : ℕ}
    (h : ∀ ν : Fin n →₀ ℕ, ν.degree ≤ D → MvPowerSeries.coeff ν H = MvPowerSeries.coeff ν H')
    (k : ℕ) {μ : Fin n →₀ ℕ} (hμ : μ.degree ≤ D) :
    MvPowerSeries.coeff μ (H ^ k) = MvPowerSeries.coeff μ (H' ^ k) := by
  obtain ⟨Y, hY⟩ := sub_dvd_pow_sub_pow H H' k
  have hord : ((D + 1 : ℕ) : ℕ∞) ≤ (H - H').order := by
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sub, h d (by omega), sub_self]
  rw [← sub_eq_zero, ← map_sub, hY]
  apply MvPowerSeries.coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_trans (le_self_add) (MvPowerSeries.le_order_mul))
  exact lt_of_lt_of_le (by exact_mod_cast (show μ.degree < D + 1 by omega)) hord


/-- Formal substitution into a composite: `(P ∘ a)(g) = ∑ P_i a(g)^{q^i}`. -/
theorem addSubst_addCompG {P a : ℕ → C} {A : ℕ} (hP : ∀ i, A < i → P i = 0)
    {g : MvPowerSeries (Fin n) C} (hg : MvPowerSeries.constantCoeff g = 0) :
    addSubst (Fintype.card Fq) (addCompG (Fintype.card Fq) P a) g =
      ∑ i ∈ Finset.range (A + 1),
        MvPowerSeries.C (P i) * (addSubst (Fintype.card Fq) a g) ^ (Fintype.card Fq ^ i) := by
  funext μ
  set D := μ.degree
  set c : ℕ → C := fun N => MvPowerSeries.coeff μ (g ^ (Fintype.card Fq ^ N))
  have hc : ∀ N, D < N → c N = 0 := by
    intro N hN
    apply MvPowerSeries.coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hg)
    have := Nat.lt_pow_self (n := N) (by have := two_le_card_G (Fq := Fq); omega : 1 < Fintype.card Fq)
    exact_mod_cast (show D < Fintype.card Fq ^ N by omega)
  set T := ∑ m ∈ Finset.range (D + 1), MvPowerSeries.C (a m) * g ^ (Fintype.card Fq ^ m)
  have hL : addSubst (Fintype.card Fq) (addCompG (Fintype.card Fq) P a) g μ =
      ∑ n ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (n + 1), P i * a (n - i) ^ (Fintype.card Fq ^ i) * c n := by
    have := coeff_addSubst_eq_partial (Fq := Fq) (addCompG (Fintype.card Fq) P a) hg D (μ := μ) le_rfl
    refine this.trans ?_
    simp only [map_sum, MvPowerSeries.coeff_C_mul, addCompG, Finset.sum_mul]
    rfl
  have hR : MvPowerSeries.coeff μ (∑ i ∈ Finset.range (A + 1),
        MvPowerSeries.C (P i) * (addSubst (Fintype.card Fq) a g) ^ (Fintype.card Fq ^ i)) =
      ∑ i ∈ Finset.range (A + 1), ∑ m ∈ Finset.range (D + 1), P i * a m ^ (Fintype.card Fq ^ i) * c (m + i) := by
    simp only [map_sum, MvPowerSeries.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_pow_congr (D := D) (fun ν hν => coeff_addSubst_eq_partial (Fq := Fq) a hg D hν) _
      le_rfl]
    simp only [T, sum_pow_card_pow_MvPS Fq, mul_pow, ← map_pow, map_sum,
      MvPowerSeries.coeff_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [c, ← pow_mul, ← pow_add]
    ring
  show addSubst (Fintype.card Fq) (addCompG (Fintype.card Fq) P a) g μ =
    MvPowerSeries.coeff μ (∑ i ∈ Finset.range (A + 1),
      MvPowerSeries.C (P i) * (addSubst (Fintype.card Fq) a g) ^ (Fintype.card Fq ^ i))
  rw [hL, hR]
  set G : ℕ → ℕ → C := fun i k => P i * a k ^ (Fintype.card Fq ^ i) * c (i + k)
  have hL2 : ∑ n ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (n + 1),
      P i * a (n - i) ^ (Fintype.card Fq ^ i) * c n =
      ∑ i ∈ Finset.range (A + D + 1), ∑ k ∈ Finset.range (D + 1), G i k := by
    rw [sum_range_triangle_G (M := D) (f := fun n i => P i * a (n - i) ^ (Fintype.card Fq ^ i) * c n)]
    simp only [Nat.add_sub_cancel_left]
    have h1 : ∀ i ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D - i + 1),
        P i * a k ^ (Fintype.card Fq ^ i) * c (i + k) = ∑ k ∈ Finset.range (D + 1), G i k := by
      intro i hi
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
      intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      simp only [G, hc (i + k) (by omega), mul_zero]
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    exact Finset.sum_eq_zero fun k _ => by simp only [G, hc (i + k) (by omega), mul_zero]
  rw [hL2]
  symm
  have h2 : ∀ i ∈ Finset.range (A + 1), ∑ m ∈ Finset.range (D + 1),
      P i * a m ^ (Fintype.card Fq ^ i) * c (m + i) = ∑ k ∈ Finset.range (D + 1), G i k :=
    fun i _ => Finset.sum_congr rfl fun m _ => by simp only [G, Nat.add_comm m i]
  rw [Finset.sum_congr rfl h2]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  exact Finset.sum_eq_zero fun k _ => by simp only [G, hP i (by omega), zero_mul]


theorem addSubst_smul_arg' (a : ℕ → C) (d : C) (g : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) (fun m => a m * d ^ (Fintype.card Fq ^ m)) g =
      addSubst (Fintype.card Fq) a (MvPowerSeries.C d * g) :=
  (addSubst_smul_arg a d g).symm

/-- Lemma `isog`, formal coefficient identity: for `P : φ → ψ`,
`e_ψ(dP · θ^{-(k+1)} g) = ∑ P_i e_φ(θ^{-(k+1)} g)^{q^i}`. -/
theorem addSubst_funCoeff_isog {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) {g : MvPowerSeries (Fin n) C}
    (hg : MvPowerSeries.constantCoeff g = 0) (k : ℕ) :
    addSubst (Fintype.card Fq) (ψ.funCoeff k) (MvPowerSeries.C (P 0) * g) =
      ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i) *
        (addSubst (Fintype.card Fq) (φ.funCoeff k) g) ^ (Fintype.card Fq ^ i) := by
  have hQφ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hP.1, pow_one]
  have hQψ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hP.2.1, pow_one]
  set w : C := (theta Fq C)⁻¹ ^ (k + 1)
  have hf : ∀ χ : DrinfeldData Fq C, χ.Q0 = Fintype.card Fq →
      χ.funCoeff k = fun m => χ.expCoeff m * w ^ (Fintype.card Fq ^ m) := by
    intro χ hχ; funext m
    simp only [DrinfeldData.funCoeff, hχ, w, ← pow_mul]
  have he := IsMorphG.addCompG_expCoeff hP
  rw [hf ψ hQψ, hf φ hQφ, addSubst_smul_arg, addSubst_smul_arg' φ.expCoeff w g]
  have : (fun m => ψ.expCoeff m * w ^ Fintype.card Fq ^ m * P 0 ^ Fintype.card Fq ^ m) =
      fun m => addCompG (Fintype.card Fq) P φ.expCoeff m * w ^ Fintype.card Fq ^ m := by
    funext m; rw [he]; ring
  rw [this, addSubst_smul_arg', addSubst_addCompG hPs]
  simp [hg]
end AddSubst

section EndAlg
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem isMorphG_comp_any {φ ψ χ : DrinfeldData Fq C} {P Q : ℕ → C} (hP : IsMorphG φ ψ P)
    (hQ : IsMorphG ψ χ Q) : IsMorphG φ χ (addCompG (Fintype.card Fq) Q P) := by
  obtain ⟨hφ, -, ⟨NP, hNP⟩, hPc⟩ := hP
  obtain ⟨-, hχ, ⟨NQ, hNQ⟩, hQc⟩ := hQ
  refine ⟨hφ, hχ, ⟨NQ + NP, fun n hn => addCompG_support_le Fq hNQ hNP hn⟩, ?_⟩
  rw [addCompG_assoc, hPc, ← addCompG_assoc, hQc, addCompG_assoc]

theorem isMorphG_sub {φ ψ : DrinfeldData Fq C} {P P' : ℕ → C} (hP : IsMorphG φ ψ P)
    (hP' : IsMorphG φ ψ P') : IsMorphG φ ψ (P - P') := by
  obtain ⟨hφ, hψ, ⟨N, hN⟩, hc⟩ := hP
  obtain ⟨-, -, ⟨N', hN'⟩, hc'⟩ := hP'
  refine ⟨hφ, hψ, ⟨N + N', fun i hi => by
    simp [hN i (by omega), hN' i (by omega)]⟩, ?_⟩
  rw [addCompG_sub_left, addCompG_sub_right, hc, hc']

theorem addCompG_zero_apply (a b : ℕ → C) :
    addCompG (Fintype.card Fq) a b 0 = a 0 * b 0 := by
  simp [addCompG]

/-- Endomorphisms commute (their differentials determine them). -/
theorem isMorphG_endo_comm {φ : DrinfeldData Fq C} {b c : ℕ → C} (hb : IsMorphG φ φ b)
    (hc : IsMorphG φ φ c) :
    addCompG (Fintype.card Fq) b c = addCompG (Fintype.card Fq) c b := by
  have h := isMorphG_sub (isMorphG_comp_any hc hb) (isMorphG_comp_any hb hc)
  by_contra hne
  have := IsMorphG.coeff_zero_ne_zero h (sub_ne_zero.2 hne)
  apply this
  simp only [Pi.sub_apply, addCompG_zero_apply]
  ring

end EndAlg

section FunRel
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}

theorem funCoeff_eq_scaled (φ : DrinfeldData Fq C) (hs : φ.s = 1) (k : ℕ) :
    φ.funCoeff k = fun m => φ.expCoeff m * ((theta Fq C)⁻¹ ^ (k + 1)) ^ (Fintype.card Fq ^ m) := by
  funext m
  simp only [DrinfeldData.funCoeff, DrinfeldData.Q0, hs, pow_one, ← pow_mul]

/-- The formal relation `φ_T(e(θ^{-(k+1)} g)) = e(θ^{-k} g)` (and `= e(g)` for `k = 0`). -/
theorem addSubst_funCoeff_rel (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    {g : MvPowerSeries (Fin n) C} (hg : MvPowerSeries.constantCoeff g = 0) (k : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1), MvPowerSeries.C (φ.phiCoeffsG i) *
        (addSubst (Fintype.card Fq) (φ.funCoeff k) g) ^ (Fintype.card Fq ^ i) =
      match k with
      | 0 => addSubst (Fintype.card Fq) φ.expCoeff g
      | k + 1 => addSubst (Fintype.card Fq) (φ.funCoeff k) g := by
  have hθ : theta Fq C ≠ 0 := by
    intro h
    have : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap (RatFunc Fq) C 0 := by
      rw [map_zero]; exact h
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) C).injective this)
  set w : C := (theta Fq C)⁻¹ ^ (k + 1)
  have hg' : MvPowerSeries.constantCoeff (MvPowerSeries.C w * g) = 0 := by simp [hg]
  have h1 := addSubst_addCompG (Fq := Fq) (a := φ.expCoeff) (phiCoeffsG_support φ) hg'
  rw [phiCoeffsG_expCoeff_functional φ hs, addSubst_smul_arg', ← mul_assoc, ← map_mul] at h1
  rw [funCoeff_eq_scaled φ hs, addSubst_smul_arg', ← h1]
  rcases k with _ | k
  · simp only [w, zero_add, pow_one, mul_inv_cancel₀ hθ, map_one, one_mul]
  · show _ = addSubst (Fintype.card Fq) (φ.funCoeff k) g
    rw [funCoeff_eq_scaled φ hs k, addSubst_smul_arg']
    congr 2
    simp only [w, pow_succ]
    field_simp

end FunRel

section FunRelL
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]

/-- `C⟦X⟧ → S → L`. -/
def ιL : MvPowerSeries (Fin n) C →+* LL C n 𝔭 :=
  (algebraMap (SS C n 𝔭) (LL C n 𝔭)).comp (Ideal.Quotient.mk 𝔭)

variable (Fq) in
theorem charP_LL : CharP (LL C n 𝔭) (ringChar Fq) := by
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have hinj : Function.Injective ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C))) :=
    RingHom.injective _
  exact charP_of_injective_ringHom hinj (ringChar Fq)

variable (Fq) in
theorem sum_pow_card_pow_LL {ι : Type*} (s : Finset ι) (f : ι → LL C n 𝔭) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (Fintype.card Fq ^ k) = ∑ i ∈ s, (f i) ^ (Fintype.card Fq ^ k) := by
  have := charP_LL (C := C) Fq 𝔭
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (Fintype.card_ne_zero (α := Fq)))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, hq, ← pow_mul]
    exact add_pow_char_pow _ _ (ringChar Fq) _

omit [Fintype Fq] in
theorem valAt_relEv1 (Q : ℕ) (a : ℕ → C) (x : FormalArg C n) :
    valAt relEv1 𝔭 Q a x = ιL 𝔭 (addSubst Q a x.f) := by
  simp [valAt, relEv1, ιL]

variable (Fq) in
/-- The series `𝒟^{[a]} σ^k f_{φ,ξ}` (setting (F)). -/
def Hs (φ : DrinfeldData Fq C) (x : FormalArg C n) (a k : ℕ) : PowerSeries (LL C n 𝔭) :=
  PowerSeries.mk fun b => ((b + a).choose a : LL C n 𝔭) *
    ιL 𝔭 (addSubst (Fintype.card Fq) (φ.funCoeff (b + a)) x.f) ^ (Fintype.card Fq ^ k)

theorem funColAt_rel_eq (φ : DrinfeldData Fq C) (hs : φ.s = 1) (len : ℕ) (x : FormalArg C n)
    (a : Fin len) (j : Fin φ.r) :
    funColAt relEv1 𝔭 φ len x (a, j) = Hs Fq 𝔭 φ x a (j.1 + 1) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [funColAt, Hs, valAt_relEv1, hQ]

/-- The relation of the twisted series: `∑_i φ_i^{(k)} 𝒟^{[a]}σ^{i+k} f = t 𝒟^{[a]}σ^k f + …`. -/
theorem Hs_rel (φ : DrinfeldData Fq C) (hs : φ.s = 1) (x : FormalArg C n) (a k : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1),
        PowerSeries.C (ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG i)) ^ (Fintype.card Fq ^ k)) *
          Hs Fq 𝔭 φ x a (i + k) =
      PowerSeries.X * Hs Fq 𝔭 φ x a k +
        (match a with
          | 0 => PowerSeries.C
              (ιL 𝔭 (addSubst (Fintype.card Fq) φ.expCoeff x.f) ^ (Fintype.card Fq ^ k))
          | a + 1 => Hs Fq 𝔭 φ x a k) := by
  have hrel : ∀ m, ∑ i ∈ Finset.range (φ.r + 1),
      ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG i)) ^ (Fintype.card Fq ^ k) *
        ιL 𝔭 (addSubst (Fintype.card Fq) (φ.funCoeff m) x.f) ^ (Fintype.card Fq ^ (i + k)) =
      (ιL 𝔭 (match m with
        | 0 => addSubst (Fintype.card Fq) φ.expCoeff x.f
        | m + 1 => addSubst (Fintype.card Fq) (φ.funCoeff m) x.f)) ^ (Fintype.card Fq ^ k) := by
    intro m
    rw [← addSubst_funCoeff_rel φ hs x.f_zero m, map_sum, sum_pow_card_pow_LL Fq 𝔭]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mul_pow, ← pow_mul, pow_add, mul_comm (Fintype.card Fq ^ i)]
  ext b
  simp only [map_sum, PowerSeries.coeff_C_mul, Hs, PowerSeries.coeff_mk]
  have hL : ∑ i ∈ Finset.range (φ.r + 1),
      ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG i)) ^ Fintype.card Fq ^ k *
        (((b + a).choose a : LL C n 𝔭) *
          ιL 𝔭 (addSubst (Fintype.card Fq) (φ.funCoeff (b + a)) x.f) ^ Fintype.card Fq ^ (i + k)) =
      ((b + a).choose a : LL C n 𝔭) * (ιL 𝔭 (match b + a with
        | 0 => addSubst (Fintype.card Fq) φ.expCoeff x.f
        | m + 1 => addSubst (Fintype.card Fq) (φ.funCoeff m) x.f)) ^ (Fintype.card Fq ^ k) := by
    rw [← hrel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL]
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, Hs]
    rw [← map_pow, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero b)]
  · simp only [map_add, PowerSeries.coeff_zero_X_mul, zero_add, Hs, PowerSeries.coeff_mk]
    simp
  · simp only [map_add, PowerSeries.coeff_succ_X_mul, Hs, PowerSeries.coeff_mk]
    have h1 : b + 1 + (a + 1) = (b + a + 1) + 1 := by ring
    have h2 : b + (a + 1) = b + a + 1 := by ring
    have h3 : b + 1 + a = b + a + 1 := by ring
    rw [h1, h2, h3, Nat.choose_succ_succ', Nat.cast_add]
    simp only [Nat.add_eq]
    ring


theorem ofPS_C_mem (A : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭)))
    (c : LL C n 𝔭) :
    (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (PowerSeries.C c) : LaurentSeries (LL C n 𝔭)) ∈ A := by
  have h : (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (PowerSeries.C c) : LaurentSeries (LL C n 𝔭)) =
      algebraMap (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭))
        (algebraMap (Polynomial (LL C n 𝔭)) (RatFunc (LL C n 𝔭)) (Polynomial.C c)) := by
    rw [← Polynomial.coe_C]; exact RatFunc.coe_coe _
  rw [h]; exact A.algebraMap_mem _

theorem ofPS_X_mem (A : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭))) :
    (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) PowerSeries.X : LaurentSeries (LL C n 𝔭)) ∈ A := by
  rw [HahnSeries.ofPowerSeries_X, ← RatFunc.coe_X]
  exact A.algebraMap_mem _

/-- All twisted series `𝒟^{[a]}σ^k f_{φ,ξ}`, `k ≥ 1`, lie in the field generated over `L(t)` by
the columns (setting (F)). -/
theorem Hs_mem (φ : DrinfeldData Fq C) (hs : φ.s = 1) (len : ℕ) (x : FormalArg C n) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (Hs Fq 𝔭 φ x a k) : LaurentSeries (LL C n 𝔭)) ∈
        IntermediateField.adjoin (RatFunc (LL C n 𝔭))
          (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
            (funColAt relEv1 𝔭 φ len x j) : LaurentSeries (LL C n 𝔭))) := by
  set A := IntermediateField.adjoin (RatFunc (LL C n 𝔭))
    (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
      (funColAt relEv1 𝔭 φ len x j) : LaurentSeries (LL C n 𝔭)))
  set ofPS := HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro ha k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro hk
  by_cases hkr : k ≤ φ.r
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    apply IntermediateField.subset_adjoin
    refine ⟨(⟨_, ha⟩, ⟨j, by omega⟩), ?_⟩
    simp only [funColAt_rel_eq 𝔭 φ hs]
    rfl
  · push Not at hkr
    obtain ⟨k', rfl⟩ : ∃ k', k = φ.r + k' := ⟨k - φ.r, by omega⟩
    have hk' : 1 ≤ k' := by omega
    have hr0 := φ.r_pos
    have hrel := Hs_rel 𝔭 φ hs x a k'
    rw [Finset.sum_range_succ] at hrel
    set cr := ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG φ.r)) ^ (Fintype.card Fq ^ k')
    have hcr : cr ≠ 0 := pow_ne_zero _ (by
      intro h
      have := ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C))).injective
        (h.trans (map_zero _).symm)
      exact phiCoeffsG_top φ this)
    have hcrA : ofPS (PowerSeries.C cr) ∈ A := ofPS_C_mem 𝔭 A cr
    have hcr0 : ofPS (PowerSeries.C cr) ≠ 0 := by
      intro h
      apply hcr
      have := HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
      simpa using this
    have heq := congrArg ofPS hrel
    rw [map_add, map_mul, add_comm] at heq
    have h2 := eq_sub_of_add_eq heq
    rw [mul_comm] at h2
    have hsol := (eq_div_iff hcr0).2 h2
    rw [hsol]
    refine div_mem (sub_mem ?_ ?_) hcrA
    · rw [map_add, map_mul]
      refine add_mem (mul_mem (ofPS_X_mem 𝔭 A) (ihk k' (by omega) hk')) ?_
      rcases a with _ | a
      · exact ofPS_C_mem 𝔭 A _
      · exact iha a (by omega) (by omega) k' hk'
    · rw [map_sum]
      refine sum_mem fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul]
      exact mul_mem (ofPS_C_mem 𝔭 A _) (ihk _ (by omega) (by omega))


/-- Lemma `isog`, functional columns, setting (F), forward half: the columns of `ψ` at
`(dP) ξ` lie in the field generated over `L(t)` by the columns of `φ` at `ξ`. -/
theorem isog_func_rel_forward {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P)
    (len : ℕ) (x : FormalArg C n) (j : Fin len × Fin ψ.r) :
    (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt relEv1 𝔭 ψ len (x.smul (P 0)) j) :
        LaurentSeries (LL C n 𝔭)) ∈
      IntermediateField.adjoin (RatFunc (LL C n 𝔭))
        (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
          (funColAt relEv1 𝔭 φ len x j) : LaurentSeries (LL C n 𝔭))) := by
  obtain ⟨hφs, hψs, ⟨NP, hNP⟩, -⟩ := id hP
  obtain ⟨a, j⟩ := j
  rw [funColAt_rel_eq 𝔭 ψ hψs]
  have hexp : Hs Fq 𝔭 ψ (x.smul (P 0)) a (j.1 + 1) =
      ∑ i ∈ Finset.range (NP + 1),
        PowerSeries.C (ιL 𝔭 (MvPowerSeries.C (P i)) ^ (Fintype.card Fq ^ (j.1 + 1))) *
          Hs Fq 𝔭 φ x a (i + (j.1 + 1)) := by
    ext b
    simp only [Hs, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
    have hf : (x.smul (P 0)).f = MvPowerSeries.C (P 0) * x.f := by
      simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
    rw [hf, addSubst_funCoeff_isog hP hNP x.f_zero, map_sum, sum_pow_card_pow_LL Fq 𝔭,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mul_pow, ← pow_mul, ← pow_add]
    ring
  rw [hexp, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul]
  exact mul_mem (ofPS_C_mem 𝔭 _ _) (Hs_mem 𝔭 φ hφs len x a a.2 _ (by omega))

end FunRelL

section Shift
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]

/-- Vandermonde in the form used for `𝒟^{[a]}(t^l F)`. -/
theorem vandermonde_shift (l a b : ℕ) :
    ∑ s ∈ Finset.range (a + 1), l.choose s *
        (if l - s ≤ b then (b - (l - s) + (a - s)).choose (a - s) else 0) =
      if l ≤ b + a then (b + a).choose a else 0 := by
  have hterm : ∀ s ∈ Finset.range (a + 1), l.choose s *
      (if l - s ≤ b then (b - (l - s) + (a - s)).choose (a - s) else 0) =
      if l ≤ b + a then l.choose s * (b + a - l).choose (a - s) else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    by_cases hsl : s ≤ l
    · by_cases hb : l - s ≤ b
      · rw [if_pos hb, if_pos (by omega)]
        congr 2; omega
      · rw [if_neg hb, mul_zero]
        split_ifs with h
        · rw [Nat.choose_eq_zero_of_lt (by omega : b + a - l < a - s), mul_zero]
        · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : l < s), zero_mul]
      split_ifs <;> simp [Nat.choose_eq_zero_of_lt (by omega : l < s)]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · have := Nat.add_choose_eq l (b + a - l) a
    rw [show l + (b + a - l) = b + a by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => l.choose i * (b + a - l).choose k)]
      at this
    exact this.symm
  · simp

/-- `𝒟^{[a]}(t^l σ^k f)` as a combination of the `Hs`. -/
def Tl (φ : DrinfeldData Fq C) (x : FormalArg C n) (a k l : ℕ) : PowerSeries (LL C n 𝔭) :=
  ∑ s ∈ Finset.range (a + 1), PowerSeries.C ((l.choose s : ℕ) : LL C n 𝔭) *
    (PowerSeries.X ^ (l - s) * Hs Fq 𝔭 φ x (a - s) k)

theorem coeff_Tl (φ : DrinfeldData Fq C) (x : FormalArg C n) (a k l b : ℕ) :
    PowerSeries.coeff b (Tl 𝔭 φ x a k l) =
      if l ≤ b + a then ((b + a).choose a : LL C n 𝔭) *
        ιL 𝔭 (addSubst (Fintype.card Fq) (φ.funCoeff (b + a - l)) x.f) ^ (Fintype.card Fq ^ k)
      else 0 := by
  set V := ιL 𝔭 (addSubst (Fintype.card Fq) (φ.funCoeff (b + a - l)) x.f) ^ (Fintype.card Fq ^ k)
  have hterm : ∀ s ∈ Finset.range (a + 1),
      PowerSeries.coeff b (PowerSeries.C ((l.choose s : ℕ) : LL C n 𝔭) *
        (PowerSeries.X ^ (l - s) * Hs Fq 𝔭 φ x (a - s) k)) =
      ((l.choose s * (if l - s ≤ b then (b - (l - s) + (a - s)).choose (a - s) else 0) : ℕ) :
        LL C n 𝔭) * V := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hsl : s ≤ l
    · split_ifs with hb
      · simp only [Hs, PowerSeries.coeff_mk, V, Nat.cast_mul]
        rw [show b - (l - s) + (a - s) = b + a - l by omega]
        ring
      · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : l < s)]
      simp
  simp only [Tl, map_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, vandermonde_shift]
  split_ifs <;> simp [V]


theorem addSubst_sub_arg (a : ℕ → C) (g h : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) a (g - h) =
      addSubst (Fintype.card Fq) a g - addSubst (Fintype.card Fq) a h := by
  have := addSubst_add_arg (Fq := Fq) a (g - h) h
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem addSubst_funCoeff_shift (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (g : MvPowerSeries (Fin n) C) {i j : ℕ} (hij : i < j) {m : ℕ} (hm : j ≤ m) :
    addSubst (Fintype.card Fq) (φ.funCoeff m)
        (MvPowerSeries.C (theta Fq C ^ j - theta Fq C ^ i) * g) =
      addSubst (Fintype.card Fq) (φ.funCoeff (m - j)) g -
        addSubst (Fintype.card Fq) (φ.funCoeff (m - i)) g := by
  have hθ : theta Fq C ≠ 0 := by
    intro h
    have : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap (RatFunc Fq) C 0 := by
      rw [map_zero]; exact h
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) C).injective this)
  rw [funCoeff_eq_scaled φ hs, funCoeff_eq_scaled φ hs, funCoeff_eq_scaled φ hs,
    addSubst_smul_arg', addSubst_smul_arg', addSubst_smul_arg', ← mul_assoc, ← map_mul,
    ← addSubst_sub_arg, ← sub_mul, ← map_sub]
  congr 3
  have h1 : ∀ l, l ≤ m → (theta Fq C)⁻¹ ^ (m + 1) * theta Fq C ^ l =
      (theta Fq C)⁻¹ ^ (m - l + 1) := by
    intro l hl
    rw [show m + 1 = (m - l + 1) + l by omega, pow_add, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hθ, one_pow, mul_one]
  rw [mul_sub, h1 j hm, h1 i (by omega)]

theorem sub_pow_card_pow_LL (u v : LL C n 𝔭) (k : ℕ) :
    (u - v) ^ (Fintype.card Fq ^ k) = u ^ (Fintype.card Fq ^ k) - v ^ (Fintype.card Fq ^ k) := by
  have := charP_LL (C := C) Fq 𝔭
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  rw [hq, ← pow_mul]
  exact sub_pow_char_pow u v _

theorem ofPS_poly_mem (A : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭)))
    (D : PowerSeries (LL C n 𝔭)) (N : ℕ) (hD : ∀ b, N ≤ b → PowerSeries.coeff b D = 0) :
    (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) D : LaurentSeries (LL C n 𝔭)) ∈ A := by
  have : D = ∑ b ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff b D) * PowerSeries.X ^ b := by
    ext b'
    simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single b']
    · split_ifs with h
      · rfl
      · simp only [Finset.mem_range, not_lt] at *
        exact (hD b' (by
          by_contra hlt; push Not at hlt; exact absurd (Finset.mem_range.2 hlt) (by simpa using h)))
    · intro c _ hc; rw [if_neg (Ne.symm hc)]
    · intro hb'
      rw [Finset.mem_range, not_lt] at hb'
      rw [if_pos rfl, hD b' hb']
  rw [this, map_sum]
  refine sum_mem fun b _ => ?_
  rw [map_mul, map_pow]
  exact mul_mem (ofPS_C_mem 𝔭 A _) (pow_mem (ofPS_X_mem 𝔭 A) _)

/-- Inversion of the shift by `α = θ^j - θ^i`: the twisted series at `ξ` lie in the field
generated by the columns at `α ξ`. -/
theorem Hs_mem_shift (φ : DrinfeldData Fq C) (hs : φ.s = 1) (len : ℕ) (x : FormalArg C n)
    {i j : ℕ} (hij : i < j) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (Hs Fq 𝔭 φ x a k) : LaurentSeries (LL C n 𝔭)) ∈
        IntermediateField.adjoin (RatFunc (LL C n 𝔭))
          (Set.range fun j' => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
            (funColAt relEv1 𝔭 φ len (x.smul (theta Fq C ^ j - theta Fq C ^ i)) j') :
              LaurentSeries (LL C n 𝔭))) := by
  set α := theta Fq C ^ j - theta Fq C ^ i
  set A := IntermediateField.adjoin (RatFunc (LL C n 𝔭))
    (Set.range fun j' => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
      (funColAt relEv1 𝔭 φ len (x.smul α) j') : LaurentSeries (LL C n 𝔭)))
  set ofPS := HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro ha k hk
  have hf : (x.smul α).f = MvPowerSeries.C α * x.f := by
    simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
  set D := Hs Fq 𝔭 φ (x.smul α) a k - Tl 𝔭 φ x a k j + Tl 𝔭 φ x a k i
  have hD : ∀ b, j ≤ b → PowerSeries.coeff b D = 0 := by
    intro b hb
    simp only [D, map_add, map_sub, coeff_Tl, if_pos (by omega : j ≤ b + a),
      if_pos (by omega : i ≤ b + a), Hs, PowerSeries.coeff_mk, hf]
    rw [addSubst_funCoeff_shift φ hs x.f hij (by omega : j ≤ b + a), map_sub,
      sub_pow_card_pow_LL]
    ring
  have hsplit : ∀ l, Tl 𝔭 φ x a k l = PowerSeries.X ^ l * Hs Fq 𝔭 φ x a k +
      ∑ s ∈ Finset.range a, PowerSeries.C (((l.choose (s + 1) : ℕ)) : LL C n 𝔭) *
        (PowerSeries.X ^ (l - (s + 1)) * Hs Fq 𝔭 φ x (a - (s + 1)) k) := by
    intro l
    simp only [Tl]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero]
    ring
  have hRmem : ∀ l, ofPS (∑ s ∈ Finset.range a, PowerSeries.C (((l.choose (s + 1) : ℕ)) :
      LL C n 𝔭) * (PowerSeries.X ^ (l - (s + 1)) * Hs Fq 𝔭 φ x (a - (s + 1)) k)) ∈ A := by
    intro l
    rw [map_sum]
    refine sum_mem fun s hs' => ?_
    rw [Finset.mem_range] at hs'
    rw [map_mul, map_mul, map_pow]
    exact mul_mem (ofPS_C_mem 𝔭 A _) (mul_mem (pow_mem (ofPS_X_mem 𝔭 A) _)
      (iha _ (by omega) (by omega) k hk))
  have hXne : ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) ≠ 0 := by
    intro h
    have h0 := HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
    have := congrArg (PowerSeries.coeff i) h0
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, if_neg hij.ne, if_pos rfl,
      map_zero] at this
    simp at this
  have hXmem : ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) ∈ A := by
    rw [map_sub, map_pow, map_pow]
    exact sub_mem (pow_mem (ofPS_X_mem 𝔭 A) _) (pow_mem (ofPS_X_mem 𝔭 A) _)
  have hαmem : ofPS (Hs Fq 𝔭 φ (x.smul α) a k) ∈ A := Hs_mem 𝔭 φ hs len (x.smul α) a ha k hk
  have hDmem : ofPS D ∈ A := ofPS_poly_mem 𝔭 A D j hD
  have hkey : (PowerSeries.X ^ j - PowerSeries.X ^ i) * Hs Fq 𝔭 φ x a k =
      Hs Fq 𝔭 φ (x.smul α) a k - D -
        (Tl 𝔭 φ x a k j - PowerSeries.X ^ j * Hs Fq 𝔭 φ x a k) +
        (Tl 𝔭 φ x a k i - PowerSeries.X ^ i * Hs Fq 𝔭 φ x a k) := by
    simp only [D]; ring
  have hsol : ofPS (Hs Fq 𝔭 φ x a k) =
      ofPS (Hs Fq 𝔭 φ (x.smul α) a k - D -
        (Tl 𝔭 φ x a k j - PowerSeries.X ^ j * Hs Fq 𝔭 φ x a k) +
        (Tl 𝔭 φ x a k i - PowerSeries.X ^ i * Hs Fq 𝔭 φ x a k)) /
        ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) := by
    rw [eq_div_iff hXne, ← hkey, map_mul, mul_comm]
  rw [hsol]
  refine div_mem ?_ hXmem
  rw [hsplit j, hsplit i, add_sub_cancel_left, add_sub_cancel_left, map_add, map_sub, map_sub]
  exact add_mem (sub_mem (sub_mem hαmem hDmem) (hRmem j)) (hRmem i)

end Shift

section HsGen
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]

variable (Fq) in
/-- `𝒟^{[a]} σ^k` of the series `∑_b V_b t^b`. -/
def HsV (V : ℕ → LL C n 𝔭) (a k : ℕ) : PowerSeries (LL C n 𝔭) :=
  PowerSeries.mk fun b => ((b + a).choose a : LL C n 𝔭) * V (b + a) ^ (Fintype.card Fq ^ k)

theorem HsV_rel {r : ℕ} (cφ V : ℕ → LL C n 𝔭) (E : LL C n 𝔭)
    (hrel : ∀ m, ∑ i ∈ Finset.range (r + 1), cφ i * V m ^ (Fintype.card Fq ^ i) =
      (match m with | 0 => E | m + 1 => V m)) (a k : ℕ) :
    ∑ i ∈ Finset.range (r + 1),
        PowerSeries.C (cφ i ^ (Fintype.card Fq ^ k)) * HsV Fq 𝔭 V a (i + k) =
      PowerSeries.X * HsV Fq 𝔭 V a k +
        (match a with
          | 0 => PowerSeries.C (E ^ (Fintype.card Fq ^ k))
          | a + 1 => HsV Fq 𝔭 V a k) := by
  have hrel' : ∀ m, ∑ i ∈ Finset.range (r + 1),
      cφ i ^ (Fintype.card Fq ^ k) * V m ^ (Fintype.card Fq ^ (i + k)) =
      (match m with | 0 => E | m + 1 => V m) ^ (Fintype.card Fq ^ k) := by
    intro m
    rw [← hrel m, sum_pow_card_pow_LL Fq 𝔭]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, pow_add, mul_comm (Fintype.card Fq ^ i)]
  ext b
  simp only [map_sum, PowerSeries.coeff_C_mul, HsV, PowerSeries.coeff_mk]
  have hL : ∑ i ∈ Finset.range (r + 1), cφ i ^ Fintype.card Fq ^ k *
        (((b + a).choose a : LL C n 𝔭) * V (b + a) ^ Fintype.card Fq ^ (i + k)) =
      ((b + a).choose a : LL C n 𝔭) *
        (match b + a with | 0 => E | m + 1 => V m) ^ (Fintype.card Fq ^ k) := by
    rw [← hrel', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL]
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp [PowerSeries.coeff_succ_X_mul, HsV]
    rw [← map_pow, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero b)]
  · simp only [map_add, PowerSeries.coeff_zero_X_mul, zero_add, HsV, PowerSeries.coeff_mk]
    simp
  · simp only [map_add, PowerSeries.coeff_succ_X_mul, HsV, PowerSeries.coeff_mk]
    have h1 : b + 1 + (a + 1) = (b + a + 1) + 1 := by ring
    have h2 : b + (a + 1) = b + a + 1 := by ring
    have h3 : b + 1 + a = b + a + 1 := by ring
    rw [h1, h2, h3, Nat.choose_succ_succ', Nat.cast_add]
    simp only [Nat.add_eq]
    ring

theorem HsV_mem {r : ℕ} (hr : 0 < r) (cφ V : ℕ → LL C n 𝔭) (E : LL C n 𝔭)
    (hrel : ∀ m, ∑ i ∈ Finset.range (r + 1), cφ i * V m ^ (Fintype.card Fq ^ i) =
      (match m with | 0 => E | m + 1 => V m)) (hcr : cφ r ≠ 0) (len : ℕ)
    (A : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭)))
    (hcols : ∀ a < len, ∀ j < r,
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (HsV Fq 𝔭 V a (j + 1)) : LaurentSeries _) ∈ A) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (HsV Fq 𝔭 V a k) : LaurentSeries _) ∈ A := by
  set ofPS := HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro ha k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro hk
  by_cases hkr : k ≤ r
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hcols a ha j (by omega)
  · push Not at hkr
    obtain ⟨k', rfl⟩ : ∃ k', k = r + k' := ⟨k - r, by omega⟩
    have hk' : 1 ≤ k' := by omega
    have hrl := HsV_rel 𝔭 cφ V E hrel a k'
    rw [Finset.sum_range_succ] at hrl
    set cr := cφ r ^ (Fintype.card Fq ^ k')
    have hcr' : cr ≠ 0 := pow_ne_zero _ hcr
    have hcrA : ofPS (PowerSeries.C cr) ∈ A := ofPS_C_mem 𝔭 A cr
    have hcr0 : ofPS (PowerSeries.C cr) ≠ 0 := by
      intro h
      apply hcr'
      have := HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
      simpa using this
    have heq := congrArg ofPS hrl
    rw [map_add, map_mul, add_comm] at heq
    have h2 := eq_sub_of_add_eq heq
    rw [mul_comm] at h2
    have hsol := (eq_div_iff hcr0).2 h2
    rw [hsol]
    refine div_mem (sub_mem ?_ ?_) hcrA
    · rw [map_add, map_mul]
      refine add_mem (mul_mem (ofPS_X_mem 𝔭 A) (ihk k' (by omega) hk')) ?_
      rcases a with _ | a
      · exact ofPS_C_mem 𝔭 A _
      · exact iha a (by omega) (by omega) k' hk'
    · rw [map_sum]
      refine sum_mem fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul]
      exact mul_mem (ofPS_C_mem 𝔭 A _) (ihk _ (by omega) (by omega))

theorem HsV_forward {A : ℕ} (p Vφ Vψ : ℕ → LL C n 𝔭)
    (h : ∀ m, Vψ m = ∑ i ∈ Finset.range (A + 1), p i * Vφ m ^ (Fintype.card Fq ^ i)) (a k : ℕ) :
    HsV Fq 𝔭 Vψ a k = ∑ i ∈ Finset.range (A + 1),
      PowerSeries.C (p i ^ (Fintype.card Fq ^ k)) * HsV Fq 𝔭 Vφ a (i + k) := by
  ext b
  simp only [HsV, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul, h,
    sum_pow_card_pow_LL Fq 𝔭, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_add]
  ring

theorem HsV_sum {ι : Type*} (s : Finset ι) (V : ι → ℕ → LL C n 𝔭) (a k : ℕ) :
    HsV Fq 𝔭 (fun m => ∑ i ∈ s, V i m) a k = ∑ i ∈ s, HsV Fq 𝔭 (V i) a k := by
  ext b
  simp only [HsV, PowerSeries.coeff_mk, map_sum, sum_pow_card_pow_LL Fq 𝔭, Finset.mul_sum]

variable (Fq) in
/-- `𝒟^{[a]}(t^l ·)` for general values. -/
def TlV (V : ℕ → LL C n 𝔭) (a k l : ℕ) : PowerSeries (LL C n 𝔭) :=
  ∑ s ∈ Finset.range (a + 1), PowerSeries.C ((l.choose s : ℕ) : LL C n 𝔭) *
    (PowerSeries.X ^ (l - s) * HsV Fq 𝔭 V (a - s) k)

theorem coeff_TlV (V : ℕ → LL C n 𝔭) (a k l b : ℕ) :
    PowerSeries.coeff b (TlV Fq 𝔭 V a k l) =
      if l ≤ b + a then ((b + a).choose a : LL C n 𝔭) * V (b + a - l) ^ (Fintype.card Fq ^ k)
      else 0 := by
  set W := V (b + a - l) ^ (Fintype.card Fq ^ k)
  have hterm : ∀ s ∈ Finset.range (a + 1),
      PowerSeries.coeff b (PowerSeries.C ((l.choose s : ℕ) : LL C n 𝔭) *
        (PowerSeries.X ^ (l - s) * HsV Fq 𝔭 V (a - s) k)) =
      ((l.choose s * (if l - s ≤ b then (b - (l - s) + (a - s)).choose (a - s) else 0) : ℕ) :
        LL C n 𝔭) * W := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hsl : s ≤ l
    · split_ifs with hb
      · simp only [HsV, PowerSeries.coeff_mk, W, Nat.cast_mul]
        rw [show b - (l - s) + (a - s) = b + a - l by omega]
        ring
      · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : l < s)]
      simp
  simp only [TlV, map_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, vandermonde_shift]
  split_ifs <;> simp [W]

theorem HsV_shift_mem (V Vα : ℕ → LL C n 𝔭) {i j : ℕ} (hij : i < j)
    (hsh : ∀ m, j ≤ m → Vα m = V (m - j) - V (m - i)) (len : ℕ)
    (A : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭)))
    (hα : ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (HsV Fq 𝔭 Vα a k) : LaurentSeries _) ∈ A) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (HsV Fq 𝔭 V a k) : LaurentSeries _) ∈ A := by
  set ofPS := HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro ha k hk
  set D := HsV Fq 𝔭 Vα a k - TlV Fq 𝔭 V a k j + TlV Fq 𝔭 V a k i
  have hD : ∀ b, j ≤ b → PowerSeries.coeff b D = 0 := by
    intro b hb
    simp only [D, map_add, map_sub, coeff_TlV, if_pos (by omega : j ≤ b + a),
      if_pos (by omega : i ≤ b + a), HsV, PowerSeries.coeff_mk]
    rw [hsh _ (by omega), sub_pow_card_pow_LL]
    ring
  have hsplit : ∀ l, TlV Fq 𝔭 V a k l = PowerSeries.X ^ l * HsV Fq 𝔭 V a k +
      ∑ s ∈ Finset.range a, PowerSeries.C (((l.choose (s + 1) : ℕ)) : LL C n 𝔭) *
        (PowerSeries.X ^ (l - (s + 1)) * HsV Fq 𝔭 V (a - (s + 1)) k) := by
    intro l
    simp only [TlV]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero]
    ring
  have hRmem : ∀ l, ofPS (∑ s ∈ Finset.range a, PowerSeries.C (((l.choose (s + 1) : ℕ)) :
      LL C n 𝔭) * (PowerSeries.X ^ (l - (s + 1)) * HsV Fq 𝔭 V (a - (s + 1)) k)) ∈ A := by
    intro l
    rw [map_sum]
    refine sum_mem fun s hs' => ?_
    rw [Finset.mem_range] at hs'
    rw [map_mul, map_mul, map_pow]
    exact mul_mem (ofPS_C_mem 𝔭 A _) (mul_mem (pow_mem (ofPS_X_mem 𝔭 A) _)
      (iha _ (by omega) (by omega) k hk))
  have hXne : ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) ≠ 0 := by
    intro h
    have h0 := HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
    have := congrArg (PowerSeries.coeff i) h0
    rw [map_sub, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, if_neg hij.ne, if_pos rfl,
      map_zero] at this
    simp at this
  have hXmem : ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) ∈ A := by
    rw [map_sub, map_pow, map_pow]
    exact sub_mem (pow_mem (ofPS_X_mem 𝔭 A) _) (pow_mem (ofPS_X_mem 𝔭 A) _)
  have hαmem := hα a ha k hk
  have hDmem : ofPS D ∈ A := ofPS_poly_mem 𝔭 A D j hD
  have hkey : (PowerSeries.X ^ j - PowerSeries.X ^ i) * HsV Fq 𝔭 V a k =
      HsV Fq 𝔭 Vα a k - D -
        (TlV Fq 𝔭 V a k j - PowerSeries.X ^ j * HsV Fq 𝔭 V a k) +
        (TlV Fq 𝔭 V a k i - PowerSeries.X ^ i * HsV Fq 𝔭 V a k) := by
    simp only [D]; ring
  have hsol : ofPS (HsV Fq 𝔭 V a k) =
      ofPS (HsV Fq 𝔭 Vα a k - D -
        (TlV Fq 𝔭 V a k j - PowerSeries.X ^ j * HsV Fq 𝔭 V a k) +
        (TlV Fq 𝔭 V a k i - PowerSeries.X ^ i * HsV Fq 𝔭 V a k)) /
        ofPS (PowerSeries.X ^ j - PowerSeries.X ^ i) := by
    rw [eq_div_iff hXne, ← hkey, map_mul, mul_comm]
  rw [hsol]
  refine div_mem ?_ hXmem
  rw [hsplit j, hsplit i, add_sub_cancel_left, add_sub_cancel_left, map_add, map_sub, map_sub]
  exact add_mem (sub_mem (sub_mem hαmem hDmem) (hRmem j)) (hRmem i)

end HsGen

theorem isMorphG_id {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C)
    (hs : φ.s = 1) : IsMorphG φ φ (addIdG : ℕ → C) ∧ (addIdG : ℕ → C) ≠ 0 := by
  have hl : ∀ c : ℕ → C, addCompG (Fintype.card Fq) addIdG c = c := by
    intro c; funext n
    simp only [addCompG, addIdG]
    rw [Finset.sum_eq_single 0 (by intro i _ hi; simp [hi]) (by simp)]
    simp
  have hr : ∀ c : ℕ → C, addCompG (Fintype.card Fq) c addIdG = c := by
    intro c; funext n
    simp only [addCompG, addIdG]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hin
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
    · simp
  refine ⟨⟨hs, hs, ⟨0, fun i hi => by simp [addIdG]; omega⟩, by rw [hl, hr]⟩, ?_⟩
  intro h
  have := congrFun h 0
  simp [addIdG] at this

section EndRing
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem isMorphG_add {φ ψ : DrinfeldData Fq C} {P P' : ℕ → C} (hP : IsMorphG φ ψ P)
    (hP' : IsMorphG φ ψ P') : IsMorphG φ ψ (P + P') := by
  obtain ⟨hφ, hψ, ⟨N, hN⟩, hc⟩ := hP
  obtain ⟨-, -, ⟨N', hN'⟩, hc'⟩ := hP'
  refine ⟨hφ, hψ, ⟨N + N', fun i hi => by
    simp [hN i (by omega), hN' i (by omega)]⟩, ?_⟩
  have hr : addCompG (Fintype.card Fq) ψ.phiCoeffsG (P + P') =
      addCompG (Fintype.card Fq) ψ.phiCoeffsG P + addCompG (Fintype.card Fq) ψ.phiCoeffsG P' := by
    funext m
    simp only [addCompG, Pi.add_apply, add_pow_card_pow_G Fq, mul_add, Finset.sum_add_distrib]
  rw [addCompG_add_left, hr, hc, hc']

theorem endDiffs_add {φ : DrinfeldData Fq C} {d d' : C} (hd : d ∈ endDiffs φ)
    (hd' : d' ∈ endDiffs φ) : d + d' ∈ endDiffs φ := by
  obtain ⟨b, hb, rfl⟩ := hd
  obtain ⟨b', hb', rfl⟩ := hd'
  exact ⟨b + b', isMorphG_add hb hb', rfl⟩

theorem endDiffs_mul {φ : DrinfeldData Fq C} {d d' : C} (hd : d ∈ endDiffs φ)
    (hd' : d' ∈ endDiffs φ) : d * d' ∈ endDiffs φ := by
  obtain ⟨b, hb, rfl⟩ := hd
  obtain ⟨b', hb', rfl⟩ := hd'
  exact ⟨_, isMorphG_comp_any hb' hb, by rw [addCompG_zero_apply]⟩

theorem endDiffs_theta {φ : DrinfeldData Fq C} (hs : φ.s = 1) : theta Fq C ∈ endDiffs φ :=
  ⟨φ.phiCoeffsG, ⟨hs, hs, ⟨φ.r, phiCoeffsG_support φ⟩, rfl⟩, by simp [DrinfeldData.phiCoeffsG]⟩

theorem endDiffs_const {φ : DrinfeldData Fq C} (hs : φ.s = 1) (c : Fq) :
    algebraMap (RatFunc Fq) C (algebraMap Fq (RatFunc Fq) c) ∈ endDiffs φ := by
  set c' := algebraMap (RatFunc Fq) C (algebraMap Fq (RatFunc Fq) c)
  have hpow : ∀ i, c' ^ (Fintype.card Fq ^ i) = c' := by
    intro i
    simp only [c', ← map_pow, FiniteField.pow_card_pow]
  refine ⟨fun m => if m = 0 then c' else 0, ⟨hs, hs, ⟨0, fun i hi => by simp; omega⟩, ?_⟩,
    by simp⟩
  funext m
  simp only [addCompG]
  rw [Finset.sum_eq_single 0 (by intro i _ hi; simp [hi]) (by simp),
    Finset.sum_eq_single m]
  · simp [hpow, mul_comm]
  · intro i hi him
    rw [Finset.mem_range] at hi
    simp [show m - i ≠ 0 by omega, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  · simp

theorem endDiffs_aeval {φ : DrinfeldData Fq C} (hs : φ.s = 1) (p : Polynomial Fq) :
    algebraMap (RatFunc Fq) C (algebraMap (Polynomial Fq) (RatFunc Fq) p) ∈ endDiffs φ := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [show algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C a) =
      algebraMap Fq (RatFunc Fq) a from by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]]
    exact endDiffs_const hs a
  | add p p' hp hp' => rw [map_add, map_add]; exact endDiffs_add hp hp'
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
    exact endDiffs_mul ih (endDiffs_theta hs)

theorem endDiffs_neg_one {φ : DrinfeldData Fq C} (hs : φ.s = 1) : (-1 : C) ∈ endDiffs φ := by
  have := endDiffs_const (φ := φ) hs (-1)
  simpa using this

theorem theta_pow_sub_ne_zero_G {i j : ℕ} (hij : i < j) :
    theta Fq C ^ j - theta Fq C ^ i ≠ 0 := by
  intro h
  have h1 : algebraMap (RatFunc Fq) C (algebraMap (Polynomial Fq) (RatFunc Fq)
      (Polynomial.X ^ j - Polynomial.X ^ i)) = 0 := by
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, RatFunc.algebraMap_X]
    exact h
  have h2 := (algebraMap (RatFunc Fq) C).injective (h1.trans (map_zero _).symm)
  have h3 := RatFunc.algebraMap_injective Fq (h2.trans (map_zero _).symm)
  have := congrArg (fun p : Polynomial Fq => p.coeff j) h3
  simp [Polynomial.coeff_X_pow, hij.ne'] at this

/-- The fraction field of the endomorphism ring. -/
def endFrac {φ : DrinfeldData Fq C} (hs : φ.s = 1) : IntermediateField (RatFunc Fq) C :=
  Subfield.toIntermediateField
    { carrier := {z | ∃ d ∈ endDiffs φ, ∃ b ∈ endDiffs φ, b ≠ 0 ∧ z = d / b}
      mul_mem' := by
        rintro _ _ ⟨d, hd, b, hb, hb0, rfl⟩ ⟨d', hd', b', hb', hb0', rfl⟩
        exact ⟨d * d', endDiffs_mul hd hd', b * b', endDiffs_mul hb hb', mul_ne_zero hb0 hb0',
          by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, ⟨addIdG, (isMorphG_id φ hs).1, by simp [addIdG]⟩, 1,
        ⟨addIdG, (isMorphG_id φ hs).1, by simp [addIdG]⟩, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨d, hd, b, hb, hb0, rfl⟩ ⟨d', hd', b', hb', hb0', rfl⟩
        exact ⟨d * b' + b * d', endDiffs_add (endDiffs_mul hd hb') (endDiffs_mul hb hd'),
          b * b', endDiffs_mul hb hb', mul_ne_zero hb0 hb0', by field_simp⟩
      zero_mem' := ⟨0, ⟨0, ⟨hs, hs, ⟨0, fun _ _ => rfl⟩, by
          rw [addCompG_zero_left]; funext m; simp [addCompG,
            zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]⟩, rfl⟩,
        1, ⟨addIdG, (isMorphG_id φ hs).1, by simp [addIdG]⟩, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨d, hd, b, hb, hb0, rfl⟩
        exact ⟨-1 * d, endDiffs_mul (endDiffs_neg_one hs) hd, b, hb, hb0, by ring⟩
      inv_mem' := by
        rintro _ ⟨d, hd, b, hb, hb0, rfl⟩
        by_cases hd0 : d = 0
        · refine ⟨0, ?_, 1, ⟨addIdG, (isMorphG_id φ hs).1, by simp [addIdG]⟩, one_ne_zero, ?_⟩
          · rw [← zero_mul d]; exact endDiffs_mul ⟨0, ⟨hs, hs, ⟨0, fun _ _ => rfl⟩, by
              rw [addCompG_zero_left]; funext m; simp [addCompG,
                zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]⟩, rfl⟩ hd
          · simp [hd0]
        · exact ⟨b, hb, d, hd, hd0, by rw [inv_div]⟩ }
    (by
      intro c
      obtain ⟨p, q, hq, rfl⟩ : ∃ p q : Polynomial Fq, q ≠ 0 ∧
          c = algebraMap _ _ p / algebraMap _ _ q :=
        ⟨c.num, c.denom, c.denom_ne_zero, (RatFunc.num_div_denom c).symm⟩
      refine ⟨_, endDiffs_aeval hs p, _, endDiffs_aeval hs q, ?_, by rw [map_div₀]⟩
      intro h
      apply hq
      have := (algebraMap (RatFunc Fq) C).injective (h.trans (map_zero _).symm)
      exact RatFunc.algebraMap_injective Fq (this.trans (map_zero _).symm))

theorem endField_le_endFrac {φ : DrinfeldData Fq C} (hs : φ.s = 1) :
    endField φ ≤ endFrac hs :=
  IntermediateField.adjoin_le_iff.2 fun d hd =>
    ⟨d, hd, 1, ⟨addIdG, (isMorphG_id φ hs).1, by simp [addIdG]⟩, one_ne_zero, by simp⟩

/-- Every element of `E_φ` is `d / (θ^j - θ^i)` with `d` an endomorphism differential. -/
theorem endField_eq_div [IsAlgClosed C] {φ : DrinfeldData Fq C} (hs : φ.s = 1) {e : C}
    (he : e ∈ endField φ) :
    ∃ d ∈ endDiffs φ, ∃ i j : ℕ, i < j ∧ e = d / (theta Fq C ^ j - theta Fq C ^ i) := by
  obtain ⟨d, hd, b, hb, hb0, rfl⟩ := endField_le_endFrac hs he
  obtain ⟨B, hB, rfl⟩ := hb
  have hBne : B ≠ 0 := fun h => hb0 (by simp [h])
  obtain ⟨Q, i, j, hij, hQ, -, hQB⟩ := exists_reverse_isogeny_phi hB hBne
  have hα : Q 0 * B 0 = theta Fq C ^ j - theta Fq C ^ i := by
    have := congrFun hQB 0
    rw [addCompG_zero_apply, Pi.sub_apply, addCompPowG_zero, addCompPowG_zero] at this
    rw [this]; simp [DrinfeldData.phiCoeffsG]
  refine ⟨d * Q 0, endDiffs_mul hd ⟨Q, hQ, rfl⟩, i, j, hij, ?_⟩
  rw [← hα]
  have hQ0 : Q 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hα
    exact theta_pow_sub_ne_zero_G hij hα.symm
  field_simp
end EndRing
theorem addSubst_sum_arg {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ} (a : ℕ → C)
    {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) a (∑ i ∈ s, g i) = ∑ i ∈ s, addSubst (Fintype.card Fq) a (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext μ
    simp only [Finset.sum_empty, addSubst]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), map_zero, mul_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, addSubst_add_arg, ih]

section SettingN
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

theorem expVal_zero_N (φ : DrinfeldData Fq K) : φ.expVal 0 = 0 := by
  have hq : φ.Q0 ≠ 0 := by have := φ.two_le_Q0G; omega
  simp [DrinfeldData.expVal, addConst, zero_pow (pow_ne_zero _ hq)]

theorem expVal_sub_N (φ : DrinfeldData Fq K) (hs : φ.s = 1) (u v : K) :
    φ.expVal (u - v) = φ.expVal u - φ.expVal v := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have h := u3_expVal_add φ hs (u - v) v
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem addConst_funCoeff_N (φ : DrinfeldData Fq K) (hs : φ.s = 1) (m : ℕ) (c : K) :
    addConst (Fintype.card Fq) (φ.funCoeff m) c = φ.expVal ((theta Fq K)⁻¹ ^ (m + 1) * c) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  rw [funCoeff_eq_scaled φ hs]
  simp only [addConst, DrinfeldData.expVal, hQ, mul_pow, mul_assoc]

/-- Evaluated morphism identity: `∑ b_i e_φ(u)^{q^i} = e_ψ(b_0 u)` as a finite sum. -/
theorem eval_expVal_finite {φ ψ : DrinfeldData Fq K} {b : ℕ → K} (hb : IsMorphG φ ψ b)
    {A : ℕ} (hbs : ∀ i, A < i → b i = 0) (u : K) :
    ∑ i ∈ Finset.range (A + 1), b i * φ.expVal u ^ (Fintype.card Fq ^ i) = ψ.expVal (b 0 * u) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  rw [← IsMorphism.eval_expVal ((isMorphG_iff φ ψ b).1 hb) u]
  rw [tsum_eq_sum]
  intro i hi
  rw [Finset.mem_range, not_lt] at hi
  rw [hbs i (by omega), zero_mul]

variable (Fq) in
/-- The total series `C(∑' a_m c^{q^m}) + a(f)` of an argument `ξ = c + f` (setting (N)). -/
def Tot (a : ℕ → K) (x : FormalArg K n) : MvPowerSeries (Fin n) K :=
  MvPowerSeries.C (addConst (Fintype.card Fq) a x.c) + addSubst (Fintype.card Fq) a x.f

theorem Tot_pow (a : ℕ → K) (x : FormalArg K n) (i : ℕ) :
    Tot Fq a x ^ (Fintype.card Fq ^ i) =
      MvPowerSeries.C (addConst (Fintype.card Fq) a x.c ^ (Fintype.card Fq ^ i)) +
        addSubst (Fintype.card Fq) a x.f ^ (Fintype.card Fq ^ i) := by
  rw [Tot, add_pow_card_pow_MvPS Fq, map_pow]

theorem Tot_rel (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n) (m : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1), MvPowerSeries.C (φ.phiCoeffsG i) *
        Tot Fq (φ.funCoeff m) x ^ (Fintype.card Fq ^ i) =
      match m with
      | 0 => Tot Fq φ.expCoeff x
      | m + 1 => Tot Fq (φ.funCoeff m) x := by
  have hθ : theta Fq K ≠ 0 := by
    intro h
    have : algebraMap (RatFunc Fq) K RatFunc.X = algebraMap (RatFunc Fq) K 0 := by
      rw [map_zero]; exact h
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) K).injective this)
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  have hf := addSubst_funCoeff_rel φ hs x.f_zero m
  simp only [Tot_pow, mul_add, Finset.sum_add_distrib, ← map_mul, ← map_sum]
  have hc : ∑ i ∈ Finset.range (φ.r + 1),
      φ.phiCoeffsG i * addConst (Fintype.card Fq) (φ.funCoeff m) x.c ^ (Fintype.card Fq ^ i) =
      φ.expVal (theta Fq K * ((theta Fq K)⁻¹ ^ (m + 1) * x.c)) := by
    rw [addConst_funCoeff_N φ hs]
    exact eval_expVal_finite ⟨hs, hs, ⟨φ.r, phiCoeffsG_support φ⟩, rfl⟩ (phiCoeffsG_support φ) _
  rw [hc, hf]
  rcases m with _ | m
  · simp only [Tot, zero_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul,
      DrinfeldData.expVal, hQ]
  · simp only [Tot]
    rw [addConst_funCoeff_N φ hs]
    congr 3
    rw [pow_succ]
    field_simp

theorem Tot_isog {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (x : FormalArg K n) (m : ℕ) :
    Tot Fq (ψ.funCoeff m) (x.smul (P 0)) =
      ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i) *
        Tot Fq (φ.funCoeff m) x ^ (Fintype.card Fq ^ i) := by
  have hf : (x.smul (P 0)).f = MvPowerSeries.C (P 0) * x.f := by
    simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
  simp only [Tot_pow, mul_add, Finset.sum_add_distrib, ← map_mul, ← map_sum]
  rw [Tot, hf, addSubst_funCoeff_isog hP hPs x.f_zero, addConst_funCoeff_N φ hP.1,
    addConst_funCoeff_N ψ hP.2.1, eval_expVal_finite hP hPs]
  congr 3
  simp only [FormalArg.smul]; ring

theorem Tot_shift (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n) {i j : ℕ}
    (hij : i < j) {m : ℕ} (hm : j ≤ m) :
    Tot Fq (φ.funCoeff m) (x.smul (theta Fq K ^ j - theta Fq K ^ i)) =
      Tot Fq (φ.funCoeff (m - j)) x - Tot Fq (φ.funCoeff (m - i)) x := by
  have hθ : theta Fq K ≠ 0 := by
    intro h
    have : algebraMap (RatFunc Fq) K RatFunc.X = algebraMap (RatFunc Fq) K 0 := by
      rw [map_zero]; exact h
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) K).injective this)
  have hf : (x.smul (theta Fq K ^ j - theta Fq K ^ i)).f =
      MvPowerSeries.C (theta Fq K ^ j - theta Fq K ^ i) * x.f := by
    simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
  have h1 : ∀ l, l ≤ m → (theta Fq K)⁻¹ ^ (m + 1) * theta Fq K ^ l =
      (theta Fq K)⁻¹ ^ (m - l + 1) := by
    intro l hl
    rw [show m + 1 = (m - l + 1) + l by omega, pow_add, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hθ, one_pow, mul_one]
  have hc : (theta Fq K)⁻¹ ^ (m + 1) * ((theta Fq K ^ j - theta Fq K ^ i) * x.c) =
      (theta Fq K)⁻¹ ^ (m - j + 1) * x.c - (theta Fq K)⁻¹ ^ (m - i + 1) * x.c := by
    rw [← h1 j hm, ← h1 i (by omega)]; ring
  simp only [Tot]
  rw [hf, addSubst_funCoeff_shift φ hs x.f hij hm, addConst_funCoeff_N φ hs,
    addConst_funCoeff_N φ hs, addConst_funCoeff_N φ hs]
  simp only [FormalArg.smul]
  rw [hc, expVal_sub_N φ hs, map_sub]
  ring

theorem Tot_lin (φ : DrinfeldData Fq K) (hs : φ.s = 1) {k : ℕ} (e : Fin k → K)
    (x : Fin k → FormalArg K n) (m : ℕ) :
    Tot Fq (φ.funCoeff m) (FormalArg.lin e x) =
      ∑ i, Tot Fq (φ.funCoeff m) ((x i).smul (e i)) := by
  simp only [Tot, Finset.sum_add_distrib, ← map_sum, FormalArg.lin, FormalArg.smul,
    addSubst_sum_arg, addConst_funCoeff_N φ hs]
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  congr 2
  rw [Finset.mul_sum]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp [expVal_zero_N]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, u3_expVal_add φ hs, ih]

end SettingN
section SettingN2
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]

theorem funColAt_arith_eq (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n)
    (a : Fin len) (j : Fin φ.r) :
    funColAt arithEv1 𝔭 φ len x (a, j) =
      HsV Fq 𝔭 (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) x)) a (j.1 + 1) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  ext b
  simp only [funColAt, HsV, PowerSeries.coeff_mk, hQ, valAt, Tot, ιL, arithEv1, map_add,
    RingHom.comp_apply]
  congr 3

theorem VN_rel (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n) (m : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1), ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG i)) *
        (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) x)) m ^ (Fintype.card Fq ^ i) =
      (match m with
        | 0 => ιL 𝔭 (Tot Fq φ.expCoeff x)
        | m + 1 => (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) x)) m) := by
  have h := congrArg (ιL 𝔭) (Tot_rel φ hs x m)
  simp only [map_sum, map_mul, map_pow] at h
  rw [h]
  rcases m with _ | m <;> rfl

theorem HsN_mem (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (HsV Fq 𝔭 (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) x)) a k) : LaurentSeries _) ∈
        IntermediateField.adjoin (RatFunc (LL K n 𝔭))
          (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
            (funColAt arithEv1 𝔭 φ len x j) : LaurentSeries (LL K n 𝔭))) := by
  refine HsV_mem 𝔭 φ.r_pos (fun i => ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG i))) _ _
    (VN_rel 𝔭 φ hs x) ?_ len _ ?_
  · intro h
    have := ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := K))).injective
      (h.trans (map_zero _).symm)
    exact phiCoeffsG_top φ this
  · intro a ha j hj
    apply IntermediateField.subset_adjoin
    exact ⟨(⟨a, ha⟩, ⟨j, hj⟩), by simp only [funColAt_arith_eq 𝔭 φ hs]⟩

theorem isog_func_forward {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P)
    (len : ℕ) (x : FormalArg K n) (j : Fin len × Fin ψ.r) :
    (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (funColAt arithEv1 𝔭 ψ len (x.smul (P 0)) j) :
        LaurentSeries (LL K n 𝔭)) ∈
      IntermediateField.adjoin (RatFunc (LL K n 𝔭))
        (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
          (funColAt arithEv1 𝔭 φ len x j) : LaurentSeries (LL K n 𝔭))) := by
  obtain ⟨hφs, hψs, ⟨NP, hNP⟩, -⟩ := id hP
  obtain ⟨a, j⟩ := j
  rw [funColAt_arith_eq 𝔭 ψ hψs, HsV_forward 𝔭 (fun i => ιL 𝔭 (MvPowerSeries.C (P i))) _ _
    (fun m => by
      have := congrArg (ιL 𝔭) (Tot_isog hP hNP x m)
      simpa only [map_sum, map_mul, map_pow] using this), map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul]
  exact mul_mem (ofPS_C_mem 𝔭 _ _) (HsN_mem 𝔭 φ hφs len x a a.2 _ (by omega))

theorem HsN_mem_shift (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n)
    {i j : ℕ} (hij : i < j) :
    ∀ a < len, ∀ k, 1 ≤ k →
      (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (HsV Fq 𝔭 (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) x)) a k) : LaurentSeries _) ∈
        IntermediateField.adjoin (RatFunc (LL K n 𝔭))
          (Set.range fun j' => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
            (funColAt arithEv1 𝔭 φ len (x.smul (theta Fq K ^ j - theta Fq K ^ i)) j') :
              LaurentSeries (LL K n 𝔭))) :=
  HsV_shift_mem 𝔭 _ _ hij (fun m hm => by
      simp only [Tot_shift φ hs x hij hm, map_sub]) len _
    (HsN_mem 𝔭 φ hs len _)

end SettingN2

/-! #### Proofs of the PhaseCJoint leaves `towerAt_div_*` and `endpoints_indep_*` (opus-c5)

They need the wave-2 helpers above, so they are proved here under the names `*_proof`
(the statements are identical to those in `PhaseCJoint.lean`). -/

section TowerEndpointProofs
omit [Fintype Fq] in
theorem algebraMap_LL_eq_ιL {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (z : C) :
    algebraMap C (LL C n 𝔭) z = ιL 𝔭 (MvPowerSeries.C z) := rfl

theorem towerAt_div_rel_proof {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq C) (hs : ψ.s = 1) (x : FormalArg C n) :
    (∑ j ∈ Finset.range (ψ.r + 1), algebraMap C (LL C n 𝔭) (ψ.phiCoeffsG j) *
        towerAt relEv1 𝔭 ψ x 0 ^ (Fintype.card Fq ^ j) = valAt relEv1 𝔭 ψ.Q0 ψ.expCoeff x) ∧
    ∀ b, ∑ j ∈ Finset.range (ψ.r + 1), algebraMap C (LL C n 𝔭) (ψ.phiCoeffsG j) *
        towerAt relEv1 𝔭 ψ x (b + 1) ^ (Fintype.card Fq ^ j) = towerAt relEv1 𝔭 ψ x b := by
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  have key : ∀ m, ∑ j ∈ Finset.range (ψ.r + 1), algebraMap C (LL C n 𝔭) (ψ.phiCoeffsG j) *
      towerAt relEv1 𝔭 ψ x m ^ (Fintype.card Fq ^ j) =
      ιL 𝔭 (∑ i ∈ Finset.range (ψ.r + 1), MvPowerSeries.C (ψ.phiCoeffsG i) *
        (addSubst (Fintype.card Fq) (ψ.funCoeff m) x.f) ^ (Fintype.card Fq ^ i)) := by
    intro m
    simp only [map_sum, map_mul, map_pow, towerAt, valAt_relEv1, hQ, algebraMap_LL_eq_ιL]
  refine ⟨?_, fun b => ?_⟩
  · rw [key, addSubst_funCoeff_rel ψ hs x.f_zero 0, valAt_relEv1, hQ]
  · rw [key, addSubst_funCoeff_rel ψ hs x.f_zero (b + 1)]
    simp only [towerAt, valAt_relEv1, hQ]

theorem towerAt_div_arith_proof {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) (x : FormalArg K n) :
    (∑ j ∈ Finset.range (ψ.r + 1), algebraMap K (LL K n 𝔭) (ψ.phiCoeffsG j) *
        towerAt arithEv1 𝔭 ψ x 0 ^ (Fintype.card Fq ^ j) = valAt arithEv1 𝔭 ψ.Q0 ψ.expCoeff x) ∧
    ∀ b, ∑ j ∈ Finset.range (ψ.r + 1), algebraMap K (LL K n 𝔭) (ψ.phiCoeffsG j) *
        towerAt arithEv1 𝔭 ψ x (b + 1) ^ (Fintype.card Fq ^ j) = towerAt arithEv1 𝔭 ψ x b := by
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  have hval : ∀ a : ℕ → K, valAt arithEv1 𝔭 ψ.Q0 a x = ιL 𝔭 (Tot Fq a x) := by
    intro a
    simp only [valAt, Tot, ιL, arithEv1, hQ, map_add, RingHom.comp_apply]
    rfl
  have key : ∀ m, ∑ j ∈ Finset.range (ψ.r + 1), algebraMap K (LL K n 𝔭) (ψ.phiCoeffsG j) *
      towerAt arithEv1 𝔭 ψ x m ^ (Fintype.card Fq ^ j) =
      ιL 𝔭 (∑ i ∈ Finset.range (ψ.r + 1), MvPowerSeries.C (ψ.phiCoeffsG i) *
        Tot Fq (ψ.funCoeff m) x ^ (Fintype.card Fq ^ i)) := by
    intro m
    simp only [map_sum, map_mul, map_pow, towerAt, hval, algebraMap_LL_eq_ιL]
  refine ⟨?_, fun b => ?_⟩
  · rw [key, Tot_rel ψ hs x 0, hval]
  · rw [key, Tot_rel ψ hs x (b + 1)]
    simp only [towerAt, hval]
section EndpointsProof
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}

/-- `a(g) = g · u` with `u` a unit when `a 0 ≠ 0` and `g(0) = 0`; hence `a(g) ∈ I → g ∈ I`. -/
theorem mem_of_addSubst_mem (a : ℕ → C) (ha : a 0 ≠ 0) {g : MvPowerSeries (Fin n) C}
    (hg : MvPowerSeries.constantCoeff g = 0) (I : Ideal (MvPowerSeries (Fin n) C))
    (h : addSubst (Fintype.card Fq) a g ∈ I) : g ∈ I := by
  set q := Fintype.card Fq
  have hq : 2 ≤ q := two_le_card_G
  let u : MvPowerSeries (Fin n) C := fun μ =>
    ∑ m ∈ Finset.range (μ.degree + 1), a m * MvPowerSeries.coeff μ (g ^ (q ^ m - 1))
  have hpart : ∀ D (μ : Fin n →₀ ℕ), μ.degree ≤ D → MvPowerSeries.coeff μ u =
      MvPowerSeries.coeff μ (∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.C (a m) * g ^ (q ^ m - 1)) := by
    intro D μ hμ
    show u μ = _
    simp only [u, map_sum, MvPowerSeries.coeff_C_mul]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    rw [MvPowerSeries.coeff_of_lt_order, mul_zero]
    refine lt_of_lt_of_le ?_ (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hg)
    have := Nat.lt_pow_self (n := m) (show 1 < q by omega)
    exact_mod_cast (show μ.degree < q ^ m - 1 by omega)
  have hmul : g * u = addSubst q a g := by
    ext μ
    set D := μ.degree
    set U := ∑ m ∈ Finset.range (D + 1), MvPowerSeries.C (a m) * g ^ (q ^ m - 1)
    have h1 : MvPowerSeries.coeff μ (g * u) = MvPowerSeries.coeff μ (g * U) := by
      rw [← sub_eq_zero, ← map_sub, ← mul_sub]
      apply MvPowerSeries.coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (le_trans le_add_self MvPowerSeries.le_order_mul)
      have hord : ((D + 1 : ℕ) : ℕ∞) ≤ (u - U).order :=
        MvPowerSeries.nat_le_order fun d hd => by rw [map_sub, hpart D d (by omega), sub_self]
      exact lt_of_lt_of_le (by exact_mod_cast (show D < D + 1 by omega)) hord
    have h2 : g * U = ∑ m ∈ Finset.range (D + 1), MvPowerSeries.C (a m) * g ^ (q ^ m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel this]
    rw [h1, h2, coeff_addSubst_eq_partial a hg D le_rfl]
  have hu : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    show u 0 ≠ 0
    have h0 : (0 : Fin n →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    simpa [u, h0] using ha
  rw [← hmul] at h
  exact (Ideal.mul_unit_mem_iff_mem I hu).1 h

theorem constantCoeff_addSubst (a : ℕ → C) {g : MvPowerSeries (Fin n) C}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    MvPowerSeries.constantCoeff (addSubst (Fintype.card Fq) a g) = 0 := by
  show addSubst _ a g 0 = 0
  simp [addSubst, hg]

theorem constantCoeff_eq_zero_of_mem_prime (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    {z : MvPowerSeries (Fin n) C} (hz : z ∈ 𝔭) : MvPowerSeries.constantCoeff z = 0 := by
  by_contra h
  have hu : IsUnit z := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)
  exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ hz hu)

theorem mem_of_ιL_eq_zero (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    {z : MvPowerSeries (Fin n) C} (hz : ιL 𝔭 z = 0) : z ∈ 𝔭 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (IsFractionRing.injective (SS C n 𝔭) (LL C n 𝔭)) (by simpa [ιL] using hz)

theorem evalAdd_eq_sum {Ω : Type*} [Field Ω] [Algebra C Ω] {b : ℕ → C} {A : ℕ}
    (hb : ∀ i, A < i → b i = 0) (v : Ω) :
    evalAdd (Fintype.card Fq) b v =
      ∑ i ∈ Finset.range (A + 1), algebraMap C Ω (b i) * v ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hi (by rw [hb i (by omega), map_zero, zero_mul])

/-- `P(e_ψ(g)) = e_ψ(dP · g)` formally, for an endomorphism `P`. -/
theorem addSubst_expCoeff_endo {ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG ψ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) {g : MvPowerSeries (Fin n) C}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i) *
        (addSubst (Fintype.card Fq) ψ.expCoeff g) ^ (Fintype.card Fq ^ i) =
      addSubst (Fintype.card Fq) ψ.expCoeff (MvPowerSeries.C (P 0) * g) := by
  rw [← addSubst_addCompG hPs hg, IsMorphG.addCompG_expCoeff hP, addSubst_smul_arg]


theorem endField_smul_toS {ψ : DrinfeldData Fq C} (𝔭 : Ideal (MvPowerSeries (Fin n) C))
    (d : endField ψ) (x : FormalArg C n) :
    d • x.toS 𝔭 = algebraMap C (SS C n 𝔭) ((d : C) * x.c) +
      Ideal.Quotient.mk 𝔭 (MvPowerSeries.C (d : C) * x.f) := by
  show (d : C) • x.toS 𝔭 = _
  rw [FormalArg.toS, smul_add]
  congr 1
  · have h := map_smul (Ideal.Quotient.mkₐ C 𝔭) (d : C) (MvPowerSeries.C x.c)
    rw [MvPowerSeries.smul_eq_C_mul, ← map_mul] at h
    exact h.symm
  · have h := map_smul (Ideal.Quotient.mkₐ C 𝔭) (d : C) x.f
    rw [MvPowerSeries.smul_eq_C_mul] at h
    exact h.symm

theorem endpoints_indep_rel_proof (ψ : DrinfeldData Fq C) (hs : ψ.s = 1)
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] {d : ℕ} (y : Fin d → FormalArg C n)
    (hc : ∀ k, (y k).c = 0)
    (hind : LinearIndependent (endField ψ) (fun k => (y k).toS 𝔭))
    (e : Fin d → ℕ → C) (he : ∀ k, IsMorphG ψ ψ (e k))
    (hrel : ∑ k, evalAdd (Fintype.card Fq) (e k) (valAt relEv1 𝔭 ψ.Q0 ψ.expCoeff (y k)) =
      (0 : LL C n 𝔭)) :
    ∀ k, e k = 0 := by
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  choose A hA using fun k => (he k).2.2.1
  have hterm : ∀ k, evalAdd (Fintype.card Fq) (e k) (valAt relEv1 𝔭 ψ.Q0 ψ.expCoeff (y k)) =
      ιL 𝔭 (addSubst (Fintype.card Fq) ψ.expCoeff (MvPowerSeries.C (e k 0) * (y k).f)) := by
    intro k
    rw [evalAdd_eq_sum (hA k), valAt_relEv1, hQ,
      ← addSubst_expCoeff_endo (he k) (hA k) (y k).f_zero]
    simp only [map_sum, map_mul, map_pow]
    rfl
  simp only [hterm, ← map_sum, ← addSubst_sum_arg] at hrel
  have hF := mem_of_addSubst_mem ψ.expCoeff (by simp [DrinfeldData.expCoeff])
    (by simp [map_sum, (y _).f_zero]) 𝔭 (mem_of_ιL_eq_zero 𝔭 hrel)
  have hdiff : ∀ k, e k 0 ∈ endField ψ := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨e k, he k, rfl⟩
  have h0 := Fintype.linearIndependent_iff.1 hind (fun k => ⟨e k 0, hdiff k⟩) (by
    simp only [endField_smul_toS, hc, mul_zero, map_zero, zero_add]
    rw [← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hF)
  intro k
  by_contra hne
  exact IsMorphG.coeff_zero_ne_zero (he k) hne (congrArg Subtype.val (h0 k))

end EndpointsProof

section EndpointsProofN
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

theorem expVal_finset_sum (ψ : DrinfeldData Fq K) (hs : ψ.s = 1) {ι : Type*} (s : Finset ι)
    (u : ι → K) : ψ.expVal (∑ i ∈ s, u i) = ∑ i ∈ s, ψ.expVal (u i) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  induction s using Finset.induction_on with
  | empty => simp [expVal_zero_N]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, u3_expVal_add ψ hs, ih]

theorem endpoints_indep_arith_proof (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] {d : ℕ} (y : Fin d → FormalArg K n)
    (hind : LinearIndependent (endField ψ)
      (fun k => Submodule.Quotient.mk (p := perSpanS ψ 𝔭) ((y k).toS 𝔭)))
    (e : Fin d → ℕ → K) (he : ∀ k, IsMorphG ψ ψ (e k))
    (hrel : ∑ k, evalAdd (Fintype.card Fq) (e k) (valAt arithEv1 𝔭 ψ.Q0 ψ.expCoeff (y k)) =
      (0 : LL K n 𝔭)) :
    ∀ k, e k = 0 := by
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  choose A hA using fun k => (he k).2.2.1
  have hE : ∀ c : K, addConst ψ.Q0 ψ.expCoeff c = ψ.expVal c := fun c => rfl
  have hterm : ∀ k, evalAdd (Fintype.card Fq) (e k) (valAt arithEv1 𝔭 ψ.Q0 ψ.expCoeff (y k)) =
      ιL 𝔭 (MvPowerSeries.C (ψ.expVal (e k 0 * (y k).c)) +
        addSubst (Fintype.card Fq) ψ.expCoeff (MvPowerSeries.C (e k 0) * (y k).f)) := by
    intro k
    have hv : valAt arithEv1 𝔭 ψ.Q0 ψ.expCoeff (y k) =
        ιL 𝔭 (MvPowerSeries.C (ψ.expVal (y k).c) +
          addSubst (Fintype.card Fq) ψ.expCoeff (y k).f) := by
      simp only [valAt, ιL, arithEv1, map_add, RingHom.comp_apply]
      rw [hE, hQ]
      rfl
    rw [evalAdd_eq_sum (hA k), hv, ← addSubst_expCoeff_endo (he k) (hA k) (y k).f_zero,
      ← eval_expVal_finite (he k) (hA k)]
    simp only [map_add, map_sum, map_mul, map_pow]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congrArg (ιL 𝔭) (add_pow_card_pow_MvPS Fq (MvPowerSeries.C (ψ.expVal (y k).c))
      (addSubst (Fintype.card Fq) ψ.expCoeff (y k).f) i)
    simp only [map_add, map_pow] at h1
    rw [h1, mul_add]
    rfl
  simp only [hterm, ← map_sum, Finset.sum_add_distrib, ← addSubst_sum_arg] at hrel
  rw [← expVal_finset_sum ψ hs] at hrel
  set c := ∑ k, e k 0 * (y k).c
  set F := ∑ k, MvPowerSeries.C (e k 0) * (y k).f
  have hZ := mem_of_ιL_eq_zero 𝔭 hrel
  have hc0 : ψ.expVal c = 0 := by
    have := constantCoeff_eq_zero_of_mem_prime 𝔭 hZ
    rwa [map_add, MvPowerSeries.constantCoeff_C,
      constantCoeff_addSubst _ (by simp [F, map_sum, (y _).f_zero]), add_zero] at this
  rw [hc0, map_zero, zero_add] at hZ
  have hF := mem_of_addSubst_mem ψ.expCoeff (by simp [DrinfeldData.expCoeff])
    (by simp [F, map_sum, (y _).f_zero]) 𝔭 hZ
  have hdiff : ∀ k, e k 0 ∈ endField ψ := fun k =>
    IntermediateField.subset_adjoin _ _ ⟨e k, he k, rfl⟩
  have h0 := Fintype.linearIndependent_iff.1 hind (fun k => ⟨e k 0, hdiff k⟩) (by
    have hmk : ∀ v : Fin d → SS K n 𝔭, ∑ i, Submodule.Quotient.mk (p := perSpanS ψ 𝔭) (v i) =
        Submodule.Quotient.mk (∑ i, v i) := fun v => (map_sum (perSpanS ψ 𝔭).mkQ v _).symm
    simp only [← Submodule.Quotient.mk_smul, endField_smul_toS]
    rw [hmk, Finset.sum_add_distrib, ← map_sum, ← map_sum, Ideal.Quotient.eq_zero_iff_mem.2 hF,
      add_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span ⟨c, hc0, rfl⟩))
  intro k
  by_contra hne
  exact IsMorphG.coeff_zero_ne_zero (he k) hne (congrArg Subtype.val (h0 k))

end EndpointsProofN

end TowerEndpointProofs


/-! #### Lemma `isog` (observations): coefficient identities, evaluation, algebraicity
(opus-w2) -/
section ObsGen
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

variable (Fq) in
/-- The Frobenius shift `Z^{q^k} ∘ a`, i.e. `m ↦ a(m-k)^{q^k}` (zero for `m < k`). -/
def frobSh (k : ℕ) (a : ℕ → C) : ℕ → C :=
  addCompG (Fintype.card Fq) (fun i => if i = k then 1 else 0) a

theorem frobSh_apply (k : ℕ) (a : ℕ → C) (m : ℕ) :
    frobSh Fq k a m = if k ≤ m then a (m - k) ^ (Fintype.card Fq ^ k) else 0 := by
  unfold frobSh addCompG
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ k := by rw [Finset.mem_range] at hi; omega
    simp [this]

theorem frobSh_support (k : ℕ) : ∀ i, k < i → (fun i => if i = k then (1 : C) else 0) i = 0 := by
  intro i hi; simp [show i ≠ k by omega]

/-- Frobenius shift of a composite. -/
theorem frobSh_addCompG {P a : ℕ → C} {A : ℕ} (hP : ∀ i, A < i → P i = 0) (k m : ℕ) :
    frobSh Fq k (addCompG (Fintype.card Fq) P a) m =
      ∑ i ∈ Finset.range (A + 1), P i ^ (Fintype.card Fq ^ k) * frobSh Fq (i + k) a m := by
  rw [frobSh_apply]
  simp only [frobSh_apply]
  split_ifs with h
  · rw [addCompG, sum_pow_card_pow_G Fq]
    have e1 : ∀ i ∈ Finset.range (A + 1), P i ^ Fintype.card Fq ^ k *
        (if i + k ≤ m then a (m - (i + k)) ^ Fintype.card Fq ^ (i + k) else 0) =
        if i ≤ m - k then (P i * a (m - k - i) ^ Fintype.card Fq ^ i) ^ Fintype.card Fq ^ k
          else 0 := by
      intro i _
      split_ifs with h1 h2 h2
      · rw [mul_pow, ← pow_mul, ← pow_add, show m - (i + k) = m - k - i by omega]
      · omega
      · omega
      · simp
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
    symm
    -- both sides: sums over `i ≤ min A (m-k)`
    rw [Finset.sum_filter]
    have e2 : ∀ i ∈ Finset.range (m - k + 1),
        (P i * a (m - k - i) ^ Fintype.card Fq ^ i) ^ Fintype.card Fq ^ k =
        if i ≤ A then (P i * a (m - k - i) ^ Fintype.card Fq ^ i) ^ Fintype.card Fq ^ k
          else 0 := by
      intro i _
      split_ifs with h3
      · rfl
      · rw [hP i (by omega), zero_mul, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
    rw [Finset.sum_congr rfl e2, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext i; simp [Finset.mem_filter, Finset.mem_range]; omega
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), mul_zero]

theorem frobSh_mul_pow (k : ℕ) (a : ℕ → C) (d : C) (m : ℕ) :
    frobSh Fq k (fun m => a m * d ^ (Fintype.card Fq ^ m)) m =
      frobSh Fq k a m * d ^ (Fintype.card Fq ^ m) := by
  simp only [frobSh_apply]
  split_ifs with h
  · rw [mul_pow, ← pow_mul, ← pow_add, show m - k + k = m by omega]
  · simp

theorem colCoeff_eq_frobSh (φ : DrinfeldData Fq C) (hs : φ.s = 1) (a j m : ℕ) :
    φ.colCoeff a j m = frobSh Fq (j + 1) φ.expCoeff m *
      ((theta Fq C ^ (Fintype.card Fq ^ m) - theta Fq C) ^ (a + 1))⁻¹ := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  rw [DrinfeldData.colCoeff, frobSh_apply, hQ]
  split_ifs <;> simp [div_eq_mul_inv]

theorem colCoeff_isog {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (a j m : ℕ) :
    ψ.colCoeff a j m * P 0 ^ (Fintype.card Fq ^ m) =
      ∑ i ∈ Finset.range (A + 1), P i ^ (Fintype.card Fq ^ (j + 1)) * φ.colCoeff a (i + j) m := by
  simp only [colCoeff_eq_frobSh ψ hP.2.1, colCoeff_eq_frobSh φ hP.1]
  have he := IsMorphG.addCompG_expCoeff hP
  rw [mul_right_comm, ← frobSh_mul_pow, ← he, frobSh_addCompG hPs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show i + (j + 1) = i + j + 1 by omega]; ring

theorem colCoeff_twist (φ : DrinfeldData Fq C) (hs : φ.s = 1) (a j m : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1), φ.phiCoeffsG i ^ (Fintype.card Fq ^ (j + 1)) *
        φ.colCoeff a (i + j) m = φ.colCoeff a j m * theta Fq C ^ (Fintype.card Fq ^ m) := by
  simp only [colCoeff_eq_frobSh φ hs]
  rw [mul_right_comm, ← frobSh_mul_pow, ← phiCoeffsG_expCoeff_functional φ hs,
    frobSh_addCompG (phiCoeffsG_support φ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show i + (j + 1) = i + j + 1 by omega]; ring

theorem colCoeff_theta_succ (φ : DrinfeldData Fq C) (hs : φ.s = 1) (a j m : ℕ) :
    φ.colCoeff (a + 1) j m * theta Fq C ^ (Fintype.card Fq ^ m) =
      theta Fq C * φ.colCoeff (a + 1) j m + φ.colCoeff a j m := by
  simp only [colCoeff_eq_frobSh φ hs, frobSh_apply]
  split_ifs with h
  · have hD : theta Fq C ^ (Fintype.card Fq ^ m) - theta Fq C ≠ 0 :=
      theta_pow_sub_theta_ne_zero_G (Nat.one_lt_pow (by omega) (by have := two_le_card_G (Fq := Fq); omega))
    field_simp
    ring
  · simp

theorem colCoeff_theta_zero (φ : DrinfeldData Fq C) (hs : φ.s = 1) (j m : ℕ) :
    φ.colCoeff 0 j m * theta Fq C ^ (Fintype.card Fq ^ m) =
      theta Fq C * φ.colCoeff 0 j m + frobSh Fq (j + 1) φ.expCoeff m := by
  simp only [colCoeff_eq_frobSh φ hs, frobSh_apply]
  split_ifs with h
  · have hD : theta Fq C ^ (Fintype.card Fq ^ m) - theta Fq C ≠ 0 :=
      theta_pow_sub_theta_ne_zero_G (Nat.one_lt_pow (by omega) (by have := two_le_card_G (Fq := Fq); omega))
    field_simp
    ring
  · simp

end ObsGen

section ObsN
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

/-- The `q^k`-power Frobenius as a continuous ring endomorphism. -/
theorem exists_frobQ (k : ℕ) : ∃ fr : K →+* K, ∀ x, fr x = x ^ (Fintype.card Fq ^ k) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP K (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar K (ringChar Fq) := ExpChar.prime hp
  refine ⟨iterateFrobenius K (ringChar Fq) (n' * k), fun x => ?_⟩
  rw [iterateFrobenius_def, hq, pow_mul]

theorem hasSum_frobSh {a : ℕ → K} {c : K} (ha : Summable fun m => a m * c ^ (Fintype.card Fq ^ m))
    (k : ℕ) :
    HasSum (fun m => frobSh Fq k a m * c ^ (Fintype.card Fq ^ m))
      (addConst (Fintype.card Fq) a c ^ (Fintype.card Fq ^ k)) := by
  obtain ⟨fr, hfr⟩ := exists_frobQ (Fq := Fq) (K := K) k
  have hc : Continuous fr := by
    have : (fr : K → K) = fun x => x ^ (Fintype.card Fq ^ k) := funext hfr
    rw [this]; exact continuous_pow _
  have h1 := ha.hasSum.map fr hc
  rw [← (hasSum_nat_add_iff' k)]
  have hz : ∑ i ∈ Finset.range k, frobSh Fq k a i * c ^ (Fintype.card Fq ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi; rw [frobSh_apply, if_neg (by omega), zero_mul]
  rw [hz, sub_zero, addConst, ← hfr]
  refine h1.congr_fun fun m => ?_
  simp only [Function.comp_apply, hfr, frobSh_apply, if_pos (show k ≤ m + k by omega),
    Nat.add_sub_cancel, mul_pow, ← pow_mul, ← pow_add, Nat.add_comm k m]

theorem hasSum_addCompG {P a : ℕ → K} {A : ℕ} (hP : ∀ i, A < i → P i = 0) {c : K}
    (ha : Summable fun m => a m * c ^ (Fintype.card Fq ^ m)) :
    HasSum (fun m => addCompG (Fintype.card Fq) P a m * c ^ (Fintype.card Fq ^ m))
      (∑ i ∈ Finset.range (A + 1), P i * addConst (Fintype.card Fq) a c ^ (Fintype.card Fq ^ i)) := by
  have h := hasSum_sum (s := Finset.range (A + 1)) fun i _ => (hasSum_frobSh ha i).mul_left (P i)
  refine h.congr_fun fun m => ?_
  have := frobSh_addCompG (Fq := Fq) (a := fun m => a m) hP 0 m
  simp only [pow_zero, pow_one, Nat.add_zero] at this
  have h0 : frobSh Fq 0 (addCompG (Fintype.card Fq) P a) m = addCompG (Fintype.card Fq) P a m := by
    rw [frobSh_apply, if_pos (Nat.zero_le _)]; simp
  rw [h0] at this
  rw [this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem addSubst_const_mul {C : Type*} [Field C] (a : ℕ → C) (d : C) (g : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) (fun m => d * a m) g = MvPowerSeries.C d * addSubst (Fintype.card Fq) a g := by
  funext μ
  show _ = MvPowerSeries.coeff μ (MvPowerSeries.C d * addSubst (Fintype.card Fq) a g)
  rw [MvPowerSeries.coeff_C_mul]
  change _ = d * (∑ m ∈ Finset.range (μ.degree + 1), a m * MvPowerSeries.coeff μ (g ^ (Fintype.card Fq ^ m)))
  simp only [addSubst, Finset.mul_sum, mul_assoc]

theorem addSubst_sum_coeff {C : Type*} [Field C] {ι : Type*} (s : Finset ι) (a : ι → ℕ → C)
    (g : MvPowerSeries (Fin n) C) :
    addSubst (Fintype.card Fq) (fun m => ∑ i ∈ s, a i m) g =
      ∑ i ∈ s, addSubst (Fintype.card Fq) (a i) g := by
  funext μ
  show _ = MvPowerSeries.coeff μ (∑ i ∈ s, addSubst (Fintype.card Fq) (a i) g)
  rw [map_sum]
  simp only [addSubst, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem Tot_const_mul (d : K) (a : ℕ → K) (x : FormalArg K n) :
    Tot Fq (fun m => d * a m) x = (MvPowerSeries.C d : MvPowerSeries (Fin n) K) * Tot Fq a x := by
  rw [Tot, Tot, addSubst_const_mul, mul_add, addConst, addConst]
  simp only [mul_assoc, tsum_mul_left, map_mul]

theorem Tot_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → K) (x : FormalArg K n)
    (h : ∀ i ∈ s, Summable fun m => a i m * x.c ^ (Fintype.card Fq ^ m)) :
    Tot Fq (fun m => ∑ i ∈ s, a i m) x = ∑ i ∈ s, Tot Fq (a i) x := by
  simp only [Tot, Finset.sum_add_distrib, addSubst_sum_coeff, ← map_sum]
  congr 2
  unfold addConst
  simp only [Finset.sum_mul]
  exact (hasSum_sum fun i hi => (h i hi).hasSum).tsum_eq

theorem Tot_smul_arg (a : ℕ → K) (d : K) (x : FormalArg K n) :
    Tot Fq a (x.smul d) = Tot Fq (fun m => a m * d ^ (Fintype.card Fq ^ m)) x := by
  have hf : (x.smul d).f = MvPowerSeries.C d * x.f := by
    simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
  rw [Tot, Tot, hf, addSubst_smul_arg]
  simp only [addConst, FormalArg.smul, mul_pow, mul_assoc]

theorem Tot_addCompG {P a : ℕ → K} {A : ℕ} (hP : ∀ i, A < i → P i = 0) (x : FormalArg K n)
    (ha : Summable fun m => a m * x.c ^ (Fintype.card Fq ^ m)) :
    Tot Fq (addCompG (Fintype.card Fq) P a) x =
      ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i) * Tot Fq a x ^ (Fintype.card Fq ^ i) := by
  simp only [Tot_pow, mul_add, Finset.sum_add_distrib, ← map_mul, ← map_sum]
  rw [Tot, addSubst_addCompG hP x.f_zero, addConst, (hasSum_addCompG hP ha).tsum_eq]

theorem Tot_frobSh (k : ℕ) {a : ℕ → K} (x : FormalArg K n)
    (ha : Summable fun m => a m * x.c ^ (Fintype.card Fq ^ m)) :
    Tot Fq (frobSh Fq k a) x = Tot Fq a x ^ (Fintype.card Fq ^ k) := by
  rw [frobSh, Tot_addCompG (frobSh_support k) x ha, Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk

theorem Tot_sub_arg (a : ℕ → K) (d₁ d₂ : K) (x : FormalArg K n)
    (h₁ : Summable fun m => a m * (d₁ * x.c) ^ (Fintype.card Fq ^ m))
    (h₂ : Summable fun m => a m * (d₂ * x.c) ^ (Fintype.card Fq ^ m)) :
    Tot Fq a (x.smul (d₁ - d₂)) = Tot Fq a (x.smul d₁) - Tot Fq a (x.smul d₂) := by
  have hf : ∀ d : K, (x.smul d).f = MvPowerSeries.C d * x.f := by
    intro d; simp [FormalArg.smul, MvPowerSeries.algebraMap_apply]
  have hpow : ∀ m, ((d₁ - d₂) * x.c) ^ (Fintype.card Fq ^ m) =
      (d₁ * x.c) ^ (Fintype.card Fq ^ m) - (d₂ * x.c) ^ (Fintype.card Fq ^ m) := by
    intro m
    have : CharP K (ringChar Fq) := charP_ringChar_G (Fq := Fq)
    have : CharP Fq (ringChar Fq) := ringChar.charP Fq
    obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
    have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
    rw [hq, ← pow_mul, sub_mul]
    exact sub_pow_char_pow (d₁ * x.c) (d₂ * x.c) _
  rw [Tot, Tot, Tot, hf, hf, hf, map_sub, sub_mul, addSubst_sub_arg]
  have hc : ∀ d : K, (x.smul d).c = d * x.c := fun d => rfl
  rw [hc, hc, hc, addConst, addConst, addConst]
  simp only [hpow, mul_sub]
  rw [h₁.tsum_sub h₂, map_sub]
  ring

variable (Fq) in
/-- Entire coefficient sequences: summable additive series at every point. -/
def EntG (a : ℕ → K) : Prop := ∀ z : K, Summable fun m => a m * z ^ (Fintype.card Fq ^ m)

theorem EntG.const_mul {a : ℕ → K} (ha : EntG Fq a) (d : K) : EntG Fq (fun m => d * a m) :=
  fun z => ((ha z).mul_left d).congr fun m => by ring

theorem EntG.sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → K} (ha : ∀ i ∈ s, EntG Fq (a i)) :
    EntG Fq (fun m => ∑ i ∈ s, a i m) :=
  fun z => (summable_sum fun i hi => ha i hi z).congr fun m => by rw [Finset.sum_mul]

theorem EntG.mul_pow {a : ℕ → K} (ha : EntG Fq a) (d : K) :
    EntG Fq (fun m => a m * d ^ (Fintype.card Fq ^ m)) :=
  fun z => (ha (d * z)).congr fun m => by rw [_root_.mul_pow, mul_assoc]

theorem EntG.frobSh {a : ℕ → K} (ha : EntG Fq a) (k : ℕ) : EntG Fq (frobSh Fq k a) :=
  fun z => (hasSum_frobSh (ha z) k).summable

theorem EntG_expCoeff (φ : DrinfeldData Fq K) (hs : φ.s = 1) : EntG Fq φ.expCoeff := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  obtain ⟨C, hC⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  intro z
  have := DrinfeldData.summable_addConst_of_growth φ.two_le_Q0G φ.r_pos hC z
  simpa only [hQ] using this

theorem EntG_colCoeff (φ : DrinfeldData Fq K) (hs : φ.s = 1) (a j : ℕ) :
    EntG Fq (φ.colCoeff a j) := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_colCoeff (φ := φ) a j
  intro z
  have := DrinfeldData.summable_addConst_of_growth (φ.two_le_Q0G) φ.r_pos hC z
  simpa only [hQ] using this

theorem EntG_inputCoeff : EntG Fq (DrinfeldData.inputCoeff : ℕ → K) := by
  intro z
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  simp [DrinfeldData.inputCoeff, show m ≠ 0 by simpa using hm]

theorem Tot_add' {a b : ℕ → K} (x : FormalArg K n)
    (ha : Summable fun m => a m * x.c ^ (Fintype.card Fq ^ m))
    (hb : Summable fun m => b m * x.c ^ (Fintype.card Fq ^ m)) :
    Tot Fq (fun m => a m + b m) x = Tot Fq a x + Tot Fq b x := by
  have := Tot_sum (Fq := Fq) (Finset.univ : Finset (Fin 2)) (fun i => ![a, b] i) x
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem Tot_input_smul (d : K) (x : FormalArg K n) :
    Tot Fq DrinfeldData.inputCoeff (x.smul d) =
      MvPowerSeries.C d * Tot Fq DrinfeldData.inputCoeff x := by
  rw [Tot_smul_arg, ← Tot_const_mul]
  congr 1; funext m
  by_cases hm : m = 0 <;> simp [DrinfeldData.inputCoeff, hm]

theorem Tot_expCoeff_isog {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (x : FormalArg K n) :
    Tot Fq ψ.expCoeff (x.smul (P 0)) =
      ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i) * Tot Fq φ.expCoeff x ^ (Fintype.card Fq ^ i) := by
  rw [Tot_smul_arg, ← IsMorphG.addCompG_expCoeff hP]
  exact Tot_addCompG hPs x (EntG_expCoeff φ hP.1 x.c)

theorem Tot_colCoeff_isog {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P)
    {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (x : FormalArg K n) (a j : ℕ) :
    Tot Fq (ψ.colCoeff a j) (x.smul (P 0)) =
      ∑ i ∈ Finset.range (A + 1), MvPowerSeries.C (P i ^ (Fintype.card Fq ^ (j + 1))) *
        Tot Fq (φ.colCoeff a (i + j)) x := by
  rw [Tot_smul_arg]
  rw [show (fun m => ψ.colCoeff a j m * P 0 ^ (Fintype.card Fq ^ m)) = fun m =>
      ∑ i ∈ Finset.range (A + 1), P i ^ (Fintype.card Fq ^ (j + 1)) * φ.colCoeff a (i + j) m from
    funext (colCoeff_isog hP hPs a j)]
  rw [Tot_sum _ _ _ (fun i _ => (EntG_colCoeff φ hP.1 a (i + j)).const_mul _ x.c)]
  simp only [Tot_const_mul]

theorem Tot_colCoeff_twist (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n) (a j : ℕ) :
    ∑ i ∈ Finset.range (φ.r + 1), MvPowerSeries.C (φ.phiCoeffsG i ^ (Fintype.card Fq ^ (j + 1))) *
        Tot Fq (φ.colCoeff a (i + j)) x = Tot Fq (φ.colCoeff a j) (x.smul (theta Fq K)) := by
  rw [Tot_smul_arg]
  rw [show (fun m => φ.colCoeff a j m * theta Fq K ^ (Fintype.card Fq ^ m)) = fun m =>
      ∑ i ∈ Finset.range (φ.r + 1), φ.phiCoeffsG i ^ (Fintype.card Fq ^ (j + 1)) *
        φ.colCoeff a (i + j) m from funext fun m => (colCoeff_twist φ hs a j m).symm]
  rw [Tot_sum _ _ _ (fun i _ => (EntG_colCoeff φ hs a (i + j)).const_mul _ x.c)]
  simp only [Tot_const_mul]

theorem Tot_colCoeff_theta_succ (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n)
    (a j : ℕ) :
    Tot Fq (φ.colCoeff (a + 1) j) (x.smul (theta Fq K)) =
      MvPowerSeries.C (theta Fq K) * Tot Fq (φ.colCoeff (a + 1) j) x + Tot Fq (φ.colCoeff a j) x := by
  rw [Tot_smul_arg, show (fun m => φ.colCoeff (a + 1) j m * theta Fq K ^ (Fintype.card Fq ^ m)) =
    fun m => theta Fq K * φ.colCoeff (a + 1) j m + φ.colCoeff a j m from
      funext (colCoeff_theta_succ φ hs a j),
    Tot_add' x (((EntG_colCoeff φ hs (a + 1) j).const_mul _) x.c) (EntG_colCoeff φ hs a j x.c),
    Tot_const_mul]

theorem Tot_colCoeff_theta_zero (φ : DrinfeldData Fq K) (hs : φ.s = 1) (x : FormalArg K n)
    (j : ℕ) :
    Tot Fq (φ.colCoeff 0 j) (x.smul (theta Fq K)) =
      MvPowerSeries.C (theta Fq K) * Tot Fq (φ.colCoeff 0 j) x +
        Tot Fq φ.expCoeff x ^ (Fintype.card Fq ^ (j + 1)) := by
  rw [Tot_smul_arg, show (fun m => φ.colCoeff 0 j m * theta Fq K ^ (Fintype.card Fq ^ m)) =
    fun m => theta Fq K * φ.colCoeff 0 j m + frobSh Fq (j + 1) φ.expCoeff m from
      funext (colCoeff_theta_zero φ hs j),
    Tot_add' x (((EntG_colCoeff φ hs 0 j).const_mul _) x.c)
      (((EntG_expCoeff φ hs).frobSh _) x.c),
    Tot_const_mul, Tot_frobSh _ x (EntG_expCoeff φ hs x.c)]

theorem FormalArg.smul_smul' (x : FormalArg K n) (a b : K) :
    (x.smul a).smul b = x.smul (b * a) := by
  simp only [FormalArg.smul, map_mul, mul_assoc]

theorem Tot_smul_one (a : ℕ → K) (x : FormalArg K n) : Tot Fq a (x.smul 1) = Tot Fq a x := by
  rw [Tot_smul_arg]; simp

section Ev
variable (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]

theorem valAt_arith_eq (φ : DrinfeldData Fq K) (hs : φ.s = 1) (a : ℕ → K) (x : FormalArg K n) :
    valAt arithEv1 𝔭 φ.Q0 a x = ιL 𝔭 (Tot Fq a x) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [valAt, Tot, ιL, arithEv1, map_add, RingHom.comp_apply, hQ]
  congr 3

theorem ιL_C_algebraMap (r : RatFunc Fq) :
    ιL 𝔭 (MvPowerSeries.C (algebraMap (RatFunc Fq) K r)) = algebraMap (RatFunc Fq) (LL K n 𝔭) r := by
  show algebraMap (SS K n 𝔭) (LL K n 𝔭) (Ideal.Quotient.mk 𝔭 (MvPowerSeries.C _)) = _
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) (SS K n 𝔭) (LL K n 𝔭)]
  congr 1
  rw [← MvPowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]

theorem isAlgebraic_ιL_C {c : K} (hc : IsAlgebraic (RatFunc Fq) c) :
    IsAlgebraic (RatFunc Fq) (ιL 𝔭 (MvPowerSeries.C c)) := by
  let f : K →ₐ[RatFunc Fq] LL K n 𝔭 :=
    { (ιL 𝔭).comp MvPowerSeries.C with commutes' := fun r => ιL_C_algebraMap 𝔭 r }
  exact hc.algHom f

end Ev

end ObsN

section AclGen
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem mem_algClosure_of_root {p : Polynomial L} (hp : p ≠ 0)
    (hc : ∀ i, p.coeff i ∈ algebraicClosure F L) {z : L} (hz : p.eval z = 0) :
    z ∈ algebraicClosure F L := by
  set A := algebraicClosure F L
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap A L) p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩)
  have hza : IsAlgebraic A z := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl; apply hp; rw [← hq]; simp
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hq]; exact hz
  exact mem_algebraicClosure_iff.2 (hza.restrictScalars F)

theorem mem_algClosure_of_addRoot (c : ℕ → L) (A : ℕ) (hc : ∀ i, c i ∈ algebraicClosure F L)
    (hc0 : c 0 ≠ 0) {q : ℕ} (hq : 2 ≤ q) {v z : L} (hv : v ∈ algebraicClosure F L)
    (hz : ∑ i ∈ Finset.range (A + 1), c i * z ^ (q ^ i) = v) : z ∈ algebraicClosure F L := by
  set p : Polynomial L := ∑ i ∈ Finset.range (A + 1), Polynomial.C (c i) * Polynomial.X ^ (q ^ i) -
    Polynomial.C v
  have hcoeff : ∀ m, p.coeff m = (∑ i ∈ Finset.range (A + 1), if m = q ^ i then c i else 0) -
      if m = 0 then v else 0 := by
    intro m
    simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]
  refine mem_algClosure_of_root (p := p) ?_ ?_ ?_
  · intro h
    have h1 := hcoeff 1
    rw [h, Polynomial.coeff_zero, Finset.sum_eq_single 0] at h1
    · simp at h1; exact hc0 h1.symm
    · intro i _ hi
      rw [if_neg]
      have := Nat.one_lt_pow hi (by omega : 1 < q)
      omega
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  · intro m
    rw [hcoeff]
    refine sub_mem (sum_mem fun i _ => ?_) ?_
    · split_ifs
      · exact hc i
      · exact zero_mem _
    · split_ifs
      · exact hv
      · exact zero_mem _
  · simp only [p, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hz, sub_self]

end AclGen

theorem seq_mem_of_rec {E F : Type*} [Field E] [Field F] [Algebra F E] (M : IntermediateField F E)
    (Fs : ℕ → E) (t : E) (ht : t ∈ M) (hrec : ∀ l, Fs (l + 1) - t * Fs l ∈ M) {i j : ℕ}
    (hne : t ^ j - t ^ i ≠ 0) (hij : Fs j - Fs i ∈ M) : ∀ l, Fs l ∈ M := by
  have hD : ∀ l, Fs l - t ^ l * Fs 0 ∈ M := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have : Fs (l + 1) - t ^ (l + 1) * Fs 0 = (Fs (l + 1) - t * Fs l) + t * (Fs l - t ^ l * Fs 0) := by
        ring
      rw [this]; exact add_mem (hrec l) (mul_mem ht ih)
  have h0 : Fs 0 ∈ M := by
    have : Fs 0 = ((Fs j - Fs i) - (Fs j - t ^ j * Fs 0) + (Fs i - t ^ i * Fs 0)) / (t ^ j - t ^ i) := by
      field_simp; ring
    rw [this]
    exact div_mem (add_mem (sub_mem hij (hD j)) (hD i)) (sub_mem (pow_mem ht _) (pow_mem ht _))
  intro l
  have : Fs l = (Fs l - t ^ l * Fs 0) + t ^ l * Fs 0 := by ring
  rw [this]; exact add_mem (hD l) (mul_mem (pow_mem ht _) h0)

section ObsMain
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]

theorem acl_of_isAlgebraic (T : Set (LL K n 𝔭)) {z : LL K n 𝔭} (hz : IsAlgebraic (RatFunc Fq) z) :
    z ∈ algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭) :=
  mem_algebraicClosure_iff.2 (hz.tower_top _)

theorem acl_of_mem (T : Set (LL K n 𝔭)) {z : LL K n 𝔭} (hz : z ∈ T) :
    z ∈ algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭) := by
  have : algebraMap (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
      ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ = z := rfl
  rw [← this]
  exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap _)

theorem ιL_C_injective : Function.Injective ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := K))) :=
  RingHom.injective _

theorem ιL_C_ne_zero {c : K} (hc : c ≠ 0) : ιL 𝔭 (MvPowerSeries.C c) ≠ 0 := by
  intro h
  exact hc ((ιL_C_injective 𝔭) (h.trans (map_zero _).symm))

theorem isAlgebraic_theta_K : IsAlgebraic (RatFunc Fq) (theta Fq K) :=
  isAlgebraic_algebraMap _

theorem isAlgebraic_phiCoeffsG (φ : DrinfeldData Fq K) (i : ℕ) :
    IsAlgebraic (RatFunc Fq) (φ.phiCoeffsG i) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · exact isAlgebraic_theta_K
  · exact φ.κ_alg i

theorem isMorphG_phi (φ : DrinfeldData Fq K) (hs : φ.s = 1) : IsMorphG φ φ φ.phiCoeffsG :=
  ⟨hs, hs, ⟨φ.r, phiCoeffsG_support φ⟩, rfl⟩

/-- All twisted columns `γ_{a,k}`, `k ≥ 0`, lie in the relative algebraic closure of a set
containing the observations. -/
theorem colAll_mem (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n)
    (T : Set (LL K n 𝔭))
    (hT : ∀ idx, obsAt arithEv1 𝔭 φ len x idx ∈
      algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)) :
    ∀ k a, a < len → ιL 𝔭 (Tot Fq (φ.colCoeff a k) x) ∈
      algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭) := by
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  have halg : ∀ c : K, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic 𝔭 T (isAlgebraic_ιL_C 𝔭 hc)
  have he : ιL 𝔭 (Tot Fq φ.expCoeff x) ∈ M := by
    have := hT (Sum.inr (Sum.inl ()))
    rwa [obsAt, valAt_arith_eq 𝔭 φ hs] at this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha
  by_cases hk : k < φ.r
  · have := hT (Sum.inr (Sum.inr (⟨a, ha⟩, ⟨k, hk⟩)))
    rwa [obsAt, valAt_arith_eq 𝔭 φ hs] at this
  obtain ⟨j, rfl⟩ : ∃ j, k = j + φ.r := ⟨k - φ.r, by omega⟩
  have htw := congrArg (ιL 𝔭) (Tot_colCoeff_twist φ hs x a j)
  rw [Finset.sum_range_succ, map_add, map_mul] at htw
  have hrhs : ιL 𝔭 (Tot Fq (φ.colCoeff a j) (x.smul (theta Fq K))) ∈ M := by
    rcases a with _ | a
    · rw [Tot_colCoeff_theta_zero φ hs x j, map_add, map_mul, map_pow]
      exact add_mem (mul_mem (halg _ isAlgebraic_theta_K) (ih j (by have := φ.r_pos; omega) 0 ha))
        (pow_mem he _)
    · rw [Tot_colCoeff_theta_succ φ hs x a j, map_add, map_mul]
      exact add_mem (mul_mem (halg _ isAlgebraic_theta_K)
        (ih j (by have := φ.r_pos; omega) _ ha)) (ih j (by have := φ.r_pos; omega) _ (by omega))
  have hsum : ∑ i ∈ Finset.range φ.r, ιL 𝔭 (MvPowerSeries.C
      (φ.phiCoeffsG i ^ Fintype.card Fq ^ (j + 1))) * ιL 𝔭 (Tot Fq (φ.colCoeff a (i + j)) x) ∈ M := by
    refine sum_mem fun i hi => mul_mem (halg _ ((isAlgebraic_phiCoeffsG φ i).pow _)) ?_
    rw [Finset.mem_range] at hi
    exact ih _ (by omega) _ ha
  have hc0 : ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG φ.r ^ Fintype.card Fq ^ (j + 1))) ≠ 0 :=
    ιL_C_ne_zero 𝔭 (pow_ne_zero _ (phiCoeffsG_top φ))
  have : ιL 𝔭 (Tot Fq (φ.colCoeff a (φ.r + j)) x) =
      (ιL 𝔭 (Tot Fq (φ.colCoeff a j) (x.smul (theta Fq K))) -
        ∑ i ∈ Finset.range φ.r, ιL 𝔭 (MvPowerSeries.C
          (φ.phiCoeffsG i ^ Fintype.card Fq ^ (j + 1))) * ιL 𝔭 (Tot Fq (φ.colCoeff a (i + j)) x)) /
        ιL 𝔭 (MvPowerSeries.C (φ.phiCoeffsG φ.r ^ Fintype.card Fq ^ (j + 1))) := by
    rw [eq_div_iff hc0, ← htw]
    simp only [map_sum, map_mul]
    ring
  rw [Nat.add_comm j, this]
  exact div_mem (sub_mem hrhs hsum) (halg _ ((isAlgebraic_phiCoeffsG φ _).pow _))

/-- Lemma `isog`, forward half: the observations of `ψ` at `(dP) ξ` are algebraic over those of
`φ` at `ξ` (given algebraic morphism coefficients). -/
theorem obs_forward {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P)
    (hPalg : ∀ i, IsAlgebraic (RatFunc Fq) (P i)) (len : ℕ) (x : FormalArg K n)
    (idx : ObsIdxAt ψ len) :
    obsAt arithEv1 𝔭 ψ len (x.smul (P 0)) idx ∈ algebraicClosure
      (IntermediateField.adjoin (RatFunc Fq) (Set.range (obsAt arithEv1 𝔭 φ len x))) (LL K n 𝔭) := by
  set T := Set.range (obsAt arithEv1 𝔭 φ len x)
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  have halg : ∀ c : K, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic 𝔭 T (isAlgebraic_ιL_C 𝔭 hc)
  have hT : ∀ idx, obsAt arithEv1 𝔭 φ len x idx ∈ M := fun idx => acl_of_mem 𝔭 T ⟨idx, rfl⟩
  have hφs := hP.1
  have hψs := hP.2.1
  obtain ⟨A, hA⟩ := hP.2.2.1
  rcases idx with _ | _ | ⟨a, j⟩
  · have h := hT (Sum.inl ())
    simp only [obsAt, valAt_arith_eq 𝔭 _ hψs, valAt_arith_eq 𝔭 _ hφs] at h ⊢
    rw [Tot_input_smul, map_mul]
    exact mul_mem (halg _ (hPalg 0)) h
  · have h := hT (Sum.inr (Sum.inl ()))
    simp only [obsAt, valAt_arith_eq 𝔭 _ hψs, valAt_arith_eq 𝔭 _ hφs] at h ⊢
    rw [Tot_expCoeff_isog hP hA, map_sum]
    exact sum_mem fun i _ => by rw [map_mul, map_pow]; exact mul_mem (halg _ (hPalg i)) (pow_mem h _)
  · simp only [obsAt, valAt_arith_eq 𝔭 _ hψs]
    rw [Tot_colCoeff_isog hP hA, map_sum]
    exact sum_mem fun i _ => by
      rw [map_mul]
      exact mul_mem (halg _ ((hPalg i).pow _)) (colAll_mem 𝔭 φ hφs len x T hT _ _ a.2)

/-- Lemma `isog`, inverse shift: the columns at `ξ` from those at `(θ^j - θ^i) ξ` and `e_φ(ξ)`. -/
theorem obs_shift_col (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n)
    {i j : ℕ} (hij : i < j) (T : Set (LL K n 𝔭))
    (hT : ∀ idx, obsAt arithEv1 𝔭 φ len (x.smul (theta Fq K ^ j - theta Fq K ^ i)) idx ∈
      algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭))
    (he : ιL 𝔭 (Tot Fq φ.expCoeff x) ∈
      algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)) :
    ∀ a, a < len → ∀ jj, jj < φ.r → ιL 𝔭 (Tot Fq (φ.colCoeff a jj) x) ∈
      algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭) := by
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  have halg : ∀ c : K, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic 𝔭 T (isAlgebraic_ιL_C 𝔭 hc)
  set θ := theta Fq K
  have hsm : ∀ l, x.smul (θ ^ (l + 1)) = (x.smul (θ ^ l)).smul θ := by
    intro l; rw [FormalArg.smul_smul', pow_succ']
  have hel : ∀ l, ιL 𝔭 (Tot Fq φ.expCoeff (x.smul (θ ^ l))) ∈ M := by
    intro l
    induction l with
    | zero => rw [pow_zero, Tot_smul_one]; exact he
    | succ l ih =>
      have h := Tot_expCoeff_isog (isMorphG_phi φ hs) (phiCoeffsG_support φ) (x.smul (θ ^ l))
      have h0 : φ.phiCoeffsG 0 = θ := by simp [DrinfeldData.phiCoeffsG, θ]
      rw [h0] at h
      rw [hsm, h, map_sum]
      exact sum_mem fun i _ => by
        rw [map_mul, map_pow]; exact mul_mem (halg _ (isAlgebraic_phiCoeffsG φ i)) (pow_mem ih _)
  -- induction on `a`
  have key : ∀ a, a < len → ∀ jj, jj < φ.r → ∀ l,
      ιL 𝔭 (Tot Fq (φ.colCoeff a jj) (x.smul (θ ^ l))) ∈ M := by
    have ht : ιL 𝔭 (MvPowerSeries.C θ) ∈ M := halg _ isAlgebraic_theta_K
    have hne : ιL 𝔭 (MvPowerSeries.C θ) ^ j - ιL 𝔭 (MvPowerSeries.C θ) ^ i ≠ 0 := by
      have := ιL_C_ne_zero 𝔭 (theta_pow_sub_ne_zero_G (C := K) (Fq := Fq) hij)
      simpa only [map_sub, map_pow] using this
    have hij' : ∀ a, a < len → ∀ jj, jj < φ.r →
        ιL 𝔭 (Tot Fq (φ.colCoeff a jj) (x.smul (θ ^ j))) -
          ιL 𝔭 (Tot Fq (φ.colCoeff a jj) (x.smul (θ ^ i))) ∈ M := by
      intro a ha jj hjj
      have h := hT (Sum.inr (Sum.inr (⟨a, ha⟩, ⟨jj, hjj⟩)))
      rw [obsAt, valAt_arith_eq 𝔭 φ hs, Tot_sub_arg _ _ _ _ (EntG_colCoeff φ hs a jj _)
        (EntG_colCoeff φ hs a jj _), map_sub] at h
      exact h
    intro a
    induction a with
    | zero =>
      intro ha jj hjj
      refine seq_mem_of_rec M (fun l => ιL 𝔭 (Tot Fq (φ.colCoeff 0 jj) (x.smul (θ ^ l)))) _ ht
        (fun l => ?_) hne (hij' 0 ha jj hjj)
      rw [hsm, Tot_colCoeff_theta_zero φ hs _ jj, map_add, map_mul, map_pow, add_sub_cancel_left]
      exact pow_mem (hel l) _
    | succ a ih =>
      intro ha jj hjj
      refine seq_mem_of_rec M (fun l => ιL 𝔭 (Tot Fq (φ.colCoeff (a + 1) jj) (x.smul (θ ^ l)))) _ ht
        (fun l => ?_) hne (hij' (a + 1) ha jj hjj)
      rw [hsm, Tot_colCoeff_theta_succ φ hs _ a jj, map_add, map_mul, add_sub_cancel_left]
      exact ih (by omega) jj hjj l
  intro a ha jj hjj
  have := key a ha jj hjj 0
  rwa [pow_zero, Tot_smul_one] at this

/-- Morphism coefficients are algebraic over `k`. -/
theorem isMorphG_coeff_isAlgebraic {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (i : ℕ) :
    IsAlgebraic (RatFunc Fq) (P i) := by
  by_cases hne : P = 0
  · subst hne; exact isAlgebraic_zero
  set F := algebraicClosure (RatFunc Fq) C
  suffices h : ∀ i, P i ∈ F from mem_algebraicClosure_iff.1 (h i)
  have hFalg : ∀ z : C, IsAlgebraic (RatFunc Fq) z → z ∈ F := fun z hz =>
    mem_algebraicClosure_iff.2 hz
  have hθ : theta Fq C ∈ F := hFalg _ (isAlgebraic_algebraMap _)
  have hφc : ∀ (χ : DrinfeldData Fq C) m, χ.phiCoeffsG m ∈ F := by
    intro χ m; unfold DrinfeldData.phiCoeffsG
    split_ifs
    · exact hθ
    · exact hFalg _ (χ.κ_alg m)
  have hcomp : ∀ a b : ℕ → C, (∀ m, a m ∈ F) → (∀ m, b m ∈ F) →
      ∀ m, addCompG (Fintype.card Fq) a b m ∈ F := by
    intro a b ha hb m; exact sum_mem fun i _ => mul_mem (ha i) (pow_mem (hb _) _)
  have hpow : ∀ (D : ℕ → C), (∀ m, D m ∈ F) → ∀ j m, addCompPowG (Fintype.card Fq) D j m ∈ F := by
    intro D hD j
    induction j with
    | zero =>
      intro m; simp only [addCompPowG, addIdG]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | succ j ih => exact hcomp _ _ hD ih
  have hpolA : ∀ N (b : ℕ → C), (∀ m, b m ∈ F) → ∀ m, (polA Fq N b).coeff m ∈ F := by
    intro N b hb m
    simp only [polA, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    exact sum_mem fun i _ => by
      split_ifs
      · exact hb i
      · exact zero_mem _
  have hP0 := IsMorphG.coeff_zero_ne_zero hP hne
  obtain ⟨hφs, hψs, ⟨NP, hNP⟩, hPc⟩ := id hP
  obtain ⟨A, hPA, hPs⟩ := exists_top_coeff ⟨NP, hNP⟩ hne
  obtain ⟨Q, i0, j0, hij, hQ, hQne, hQP⟩ := exists_reverse_isogeny_phi hP hne
  obtain ⟨B, -, hQs⟩ := exists_top_coeff hQ.2.2.1 hQne
  have hroot : ∀ l, evA Fq A P l = 0 → l ∈ F := by
    intro l hl
    have hΦF : ∀ m, addCompG (Fintype.card Fq) Q P m ∈ F := by
      rw [hQP]; intro m; exact sub_mem (hpow _ (hφc φ) _ _) (hpow _ (hφc φ) _ _)
    have hΦ0 : addCompG (Fintype.card Fq) Q P 0 ≠ 0 := by
      rw [addCompG_zero_apply]; exact mul_ne_zero (IsMorphG.coeff_zero_ne_zero hQ hQne) hP0
    refine mem_algClosure_of_root (p := polA Fq (B + A) (addCompG (Fintype.card Fq) Q P)) ?_
      (hpolA _ _ hΦF) ?_
    · intro h; apply hΦ0
      have := polA_coeff (Fq := Fq) (B + A) (addCompG (Fintype.card Fq) Q P) (Nat.zero_le _)
      rw [h] at this; simpa using this.symm
    · rw [polA_eval, evA_comp hQs hPs, hl, evA_zero_x]
  have hlead : P A ∈ F := by
    have hφt := phiCoeffsG_top φ
    have hψt := phiCoeffsG_top ψ
    have hL := addCompG_coeff_top Fq hPs (phiCoeffsG_support φ)
    have hR := addCompG_coeff_top Fq (phiCoeffsG_support ψ) hPs
    have hLne : P A * φ.phiCoeffsG φ.r ^ Fintype.card Fq ^ A ≠ 0 := mul_ne_zero hPA (pow_ne_zero _ hφt)
    have hRne : ψ.phiCoeffsG ψ.r * P A ^ Fintype.card Fq ^ ψ.r ≠ 0 :=
      mul_ne_zero hψt (pow_ne_zero _ hPA)
    have hr : φ.r = ψ.r := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := addCompG_support_le Fq hPs (phiCoeffsG_support φ) (show A + φ.r < ψ.r + A by omega)
        rw [hPc, hR] at this; exact hRne this
      · have := addCompG_support_le Fq (phiCoeffsG_support ψ) hPs (show ψ.r + A < A + φ.r by omega)
        rw [← hPc, hL] at this; exact hLne this
    have heq : P A * φ.phiCoeffsG φ.r ^ Fintype.card Fq ^ A =
        ψ.phiCoeffsG ψ.r * P A ^ Fintype.card Fq ^ ψ.r := by
      rw [← hL, hPc, ← hR, hr, Nat.add_comm]
    set N := Fintype.card Fq ^ ψ.r - 1
    have hN : 1 ≤ N := by
      have := Nat.one_lt_pow (ψ.r_pos.ne') (by have := two_le_card_G (Fq := Fq); omega :
        1 < Fintype.card Fq)
      omega
    have hpowN : P A ^ Fintype.card Fq ^ ψ.r = P A * P A ^ N := by
      rw [← pow_succ']; congr 1; omega
    set c := φ.phiCoeffsG φ.r ^ Fintype.card Fq ^ A / ψ.phiCoeffsG ψ.r
    have hc : P A ^ N = c := by
      rw [eq_div_iff hψt]
      apply mul_left_cancel₀ hPA
      rw [heq, hpowN]; ring
    refine mem_algClosure_of_root (p := Polynomial.X ^ N - Polynomial.C c) ?_ ?_ ?_
    · intro h
      have := congrArg (fun f : Polynomial C => f.coeff N) h
      simp [Polynomial.coeff_C, show N ≠ 0 by omega] at this
    · intro m
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      refine sub_mem ?_ ?_
      · split_ifs
        · exact one_mem _
        · exact zero_mem _
      · split_ifs
        · exact div_mem (pow_mem (hφc φ _) _) (hφc ψ _)
        · exact zero_mem _
    · simp [hc]
  set p := polA Fq A P
  have hpdeg : p.natDegree = Fintype.card Fq ^ A := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polA_natDegree_le A P) ?_
    rw [polA_coeff A P le_rfl]; exact hPA
  have hplead : p.leadingCoeff = P A := by
    rw [Polynomial.leadingCoeff, hpdeg, polA_coeff A P le_rfl]
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  have hlift : p ∈ Polynomial.liftsRing (algebraMap F C) := by
    rw [hsplit]
    refine mul_mem ?_ ?_
    · rw [hplead, ← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.C'_mem_lifts ⟨⟨_, hlead⟩, rfl⟩
    · refine Subring.multiset_prod_mem _ _ fun f hf => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hf
      have hp0 : p ≠ 0 := by
        intro h; rw [h, Polynomial.leadingCoeff_zero] at hplead; exact hPA hplead.symm
      have haF : a ∈ F := hroot a (by
        rw [← polA_eval]; exact (Polynomial.mem_roots hp0).1 ha)
      refine sub_mem ?_ ?_
      · rw [← Polynomial.lifts_iff_liftsRing]; exact Polynomial.X_mem_lifts _
      · rw [← Polynomial.lifts_iff_liftsRing]; exact Polynomial.C'_mem_lifts ⟨⟨_, haF⟩, rfl⟩
  intro i
  by_cases hi : i ≤ A
  · rw [← polA_coeff (Fq := Fq) A P hi]
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts p).1
      ((Polynomial.lifts_iff_liftsRing (f := algebraMap F C) p).2 hlift) (Fintype.card Fq ^ i)
    rw [← hc]; exact c.2
  · rw [hPs i (by omega)]; exact zero_mem _


end ObsMain

/-- **W2-5 (M). Lemma `isog`, observations, setting (N).** (Only setting (N) is needed: the
evaluated comparison enters only through `g` and `isog_lincomb_obs`.) For an isogeny `P : φ → ψ`, the
observations of length `l` at `u` for `φ` and at `(dP) u` for `ψ` generate algebraically
equivalent fields (over `k`, equivalently `k̄`). Route (manuscript): `P ∘ e_φ = e_ψ ∘ (dP)`
(`IsMorphism.addComp_expCoeff`) and the coefficient comparison
`σ^j f_{ψ,(dP)u} = ∑ b_i^{q^j} σ^{i+j} f_{φ,u}` give the `ψ`-entries as polynomials in the
`φ`-entries; the converse uses `exists_reverse_isogeny` and the shift identity
`f_{φ,a(θ)u} = a(t) f_{φ,u} + R(t)` (`expVal_algebraMap_mul`), with `(tel)` at `t = θ`. -/
theorem isog_obs {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P) (hne : P ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg K n) :
    AlgEquivalent (RatFunc Fq) (obsAt arithEv1 𝔭 φ len x)
      (obsAt arithEv1 𝔭 ψ len (x.smul (P 0))) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hPalg := isMorphG_coeff_isAlgebraic hP
  refine ⟨fun idx => mem_algebraicClosure_iff.1 ?_,
    fun idx => mem_algebraicClosure_iff.1 (obs_forward 𝔭 hP hPalg len x idx)⟩
  set T := Set.range (obsAt arithEv1 𝔭 ψ len (x.smul (P 0)))
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  have hT : ∀ idx, obsAt arithEv1 𝔭 ψ len (x.smul (P 0)) idx ∈ M :=
    fun idx => acl_of_mem 𝔭 T ⟨idx, rfl⟩
  have halg : ∀ c : K, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic 𝔭 T (isAlgebraic_ιL_C 𝔭 hc)
  have hP0 := IsMorphG.coeff_zero_ne_zero hP hne
  obtain ⟨A, hA⟩ := hP.2.2.1
  have hφs := hP.1
  have hψs := hP.2.1
  have he : ιL 𝔭 (Tot Fq φ.expCoeff x) ∈ M := by
    have h := hT (Sum.inr (Sum.inl ()))
    simp only [obsAt, valAt_arith_eq 𝔭 _ hψs] at h
    rw [Tot_expCoeff_isog hP hA] at h
    refine mem_algClosure_of_addRoot (fun i => ιL 𝔭 (MvPowerSeries.C (P i))) A
      (fun i => halg _ (hPalg i)) (ιL_C_ne_zero 𝔭 hP0) (two_le_card_G (Fq := Fq)) h ?_
    simp only [map_sum, map_mul, map_pow]
  rcases idx with _ | _ | ⟨a, jj⟩
  · have h := hT (Sum.inl ())
    simp only [obsAt, valAt_arith_eq 𝔭 _ hψs, valAt_arith_eq 𝔭 _ hφs] at h ⊢
    rw [Tot_input_smul, map_mul] at h
    have hc := ιL_C_ne_zero 𝔭 hP0
    have : ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff x) =
        ιL 𝔭 (MvPowerSeries.C (P 0)) * ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff x) /
          ιL 𝔭 (MvPowerSeries.C (P 0)) := by field_simp
    rw [this]
    exact div_mem h (halg _ (hPalg 0))
  · simp only [obsAt, valAt_arith_eq 𝔭 _ hφs]
    exact he
  · obtain ⟨Q, i, j, hij, hQ, -, hQP⟩ := exists_reverse_isogeny_phi hP hne
    have hα : Q 0 * P 0 = theta Fq K ^ j - theta Fq K ^ i := by
      have := congrFun hQP 0
      rw [addCompG_zero_apply, Pi.sub_apply, addCompPowG_zero, addCompPowG_zero] at this
      rw [this]; simp [DrinfeldData.phiCoeffsG]
    have hxα : (x.smul (P 0)).smul (Q 0) = x.smul (theta Fq K ^ j - theta Fq K ^ i) := by
      rw [← hα]
      simp only [FormalArg.smul, map_mul, mul_assoc]
    have hT' : ∀ idx, obsAt arithEv1 𝔭 φ len (x.smul (theta Fq K ^ j - theta Fq K ^ i)) idx ∈ M := by
      intro idx
      have := obs_forward 𝔭 hQ (isMorphG_coeff_isAlgebraic hQ) len (x.smul (P 0)) idx
      rwa [hxα] at this
    simp only [obsAt, valAt_arith_eq 𝔭 φ hφs]
    exact obs_shift_col 𝔭 φ hφs len x hij T hT' he a a.2 jj jj.2

/-- **W2-6 (M). Lemma `isog`, functional columns, setting (N).** The columns of `φ` at `u` and of
`ψ` at `(dP) u` generate algebraically equivalent fields over `L(t)` (the manuscript proves
equality of the fields). Route: as W2-5 before evaluation at `θ`: the same polynomial identities
among the series `σ^j f` and `t`. -/
theorem isog_func {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ ψ : DrinfeldData Fq K} {P : ℕ → K} (hP : IsMorphG φ ψ P) (hne : P ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg K n) :
    AlgEquivalent (RatFunc (LL K n 𝔭))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (funColAt arithEv1 𝔭 φ len x j) :
        LaurentSeries (LL K n 𝔭)))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (funColAt arithEv1 𝔭 ψ len (x.smul (P 0)) j) : LaurentSeries (LL K n 𝔭))) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have halg : ∀ (K' : IntermediateField (RatFunc (LL K n 𝔭)) (LaurentSeries (LL K n 𝔭)))
      (z : LaurentSeries (LL K n 𝔭)), z ∈ K' → IsAlgebraic K' z := fun K' z hz =>
    (isAlgebraic_algebraMap (⟨z, hz⟩ : K'))
  obtain ⟨Q, i, j, hij, hQ, hQne, hQP⟩ := exists_reverse_isogeny_phi hP hne
  have hα : Q 0 * P 0 = theta Fq K ^ j - theta Fq K ^ i := by
    have := congrFun hQP 0
    rw [addCompG_zero_apply, Pi.sub_apply, addCompPowG_zero, addCompPowG_zero] at this
    rw [this]; simp [DrinfeldData.phiCoeffsG]
  have hxα : (x.smul (P 0)).smul (Q 0) = x.smul (theta Fq K ^ j - theta Fq K ^ i) := by
    rw [← hα]
    simp only [FormalArg.smul, map_mul, mul_assoc]
  refine ⟨fun jj => ?_, fun jj => halg _ _ (isog_func_forward 𝔭 hP len x jj)⟩
  apply halg
  have hle : IntermediateField.adjoin (RatFunc (LL K n 𝔭))
      (Set.range fun j' => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (funColAt arithEv1 𝔭 φ len (x.smul (theta Fq K ^ j - theta Fq K ^ i)) j') :
          LaurentSeries (LL K n 𝔭))) ≤
      IntermediateField.adjoin (RatFunc (LL K n 𝔭))
        (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
          (funColAt arithEv1 𝔭 ψ len (x.smul (P 0)) j) : LaurentSeries (LL K n 𝔭))) := by
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨j', rfl⟩
    have := isog_func_forward 𝔭 hQ len (x.smul (P 0)) j'
    rwa [hxα] at this
  apply hle
  obtain ⟨a, j'⟩ := jj
  dsimp only
  rw [funColAt_arith_eq 𝔭 φ hP.1]
  exact HsN_mem_shift 𝔭 φ hP.1 len x hij a a.2 _ (by omega)

/-- **W2-6 (M). Lemma `isog`, functional columns, setting (F).** -/
theorem isog_func_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg C n) :
    AlgEquivalent (RatFunc (LL C n 𝔭))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt relEv1 𝔭 φ len x j) :
        LaurentSeries (LL C n 𝔭)))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (funColAt relEv1 𝔭 ψ len (x.smul (P 0)) j) : LaurentSeries (LL C n 𝔭))) := by
  have halg : ∀ (K' : IntermediateField (RatFunc (LL C n 𝔭)) (LaurentSeries (LL C n 𝔭)))
      (z : LaurentSeries (LL C n 𝔭)), z ∈ K' → IsAlgebraic K' z := fun K' z hz =>
    (isAlgebraic_algebraMap (⟨z, hz⟩ : K'))
  obtain ⟨Q, i, j, hij, hQ, hQne, hQP⟩ := exists_reverse_isogeny_phi hP hne
  have hα : Q 0 * P 0 = theta Fq C ^ j - theta Fq C ^ i := by
    have := congrFun hQP 0
    rw [addCompG_zero_apply, Pi.sub_apply, addCompPowG_zero, addCompPowG_zero] at this
    rw [this]; simp [DrinfeldData.phiCoeffsG]
  have hxα : (x.smul (P 0)).smul (Q 0) = x.smul (theta Fq C ^ j - theta Fq C ^ i) := by
    rw [← hα]
    simp only [FormalArg.smul, map_mul, mul_assoc]
  refine ⟨fun jj => ?_, fun jj => halg _ _ (isog_func_rel_forward 𝔭 hP len x jj)⟩
  apply halg
  have hle : IntermediateField.adjoin (RatFunc (LL C n 𝔭))
      (Set.range fun j' => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (funColAt relEv1 𝔭 φ len (x.smul (theta Fq C ^ j - theta Fq C ^ i)) j') :
          LaurentSeries (LL C n 𝔭))) ≤
      IntermediateField.adjoin (RatFunc (LL C n 𝔭))
        (Set.range fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
          (funColAt relEv1 𝔭 ψ len (x.smul (P 0)) j) : LaurentSeries (LL C n 𝔭))) := by
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨j', rfl⟩
    have := isog_func_rel_forward 𝔭 hQ len (x.smul (P 0)) j'
    rwa [hxα] at this
  apply hle
  obtain ⟨a, j'⟩ := jj
  dsimp only
  rw [funColAt_rel_eq 𝔭 φ hP.1]
  exact Hs_mem_shift 𝔭 φ hP.1 len x hij a a.2 _ (by omega)

/-! Helpers for W2-7 (opus-w2). -/
theorem acl_of_mem_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L] {T : Set L} {w : L}
    (hw : w ∈ IntermediateField.adjoin k T) :
    w ∈ algebraicClosure (IntermediateField.adjoin k T) L := by
  have : algebraMap (IntermediateField.adjoin k T) L ⟨w, hw⟩ = w := rfl
  rw [← this]
  exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap _)

theorem acl_mono {k L : Type*} [Field k] [Field L] [Algebra k L] {S T : Set L} (hST : S ⊆ T)
    {z : L} (hz : z ∈ algebraicClosure (IntermediateField.adjoin k S) L) :
    z ∈ algebraicClosure (IntermediateField.adjoin k T) L := by
  obtain ⟨p, hp0, hpz⟩ := mem_algebraicClosure_iff.1 hz
  refine mem_algClosure_of_root (p := p.map (algebraMap _ L)) ?_ (fun i => ?_) ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap (IntermediateField.adjoin k S) L).injective).2 hp0
  · rw [Polynomial.coeff_map]
    exact acl_of_mem_adjoin (IntermediateField.adjoin.mono k S T hST (p.coeff i).2)
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hpz

section Lin
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] {n : ℕ}

theorem Tot_lin_gen {a : ℕ → K} (ha : EntG Fq a) {k : ℕ} (e : Fin k → K)
    (x : Fin k → FormalArg K n) :
    Tot Fq a (FormalArg.lin e x) = ∑ i, Tot Fq a ((x i).smul (e i)) := by
  simp only [Tot, Finset.sum_add_distrib, ← map_sum, FormalArg.lin, FormalArg.smul,
    addSubst_sum_arg]
  congr 2
  unfold addConst
  simp only [sum_pow_card_pow_G Fq, Finset.mul_sum]
  exact (hasSum_sum fun i _ => (ha (e i * (x i).c)).hasSum).tsum_eq

theorem isMorphG_phiPow (φ : DrinfeldData Fq K) (hs : φ.s = 1) (l : ℕ) :
    IsMorphG φ φ (addCompPowG (Fintype.card Fq) φ.phiCoeffsG l) := by
  induction l with
  | zero => exact (isMorphG_id φ hs).1
  | succ l ih => exact isMorphG_comp_any ih (isMorphG_phi φ hs)

variable (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]

/-- Observations at `e · ξ` (`e ∈ E_φ`) from those at `ξ`. -/
theorem obs_endField_smul (φ : DrinfeldData Fq K) (hs : φ.s = 1) (len : ℕ) (x : FormalArg K n)
    {e : K} (he : e ∈ endField φ) (idx : ObsIdxAt φ len) :
    obsAt arithEv1 𝔭 φ len (x.smul e) idx ∈ algebraicClosure
      (IntermediateField.adjoin (RatFunc Fq) (Set.range (obsAt arithEv1 𝔭 φ len x))) (LL K n 𝔭) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set T := Set.range (obsAt arithEv1 𝔭 φ len x)
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  have halg : ∀ c : K, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic 𝔭 T (isAlgebraic_ιL_C 𝔭 hc)
  obtain ⟨d, ⟨D, hD, rfl⟩, i0, j0, hij, hed⟩ := endField_eq_div hs he
  set α := theta Fq K ^ j0 - theta Fq K ^ i0
  have hα : α ≠ 0 := theta_pow_sub_ne_zero_G hij
  set y := x.smul e
  have hz : y.smul α = x.smul (D 0) := by
    simp only [y, FormalArg.smul_smul']
    congr 1
    rw [hed]; field_simp
  have hT : ∀ idx, obsAt arithEv1 𝔭 φ len (y.smul α) idx ∈ M := by
    intro idx; rw [hz]; exact obs_forward 𝔭 hD (isMorphG_coeff_isAlgebraic hD) len x idx
  -- the morphism `Φ = φ_{T^{j0}} - φ_{T^{i0}}`
  set Φ := addCompPowG (Fintype.card Fq) φ.phiCoeffsG j0 - addCompPowG (Fintype.card Fq) φ.phiCoeffsG i0
  have hΦ : IsMorphG φ φ Φ := isMorphG_sub (isMorphG_phiPow φ hs j0) (isMorphG_phiPow φ hs i0)
  have hΦ0 : Φ 0 = α := by
    simp only [Φ, Pi.sub_apply, addCompPowG_zero, α, DrinfeldData.phiCoeffsG]
    simp
  obtain ⟨A, hA⟩ := hΦ.2.2.1
  have he' : ιL 𝔭 (Tot Fq φ.expCoeff y) ∈ M := by
    have h := hT (Sum.inr (Sum.inl ()))
    simp only [obsAt, valAt_arith_eq 𝔭 _ hs] at h
    rw [← hΦ0, Tot_expCoeff_isog hΦ hA] at h
    refine mem_algClosure_of_addRoot (fun i => ιL 𝔭 (MvPowerSeries.C (Φ i))) A
      (fun i => halg _ (isMorphG_coeff_isAlgebraic hΦ i)) (ιL_C_ne_zero 𝔭 (hΦ0 ▸ hα))
      (two_le_card_G (Fq := Fq)) h ?_
    simp only [map_sum, map_mul, map_pow]
  rcases idx with _ | _ | ⟨a, jj⟩
  · have h := hT (Sum.inl ())
    simp only [obsAt, valAt_arith_eq 𝔭 _ hs] at h ⊢
    rw [Tot_input_smul, map_mul] at h
    have hc := ιL_C_ne_zero 𝔭 hα
    have : ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff y) =
        ιL 𝔭 (MvPowerSeries.C α) * ιL 𝔭 (Tot Fq DrinfeldData.inputCoeff y) /
          ιL 𝔭 (MvPowerSeries.C α) := by field_simp
    rw [this]
    have hαalg : IsAlgebraic (RatFunc Fq) α := by
      have := isAlgebraic_algebraMap (R := RatFunc Fq) (A := K) (RatFunc.X ^ j0 - RatFunc.X ^ i0)
      simpa only [map_sub, map_pow, α, theta] using this
    exact div_mem h (halg _ hαalg)
  · simp only [obsAt, valAt_arith_eq 𝔭 _ hs]
    exact he'
  · simp only [obsAt, valAt_arith_eq 𝔭 _ hs]
    exact obs_shift_col 𝔭 φ hs len y hij T hT he' a a.2 jj jj.2

end Lin

/-- **W2-7 (M). Lemma `isog`, last assertion (observations, setting (N)).** For one module `φ` and
arguments `x_i` with lengths `l_i ≥ len`, the observations of length `len` at any `E_φ`-linear
combination `∑ e_i x_i` are algebraic over the field generated by the observations of length `l_i`
at the `x_i`. Route: `e_i = (dP_i)/(dP'_i)` with endomorphisms; `isog_obs` for each `P_i`, the
`φ`-linearity of the series (`u3_expVal_add`, additivity of `colCoeff` series) and a common
denominator. -/
theorem isog_lincomb_obs {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (hs : φ.s = 1)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    {k : ℕ} (e : Fin k → K) (he : ∀ i, e i ∈ endField φ) (x : Fin k → FormalArg K n)
    (l : Fin k → ℕ) (len : ℕ) (hl : ∀ i, len ≤ l i) (idx : ObsIdxAt φ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ (i : Fin k) (j : ObsIdxAt φ (l i)), y = obsAt arithEv1 𝔭 φ (l i) (x i) j})
      (obsAt arithEv1 𝔭 φ len (FormalArg.lin e x) idx) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set T := {y | ∃ (i : Fin k) (j : ObsIdxAt φ (l i)), y = obsAt arithEv1 𝔭 φ (l i) (x i) j}
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL K n 𝔭)
  refine mem_algebraicClosure_iff.1 (?_ : _ ∈ M)
  have key : ∀ a : ℕ → K, EntG Fq a → (∀ i, ιL 𝔭 (Tot Fq a ((x i).smul (e i))) ∈ M) →
      ιL 𝔭 (Tot Fq a (FormalArg.lin e x)) ∈ M := by
    intro a ha h; rw [Tot_lin_gen ha, map_sum]; exact sum_mem fun i _ => h i
  have hi : ∀ i (idx : ObsIdxAt φ (l i)), obsAt arithEv1 𝔭 φ (l i) ((x i).smul (e i)) idx ∈ M :=
    fun i idx => acl_mono (by rintro _ ⟨j, rfl⟩; exact ⟨i, j, rfl⟩)
      (obs_endField_smul 𝔭 φ hs (l i) (x i) (he i) idx)
  rcases idx with _ | _ | ⟨a, jj⟩
  · simp only [obsAt, valAt_arith_eq 𝔭 φ hs]
    exact key _ EntG_inputCoeff fun i => by
      have := hi i (Sum.inl ())
      simpa only [obsAt, valAt_arith_eq 𝔭 φ hs] using this
  · simp only [obsAt, valAt_arith_eq 𝔭 φ hs]
    exact key _ (EntG_expCoeff φ hs) fun i => by
      have := hi i (Sum.inr (Sum.inl ()))
      simpa only [obsAt, valAt_arith_eq 𝔭 φ hs] using this
  · simp only [obsAt, valAt_arith_eq 𝔭 φ hs]
    exact key _ (EntG_colCoeff φ hs a jj) fun i => by
      have := hi i (Sum.inr (Sum.inr (⟨a, by have := hl i; omega⟩, jj)))
      simpa only [obsAt, valAt_arith_eq 𝔭 φ hs] using this

/-- **W2-7 (M). Functional version (setting (N)).** The columns of length `len` at `∑ e_i x_i` are
algebraic over the field generated over `L(t)` by the columns of length `l_i` at the `x_i`. -/
theorem isog_lincomb_func {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (hs : φ.s = 1)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime]
    {k : ℕ} (e : Fin k → K) (he : ∀ i, e i ∈ endField φ) (x : Fin k → FormalArg K n)
    (l : Fin k → ℕ) (len : ℕ) (hl : ∀ i, len ≤ l i) (j : Fin len × Fin φ.r) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc (LL K n 𝔭))
      {y : LaurentSeries (LL K n 𝔭) | ∃ (i : Fin k) (j' : Fin (l i) × Fin φ.r),
        y = HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (funColAt arithEv1 𝔭 φ (l i) (x i) j')})
      (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (funColAt arithEv1 𝔭 φ len (FormalArg.lin e x) j) : LaurentSeries (LL K n 𝔭)) := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set A := IntermediateField.adjoin (RatFunc (LL K n 𝔭))
      {y : LaurentSeries (LL K n 𝔭) | ∃ (i : Fin k) (j' : Fin (l i) × Fin φ.r),
        y = HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (funColAt arithEv1 𝔭 φ (l i) (x i) j')}
  suffices h : (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
      (funColAt arithEv1 𝔭 φ len (FormalArg.lin e x) j) : LaurentSeries (LL K n 𝔭)) ∈ A from
    isAlgebraic_algebraMap (⟨_, h⟩ : A)
  obtain ⟨a, jj⟩ := j
  rw [funColAt_arith_eq 𝔭 φ hs]
  have hlin : HsV Fq 𝔭 (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) (FormalArg.lin e x))) a (jj.1 + 1) =
      ∑ i, HsV Fq 𝔭 (fun m => ιL 𝔭 (Tot Fq (φ.funCoeff m) ((x i).smul (e i)))) a (jj.1 + 1) := by
    rw [← HsV_sum]
    congr 1
    funext m
    rw [Tot_lin φ hs, map_sum]
  rw [hlin, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨d, ⟨D, hD, rfl⟩, i0, j0, hij, hed⟩ := endField_eq_div hs (he i)
  set α := theta Fq K ^ j0 - theta Fq K ^ i0
  have hα : α ≠ 0 := theta_pow_sub_ne_zero_G hij
  have hz : ((x i).smul (e i)).smul α = (x i).smul (D 0) := by
    rw [hed]
    simp only [FormalArg.smul, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hα,
      mul_div_cancel₀ _ hα]
  have h1 := HsN_mem_shift 𝔭 φ hs (l i) ((x i).smul (e i)) hij a (by have := hl i; omega)
    (jj.1 + 1) (by omega)
  refine (IntermediateField.adjoin_le_iff.2 ?_) h1
  rintro _ ⟨j', rfl⟩
  dsimp only
  rw [hz]
  have h2 := isog_func_forward 𝔭 hD (l i) (x i) j'
  refine (IntermediateField.adjoin_le_iff.2 ?_) h2
  rintro _ ⟨j'', rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨i, j'', rfl⟩

/-- **W2-7 (M). Functional version, setting (F).** Same as `isog_lincomb_func` with constant
parts `0` (needed for the basis change in the proof of Theorem `joint` in setting (F)). -/
theorem isog_lincomb_func_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ : DrinfeldData Fq C} (hs : φ.s = 1)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    {k : ℕ} (e : Fin k → C) (he : ∀ i, e i ∈ endField φ) (x : Fin k → FormalArg C n)
    (l : Fin k → ℕ) (len : ℕ) (hl : ∀ i, len ≤ l i) (j : Fin len × Fin φ.r) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc (LL C n 𝔭))
      {y : LaurentSeries (LL C n 𝔭) | ∃ (i : Fin k) (j' : Fin (l i) × Fin φ.r),
        y = HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt relEv1 𝔭 φ (l i) (x i) j')})
      (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (funColAt relEv1 𝔭 φ len (FormalArg.lin e x) j) : LaurentSeries (LL C n 𝔭)) := by
  set A := IntermediateField.adjoin (RatFunc (LL C n 𝔭))
      {y : LaurentSeries (LL C n 𝔭) | ∃ (i : Fin k) (j' : Fin (l i) × Fin φ.r),
        y = HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt relEv1 𝔭 φ (l i) (x i) j')}
  suffices h : (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
      (funColAt relEv1 𝔭 φ len (FormalArg.lin e x) j) : LaurentSeries (LL C n 𝔭)) ∈ A from
    isAlgebraic_algebraMap (⟨_, h⟩ : A)
  obtain ⟨a, jj⟩ := j
  rw [funColAt_rel_eq 𝔭 φ hs]
  -- additivity in the argument
  have hlin : Hs Fq 𝔭 φ (FormalArg.lin e x) a (jj.1 + 1) =
      ∑ i, Hs Fq 𝔭 φ ((x i).smul (e i)) a (jj.1 + 1) := by
    ext b
    simp only [Hs, PowerSeries.coeff_mk, map_sum, FormalArg.lin, FormalArg.smul,
      addSubst_sum_arg, sum_pow_card_pow_LL Fq 𝔭, Finset.mul_sum]
  rw [hlin, map_sum]
  refine sum_mem fun i _ => ?_
  -- one term
  obtain ⟨d, ⟨D, hD, rfl⟩, i0, j0, hij, hed⟩ := endField_eq_div hs (he i)
  set α := theta Fq C ^ j0 - theta Fq C ^ i0
  have hα : α ≠ 0 := theta_pow_sub_ne_zero_G hij
  have hz : ((x i).smul (e i)).smul α = (x i).smul (D 0) := by
    rw [hed]
    simp only [FormalArg.smul, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hα,
      mul_div_cancel₀ _ hα]
  have h1 := Hs_mem_shift 𝔭 φ hs (l i) ((x i).smul (e i)) hij a (by have := hl i; omega)
    (jj.1 + 1) (by omega)
  refine (IntermediateField.adjoin_le_iff.2 ?_) h1
  rintro _ ⟨j', rfl⟩
  dsimp only
  rw [hz]
  have h2 := isog_func_rel_forward 𝔭 hD (l i) (x i) j'
  refine (IntermediateField.adjoin_le_iff.2 ?_) h2
  rintro _ ⟨j'', rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨i, j'', rfl⟩

/-! #### Eq. `sep`, normalization, eq. `midentity` -/

/-! Helpers for W2-8 (opus-w2). -/
/-- Polynomials over `𝔽_q` as `∑_{i < p^e} H_i^{p^e} X^i`. -/
theorem polynomial_pow_decomp (e : ℕ) (h : Polynomial Fq) :
    ∃ H : Fin (ringChar Fq ^ e) → Polynomial Fq,
      h = ∑ i, H i ^ (ringChar Fq ^ e) * Polynomial.X ^ (i : ℕ) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  set p := ringChar Fq
  set m := p ^ e
  have hm : 0 < m := pow_pos hp.pos e
  induction h using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨H, rfl⟩ := hf
    obtain ⟨H', rfl⟩ := hg
    refine ⟨H + H', ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, add_pow_char_pow, add_mul]
  | monomial j b =>
    obtain ⟨b', hb'⟩ := (bijective_iterateFrobenius Fq p e).2 b
    rw [iterateFrobenius_def] at hb'
    refine ⟨Pi.single ⟨j % m, Nat.mod_lt _ hm⟩ (Polynomial.C b' * Polynomial.X ^ (j / m)), ?_⟩
    rw [Finset.sum_eq_single ⟨j % m, Nat.mod_lt _ hm⟩]
    · simp only [Pi.single_eq_same, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_assoc,
        ← pow_add]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Nat.mul_comm, Nat.div_add_mod, ← hb']
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_pow (pow_ne_zero _ hp.ne_zero), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every element of `k = 𝔽_q(θ)` is `∑_{i < p^e} a_i^{p^e} θ^i`. -/
theorem ratFunc_pow_decomp (e : ℕ) (c : RatFunc Fq) :
    ∃ a : Fin (ringChar Fq ^ e) → RatFunc Fq,
      c = ∑ i, a i ^ (ringChar Fq ^ e) * RatFunc.X ^ (i : ℕ) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  set m := ringChar Fq ^ e
  have hm : 0 < m := pow_pos hp.pos e
  obtain ⟨H, hH⟩ := polynomial_pow_decomp e (c.num * c.denom ^ (m - 1))
  set g := algebraMap (Polynomial Fq) (RatFunc Fq) c.denom
  have hg : g ≠ 0 := by
    simp only [g, ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective Fq)]; exact c.denom_ne_zero
  refine ⟨fun i => algebraMap (Polynomial Fq) (RatFunc Fq) (H i) / g, ?_⟩
  have h1 : c = algebraMap (Polynomial Fq) (RatFunc Fq) (c.num * c.denom ^ (m - 1)) / g ^ m := by
    have key : algebraMap (Polynomial Fq) (RatFunc Fq) c.num / g = c := RatFunc.num_div_denom c
    rw [map_mul, map_pow]
    have : g ^ m = g * g ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    conv_lhs => rw [← key]
    rw [this]; field_simp; rfl
  rw [h1, hH, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, div_pow]
  ring

/-- Eq. `sep` for an abstract finite extension `E/k`: with `m` the inseparable degree, some
`z ∈ E` has `z^m = θ` and `E` is generated (as a field) by `z` and `E^m`. Route: `E^m ⊆ E_s`
(separable closure), `E_s = k-span of E_s^m` (`Field.span_map_pow_expChar_pow_eq_top_of_isSeparable`)
and `k = ⊕ k^m θ^i` give `E_s = E_s^m(θ)` of degree `≤ m` over `E_s^m`; Frobenius transport
`[E^m : E_s^m] = [E : E_s] = m` forces `E_s = E^m`, then `E = E_s(z)` by the same degree count. -/
theorem sep_structure_gen (E : Type*) [Field E] [Algebra (RatFunc Fq) E]
    [FiniteDimensional (RatFunc Fq) E] :
    ∃ z : E, z ^ Field.finInsepDegree (RatFunc Fq) E = algebraMap (RatFunc Fq) E RatFunc.X ∧
      ∀ x : E, x ∈ Subfield.closure
        (insert z (Set.range fun w : E => w ^ Field.finInsepDegree (RatFunc Fq) E)) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  set p := ringChar Fq
  have : CharP E p := charP_ringChar_G (Fq := Fq)
  have : ExpChar E p := ExpChar.prime hp
  have : CharP (RatFunc Fq) p := charP_ringChar_G (Fq := Fq) (C := RatFunc Fq)
  have : ExpChar (RatFunc Fq) p := ExpChar.prime hp
  set m := Field.finInsepDegree (RatFunc Fq) E
  obtain ⟨e, hme'⟩ := finInsepDegree_eq_pow (F := RatFunc Fq) (E := E) p
  have hme : m = p ^ e := hme'
  have hm0 : 0 < m := by rw [hme]; exact pow_pos hp.pos e
  set Fr : E →+* E := iterateFrobenius E p e
  have hFr : ∀ x, Fr x = x ^ m := fun x => by rw [iterateFrobenius_def, hme]
  set θ := algebraMap (RatFunc Fq) E RatFunc.X
  set Es := separableClosure (RatFunc Fq) E
  set Fs : Subfield E := Es.toSubfield
  set Em : Subfield E := (⊤ : Subfield E).map Fr
  set Fm : Subfield E := Fs.map Fr
  have hkFs : ∀ c : RatFunc Fq, algebraMap (RatFunc Fq) E c ∈ Fs := fun c => Es.algebraMap_mem c
  have hθFs : θ ∈ Fs := hkFs _
  have hpowFs : ∀ x : E, x ^ m ∈ Fs := by
    intro x
    have : FiniteDimensional Es E := Module.Finite.of_restrictScalars_finite (RatFunc Fq) Es E
    have hint : IsIntegral Es x := Algebra.IsIntegral.isIntegral x
    have hdvd := minpoly.degree_dvd hint
    rw [IsPurelyInseparable.minpoly_natDegree_eq] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hm' : m = Module.finrank Es E := rfl
    show x ^ m ∈ Es
    rw [hm', hc, pow_mul, ← IsPurelyInseparable.algebraMap_elemReduct_eq]
    exact pow_mem (IsPurelyInseparable.elemReduct Es x).2 c
  have hEmFs : Em ≤ Fs := by rintro _ ⟨x, -, rfl⟩; rw [hFr]; exact hpowFs x
  have hFmEm : Fm ≤ Em := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, trivial, rfl⟩
  have hFmFs : Fm ≤ Fs := hFmEm.trans hEmFs
  have hrelE : Fm.relfinrank Em = m := by
    rw [Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]; rfl
  have hθm : θ ^ m ∈ Fm := ⟨θ, hθFs, hFr θ⟩
  set A := IntermediateField.adjoin Fm {θ}
  have hθA : θ ∈ A := IntermediateField.mem_adjoin_simple_self Fm θ
  have hFmA : ∀ y ∈ Fm, y ∈ A := fun y hy => A.algebraMap_mem ⟨y, hy⟩
  have hAFs : A.toSubfield = Fs := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨⟨y, hy⟩, rfl⟩ | h)
      · exact hFmFs hy
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact hθFs
    · intro y hy
      have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := RatFunc Fq)
        (E := Es) p e (v := id) (by simp)
      have hmem : (⟨y, hy⟩ : Es) ∈ Submodule.span (RatFunc Fq)
          (Set.range fun w : Es => id w ^ p ^ e) := by rw [hspan]; trivial
      have key : ∀ u ∈ Submodule.span (RatFunc Fq) (Set.range fun w : Es => id w ^ p ^ e),
          (u : E) ∈ A := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨w, rfl⟩ := hu
          apply hFmA
          refine ⟨w, w.2, ?_⟩
          rw [hFr, hme]; rfl
        | zero => exact zero_mem _
        | add u v _ _ hu hv => exact add_mem hu hv
        | smul c u _ hu =>
          rw [show ((c • u : Es) : E) = c • (u : E) from rfl, Algebra.smul_def]
          refine mul_mem ?_ hu
          obtain ⟨a, ha⟩ := ratFunc_pow_decomp (Fq := Fq) e c
          rw [ha, map_sum]
          refine sum_mem fun i _ => ?_
          rw [map_mul, map_pow, map_pow]
          refine mul_mem (hFmA _ ⟨_, hkFs (a i), ?_⟩) (pow_mem hθA _)
          rw [hFr, hme]
      exact key _ hmem
  have hint : IsIntegral Fm θ := by
    refine ⟨Polynomial.X ^ m - Polynomial.C ⟨θ ^ m, hθm⟩, Polynomial.monic_X_pow_sub_C _ hm0.ne', ?_⟩
    simp [Polynomial.eval₂_sub]
    rw [sub_eq_zero]; rfl
  have hAfin : Module.finrank Fm A ≤ m ∧ 0 < Module.finrank Fm A := by
    rw [IntermediateField.adjoin.finrank hint]
    refine ⟨?_, minpoly.natDegree_pos hint⟩
    have hdvd : minpoly Fm θ ∣ Polynomial.X ^ m - Polynomial.C ⟨θ ^ m, hθm⟩ := by
      apply minpoly.dvd
      simp
      rw [sub_eq_zero]; rfl
    have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero hm0 _)
    rwa [Polynomial.natDegree_X_pow_sub_C] at this
  have h1 : (⊥ : IntermediateField Fm E).toSubfield = Fm := by
    rw [IntermediateField.bot_toSubfield]; exact Subfield.fieldRange_subtype Fm
  have hrelFs : Fm.relfinrank Fs = Module.finrank Fm A := by
    have := IntermediateField.relfinrank_bot_left A
    unfold IntermediateField.relfinrank at this
    rw [h1, hAFs] at this; exact this
  have hchain := Subfield.relfinrank_mul_relfinrank hFmEm hEmFs
  rw [hrelE, hrelFs] at hchain
  have hr : Em.relfinrank Fs = 1 := by
    rcases Nat.lt_or_ge (Em.relfinrank Fs) 1 with h | h
    · rw [Nat.lt_one_iff.1 h, mul_zero] at hchain; omega
    · by_contra hne
      have : 2 ≤ Em.relfinrank Fs := by omega
      have := Nat.mul_le_mul_left m this
      omega
  have hFsEm : Fs ≤ Em := (Subfield.relfinrank_eq_one_iff).1 hr
  obtain ⟨z, -, hz⟩ := hFsEm hθFs
  refine ⟨z, by rw [← hFr]; exact hz, ?_⟩
  set T := Subfield.closure (insert z (Fs : Set E))
  have hFsT : Fs ≤ T := fun y hy => Subfield.subset_closure (Set.mem_insert_of_mem _ hy)
  have hTmap : T.map Fr = Fs := by
    apply le_antisymm
    · rw [Subfield.map_le_iff_le_comap, Subfield.closure_le]
      rintro y (rfl | hy)
      · show Fr y ∈ Fs; rw [hz]; exact hθFs
      · show Fr y ∈ Fs; rw [hFr]; exact hpowFs y
    · rw [← hAFs, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨⟨y, ⟨w, hw, rfl⟩⟩, rfl⟩ | h)
      · exact ⟨w, hFsT hw, rfl⟩
      · rw [Set.mem_singleton_iff] at h; rw [h]
        exact ⟨z, Subfield.subset_closure (Set.mem_insert _ _), hz⟩
  have hrelT : Fs.relfinrank T = m := by
    rw [← Subfield.relfinrank_map_map Fs T Fr, hTmap, hrelFs]
    rw [hr, mul_one] at hchain; exact hchain.symm
  have hchain2 := Subfield.relfinrank_mul_relfinrank hFsT (le_top : T ≤ ⊤)
  rw [hrelT, Subfield.relfinrank_top_right (A := Fs)] at hchain2
  have hr' : T.relfinrank ⊤ = 1 := by
    have h2 : Module.finrank Fs E = m := rfl
    rw [h2] at hchain2
    have := Nat.eq_of_mul_eq_mul_left hm0 (hchain2.trans (mul_one m).symm)
    exact this
  have hTtop := (Subfield.relfinrank_eq_one_iff).1 hr'
  intro x
  have hx : x ∈ T := hTtop (Subfield.mem_top x)
  refine (Subfield.closure_le.2 ?_) hx
  rintro _ (rfl | hy)
  · exact Subfield.subset_closure (Set.mem_insert _ _)
  · obtain ⟨w, -, rfl⟩ := hFsEm hy
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨w, (hFr w).symm⟩)

/-- **W2-8 (M). Eq. `sep`.** With `m` the inseparable degree of `E = E_φ/k`: `θ^{1/m} ∈ E`,
`E^m/k` is separable, and `E = E^m(θ^{1/m})`. (`E^m = {x^m : x ∈ E}`.) Route: `[E:E^p] = p` for a
function field of one variable over a finite field; a nonconstant element is separating iff it is
not in `E^p`; extract `p`-th roots of `θ` while the extension is inseparable
(induction on `log_p m`); disjointness of separable and purely inseparable extensions. -/
theorem endField_sep {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    ∃ z ∈ endField φ, z ^ Field.finInsepDegree (RatFunc Fq) (endField φ) = theta Fq K ∧
      (∀ x ∈ endField φ, IsSeparable (RatFunc Fq) (x ^ Field.finInsepDegree (RatFunc Fq) (endField φ))) ∧
      (∀ x ∈ endField φ, x ∈ IntermediateField.adjoin (RatFunc Fq)
        ({z} ∪ {y | ∃ w ∈ endField φ, y = w ^ Field.finInsepDegree (RatFunc Fq) (endField φ)})) := by
  have := endField_finiteDimensional φ hs
  set E := endField φ
  set m := Field.finInsepDegree (RatFunc Fq) E
  obtain ⟨z, hz, hgen⟩ := sep_structure_gen (Fq := Fq) E
  refine ⟨z, z.2, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := congrArg (fun w : E => (w : K)) hz
    simpa [theta] using this
  · have : FiniteDimensional (RatFunc Fq) E := endField_finiteDimensional φ hs
    set y : E := ⟨x, hx⟩
    set Es := separableClosure (RatFunc Fq) E
    have : FiniteDimensional Es E := Module.Finite.of_restrictScalars_finite (RatFunc Fq) Es E
    have hint : IsIntegral Es y := Algebra.IsIntegral.isIntegral y
    have hdvd := minpoly.degree_dvd hint
    rw [IsPurelyInseparable.minpoly_natDegree_eq] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hm : Field.finInsepDegree (RatFunc Fq) E = Module.finrank Es E := rfl
    have hmem : y ^ Field.finInsepDegree (RatFunc Fq) E ∈ Es := by
      rw [hm, hc, pow_mul, ← IsPurelyInseparable.algebraMap_elemReduct_eq]
      exact pow_mem (IsPurelyInseparable.elemReduct Es y).2 c
    have hsep : IsSeparable (RatFunc Fq) (y ^ Field.finInsepDegree (RatFunc Fq) E) := hmem
    have h := minpoly.algHom_eq (E.val) E.val.injective (y ^ Field.finInsepDegree (RatFunc Fq) E)
    unfold IsSeparable
    have hval : E.val (y ^ Field.finInsepDegree (RatFunc Fq) E) =
        x ^ Field.finInsepDegree (RatFunc Fq) E := by simp [y]
    rw [← hval, h]
    exact hsep
  · set T := (IntermediateField.adjoin (RatFunc Fq)
      ({(z : K)} ∪ {y | ∃ w ∈ E, y = w ^ m})).toSubfield
    have hle : Subfield.closure (insert z (Set.range fun w : E => w ^ m)) ≤
        T.comap E.toSubfield.subtype := by
      rw [Subfield.closure_le]
      rintro _ (rfl | ⟨w, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl rfl)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨w, w.2, rfl⟩)
    exact hle (hgen ⟨x, hx⟩)

/-! #### Algebraicity and finiteness of `E_φ` in setting (F) (moved up by opus-c1u from Wave 3,
unchanged, so that `exists_isog_theta_root` can use `endField_finiteDimensional_rel`) -/

/-- Helper for W3-N0': the coefficients of `φ_T` are algebraic over `k`. -/
theorem phiCoeffsG_mem_algebraicClosure {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (l : ℕ) :
    φ.phiCoeffsG l ∈ algebraicClosure (RatFunc Fq) C := by
  rw [mem_algebraicClosure_iff]
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · exact isAlgebraic_algebraMap _
  · exact φ.κ_alg l

/-- Helper for W3-N0': coefficients of endomorphisms are algebraic over `k` (downward induction:
`b_n` solves `κ_r X^{q^r} - κ_r^{q^n} X = s` with `s` algebraic). -/
theorem morph_coeff_mem_algebraicClosure {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) {b : ℕ → C} (hb : IsMorphG φ φ b) (n : ℕ) :
    b n ∈ algebraicClosure (RatFunc Fq) C := by
  set A := algebraicClosure (RatFunc Fq) C
  obtain ⟨-, -, ⟨N, hN⟩, heq⟩ := hb
  set q := Fintype.card Fq
  set c := φ.phiCoeffsG
  have hc : ∀ l, c l ∈ A := phiCoeffsG_mem_algebraicClosure φ
  have hr0 : φ.r ≠ 0 := φ.r_pos.ne'
  have hcr : c φ.r = φ.κ φ.r := by simp [c, DrinfeldData.phiCoeffsG, hr0]
  have hcz : ∀ l, φ.r < l → c l = 0 := by
    intro l hl
    simp only [c, DrinfeldData.phiCoeffsG, show l ≠ 0 by omega, ite_false]
    exact φ.κ_supp l (Or.inr hl)
  have hq : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq); omega
  have step : ∀ n, (∀ j, n < j → b j ∈ A) → b n ∈ A := by
    intro n H
    set M := n + φ.r
    have hM := congrFun heq M
    simp only [addCompG] at hM
    have hnmem : n ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    have hrmem : φ.r ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hnmem, ← Finset.add_sum_erase _ _ hrmem] at hM
    have hL : ∑ j ∈ (Finset.range (M + 1)).erase n, b j * c (M - j) ^ q ^ j ∈ A := by
      refine sum_mem fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hj
      rcases Nat.lt_or_gt_of_ne hj.1 with h | h
      · rw [hcz (M - j) (by omega)]
        rw [zero_pow (pow_ne_zero _ (by omega)), mul_zero]; exact zero_mem _
      · exact mul_mem (H j h) (pow_mem (hc _) _)
    have hR : ∑ l ∈ (Finset.range (M + 1)).erase φ.r, c l * b (M - l) ^ q ^ l ∈ A := by
      refine sum_mem fun l hl => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hl
      rcases Nat.lt_or_gt_of_ne hl.1 with h | h
      · exact mul_mem (hc _) (pow_mem (H _ (by omega)) _)
      · rw [hcz l h, zero_mul]; exact zero_mem _
    have hMn : M - n = φ.r := by omega
    have hMr : M - φ.r = n := by omega
    rw [hMn, hMr, hcr] at hM
    -- κ_r b_n^{q^r} - κ_r^{q^n} b_n ∈ A
    set s : A := ⟨_, sub_mem hL hR⟩
    set κA : A := ⟨φ.κ φ.r, by rw [← hcr]; exact hc _⟩
    have hκA : κA ≠ 0 := fun h => φ.κ_top (congrArg Subtype.val h)
    let p : Polynomial A := Polynomial.C κA * Polynomial.X ^ (q ^ φ.r) -
      Polynomial.C (κA ^ (q ^ n)) * Polynomial.X - Polynomial.C s
    have hqr : 2 ≤ q ^ φ.r := le_trans hq (le_self_pow (by omega) hr0)
    have hp0 : p ≠ 0 := by
      intro h
      have := congrArg (fun p : Polynomial A => p.coeff (q ^ φ.r)) h
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, if_true, Polynomial.coeff_zero] at this
      rw [if_neg (by omega), if_neg (by omega)] at this
      simp at this
      exact hκA this
    have halgA : IsAlgebraic A (b n) := by
      refine ⟨p, hp0, ?_⟩
      simp only [p, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Polynomial.aeval_X, map_pow]
      simp only [s, κA, IntermediateField.algebraMap_apply]
      linear_combination -hM
    exact mem_algebraicClosure_iff.2 (halgA.restrictScalars_of_isIntegral (RatFunc Fq))
  have key : ∀ i n, N ≤ n + i → b n ∈ A := by
    intro i
    induction i with
    | zero =>
      intro n hn
      exact step n fun j hj => by rw [hN j (by omega)]; exact zero_mem _
    | succ i ih =>
      intro n hn
      exact step n fun j hj => ih j (by omega)
  exact key N n (by omega)

/-- Helper for W3-N0': ring homomorphisms commute with `addCompG`. -/
theorem addCompG_map_hom {R S : Type*} [Field R] [Field S] (f : R →+* S) (Q : ℕ)
    (a b : ℕ → R) (n : ℕ) : addCompG Q (fun i => f (a i)) (fun i => f (b i)) n = f (addCompG Q a b n) := by
  simp [addCompG, map_sum, map_mul, map_pow]

/-- Helper for W3-N0' (M). The endomorphism field is finite over `k` over any algebraically closed
field (setting (F)). Route: coefficients of endomorphisms are algebraic over `k` (downward
induction on the coefficients of `P ∘ φ_T = φ_T ∘ P`, each solving a nonzero additive equation
`κ_r X^{q^r} - κ_r^{q^j} X = ...`, `morph_coeff_mem_algebraicClosure`), so `E_φ` lies in the
algebraic closure `k̄ ⊆ C`; embed `k̄` into `Cinf Fq` and compare with
`endField_finiteDimensional` there. -/
theorem endField_finiteDimensional_rel {C : Type*} [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C) (hs : φ.s = 1) :
    FiniteDimensional (RatFunc Fq) (endField φ) := by
  set A := algebraicClosure (RatFunc Fq) C
  have : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  let σ : A →ₐ[RatFunc Fq] Cinf Fq := IsAlgClosed.lift
  have hσ : Function.Injective σ := σ.toRingHom.injective
  have hc := phiCoeffsG_mem_algebraicClosure φ
  have hκ : ∀ j, φ.κ j ∈ A := fun j => mem_algebraicClosure_iff.2 (φ.κ_alg j)
  let φ' : DrinfeldData Fq (Cinf Fq) :=
    { s := φ.s, s_pos := φ.s_pos, r := φ.r, r_pos := φ.r_pos
      κ := fun j => σ ⟨φ.κ j, hκ j⟩
      κ_alg := fun j => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq)
        (⟨φ.κ j, hκ j⟩ : A)).algHom σ
      κ_top := fun h => φ.κ_top (by
        have := hσ (h.trans (map_zero σ).symm)
        exact congrArg Subtype.val this)
      κ_supp := fun j hj => by
        have : (⟨φ.κ j, hκ j⟩ : A) = 0 := Subtype.ext (φ.κ_supp j hj)
        rw [this, map_zero] }
  have hφ'c : ∀ l, φ'.phiCoeffsG l = σ ⟨φ.phiCoeffsG l, hc l⟩ := by
    intro l
    by_cases hl : l = 0
    · subst hl
      have : (⟨φ.phiCoeffsG 0, hc 0⟩ : A) = algebraMap (RatFunc Fq) A RatFunc.X := by
        apply Subtype.ext; simp [DrinfeldData.phiCoeffsG, theta]
      rw [this, AlgHom.commutes]
      simp [DrinfeldData.phiCoeffsG, theta]
    · simp only [DrinfeldData.phiCoeffsG, hl, ite_false]
      rfl
  have hφ's : φ'.s = 1 := hs
  have hdiff : ∀ d ∈ endDiffs φ, ∃ h : d ∈ A, σ ⟨d, h⟩ ∈ endDiffs φ' := by
    rintro d ⟨b, hb, rfl⟩
    have hbA := morph_coeff_mem_algebraicClosure φ hb
    refine ⟨hbA 0, fun n => σ ⟨b n, hbA n⟩, ⟨hφ's, hφ's, ?_⟩, rfl⟩
    obtain ⟨-, -, ⟨N, hN⟩, heq⟩ := hb
    refine ⟨⟨N, fun i hi => ?_⟩, ?_⟩
    · have : (⟨b i, hbA i⟩ : A) = 0 := Subtype.ext (hN i hi)
      simp only [this, map_zero]
    · have heqA : addCompG (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
          (fun l => ⟨φ.phiCoeffsG l, hc l⟩) =
          addCompG (Fintype.card Fq) (fun l => ⟨φ.phiCoeffsG l, hc l⟩)
            (fun n => (⟨b n, hbA n⟩ : A)) := by
        funext M
        apply A.val.toRingHom.injective
        have h1 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
          (fun l => ⟨φ.phiCoeffsG l, hc l⟩) M
        have h2 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq)
          (fun l => (⟨φ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
        rw [← h1, ← h2]
        exact congrFun heq M
      funext M
      have e1 := addCompG_map_hom σ.toRingHom (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
        (fun l => ⟨φ.phiCoeffsG l, hc l⟩) M
      have e2 := addCompG_map_hom σ.toRingHom (Fintype.card Fq)
        (fun l => (⟨φ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
      have hfun : φ'.phiCoeffsG = fun l => σ ⟨φ.phiCoeffsG l, hc l⟩ := funext hφ'c
      rw [hfun, e1, e2, heqA]
  set S : Set A := {a | (a : C) ∈ endDiffs φ}
  set EA := IntermediateField.adjoin (RatFunc Fq) S
  have hE' : FiniteDimensional (RatFunc Fq) (endField φ') := endField_finiteDimensional φ' hφ's
  have hle' : EA.map σ ≤ endField φ' := by
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨h, hmem⟩ := hdiff a ha
    exact IntermediateField.subset_adjoin _ _ hmem
  have h1 : FiniteDimensional (RatFunc Fq) (EA.map σ) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle').toLinearMap
      (IntermediateField.inclusion_injective hle')
  have h2 : FiniteDimensional (RatFunc Fq) EA :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap EA σ).symm.toLinearEquiv
  have h3 : FiniteDimensional (RatFunc Fq) (EA.map A.val) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap EA A.val).toLinearEquiv
  have hle : endField φ ≤ EA.map A.val := by
    apply IntermediateField.adjoin_le_iff.2
    intro d hd
    obtain ⟨h, -⟩ := hdiff d hd
    exact ⟨⟨d, h⟩, IntermediateField.subset_adjoin _ _ hd, rfl⟩
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

/-! #### Helpers for `exists_normData` (opus-pc3) -/

section NormHelpers
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem isMorphG_phiCoeffsG (φ : DrinfeldData Fq C) (hs : φ.s = 1) :
    IsMorphG φ φ φ.phiCoeffsG :=
  ⟨hs, hs, ⟨φ.r, phiCoeffsG_support φ⟩, rfl⟩

theorem isMorphG_pow_endo {φ : DrinfeldData Fq C} {D : ℕ → C} (hD : IsMorphG φ φ D) (k : ℕ) :
    IsMorphG φ φ (addCompPowG (Fintype.card Fq) D k) := by
  induction k with
  | zero => exact (isMorphG_id φ hD.1).1
  | succ k ih => exact isMorphG_comp_any ih hD

/-- Uniqueness of morphisms with given differential: an endomorphism `D` with `(D 0)^m = θ`
satisfies `D^{∘m} = φ_T`. -/
theorem addCompPowG_eq_phi_of_diff {φ : DrinfeldData Fq C} {D : ℕ → C} (hD : IsMorphG φ φ D)
    (m : ℕ) (h0 : D 0 ^ m = theta Fq C) :
    addCompPowG (Fintype.card Fq) D m = φ.phiCoeffsG := by
  by_contra hne
  have hsub := isMorphG_sub (isMorphG_pow_endo hD m) (isMorphG_phiCoeffsG φ hD.1)
  apply IsMorphG.coeff_zero_ne_zero hsub (sub_ne_zero.2 hne)
  simp [addCompPowG_zero, h0, DrinfeldData.phiCoeffsG]

/-- The module `φ^♮` with `φ^♮_T = D^{(m)}` (`D` of degree `d ≥ 1`). -/
def natModule (D : ℕ → C) (m d : ℕ) (hd : 0 < d) (hDt : D d ≠ 0) (hm : m ≠ 0)
    (halg : ∀ j, IsAlgebraic (RatFunc Fq) (D j)) (hD : ∀ i, d < i → D i = 0) :
    DrinfeldData Fq C where
  s := 1
  s_pos := one_pos
  r := d
  r_pos := hd
  κ := fun j => if j = 0 then 0 else D j ^ m
  κ_alg := fun j => by
    split_ifs
    · exact isAlgebraic_zero
    · exact (halg j).pow m
  κ_top := by simp [hd.ne', hDt, hm]
  κ_supp := fun j hj => by
    rcases hj with rfl | hj
    · simp
    · simp [hD j hj, hm]

theorem theta_ne_zero_rsh : theta Fq C ≠ 0 := by
  intro h
  have : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap (RatFunc Fq) C 0 := by
    rw [map_zero]; exact h
  exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) C).injective this)

theorem theta_ne_one_rsh : theta Fq C ≠ 1 := by
  intro h
  have : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap (RatFunc Fq) C 1 := by
    rw [map_one]; exact h
  have h2 := (algebraMap (RatFunc Fq) C).injective this
  have h3 := congrArg RatFunc.intDegree h2
  simp at h3

/-! #### W2-9a split (opus-c1u): algebraic construction of `φ'` and `D`

Instead of the uniformization route of `sec:norm` we use the purely algebraic equivalent.
Write `z = θ^{1/m} ∈ E_φ` (`sep_structure_gen`) as `z = dU / α` with `U ∈ End(φ)` and
`α = θ^j - θ^i` the differential of `B = φ_{T^j} - φ_{T^i}` (`endField_eq_div`). With
`u = U`, `a = B`, `t = φ_T` acting on `C`, one has `u^m = a^m t` (uniqueness of morphisms with
given differential). The finite `𝔽_q`-space `H = ∑_{i<m} u^i(ker a^i)` (the image of the lattice
`∑ z^i Λ` under `e_Λ`) is `t`-stable and satisfies `a x ∈ H ⇒ u x ∈ H`. Its subspace polynomial
`P` (normalized `P 0 = 1`) gives `φ' = φ/H` with `P ∘ φ_T = φ'_T ∘ P`, and `D ∘ P ∘ B = P ∘ U`
defines `D ∈ End(φ')` with `dD = z`. All coefficients are algebraic since `H ⊆ k̄`. -/

variable (Fq) in
/-- The additive polynomial `x ↦ ∑_{i ≤ N} b_i x^{q^i}` as an `𝔽_q`-linear map. -/
def addLinG [Algebra Fq C] (N : ℕ) (b : ℕ → C) : C →ₗ[Fq] C where
  toFun := evA Fq N b
  map_add' := evA_add_x N b
  map_smul' := fun c x => by
    simp only [RingHom.id_apply, Algebra.smul_def]
    unfold evA
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, FiniteField.pow_card_pow]
    ring

theorem addLinG_apply [Algebra Fq C] (N : ℕ) (b : ℕ → C) (x : C) :
    addLinG Fq N b x = evA Fq N b x := rfl

/-- The roots of `X^q - X` in `C` are the elements of `𝔽_q`. -/
theorem pow_card_eq_self_iff [Algebra Fq C] (w : C) :
    w ^ Fintype.card Fq = w ↔ ∃ c : Fq, algebraMap Fq C c = w := by
  constructor
  · intro hw
    set f := algebraMap Fq C
    have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
    set p : Polynomial C := Polynomial.X ^ Fintype.card Fq - Polynomial.X with hp
    have hdeg : p.natDegree = Fintype.card Fq := Polynomial.natDegree_X_pow_sub_X hq
    have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have himg : Finset.univ.image f ⊆ p.roots.toFinset := by
      intro y hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
      simp [p, ← map_pow, FiniteField.pow_card]
    have hcard : (Finset.univ.image f).card = Fintype.card Fq := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    have hle : p.roots.toFinset.card ≤ Fintype.card Fq :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg.le)
    have heq := Finset.eq_of_subset_of_card_le himg (by omega)
    have hwm : w ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
      simp [p, hw]
    rw [← heq] at hwm
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hwm
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

/-- `exists_subspacePoly` with `P 0 ≠ 0` (induction on `s`). -/
theorem exists_subspacePoly_aux [Algebra Fq C] (S : Subfield C) (s : Finset C)
    (hs : ∀ v ∈ s, v ∈ S) :
    ∃ (N : ℕ) (P : ℕ → C), (∀ i, N < i → P i = 0) ∧ P N ≠ 0 ∧ P 0 ≠ 0 ∧ (∀ i, P i ∈ S) ∧
      ∀ x, evA Fq N P x = 0 ↔ x ∈ Submodule.span Fq (s : Set C) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, addIdG, fun i hi => by simp [addIdG]; omega, by simp [addIdG], by simp [addIdG],
      fun i => ?_, fun x => ?_⟩
    · unfold addIdG; split_ifs
      · exact one_mem _
      · exact zero_mem _
    · simp [evA, addIdG]
  | insert v s hv ih =>
    obtain ⟨N, P, hPs, hPN, hP0, hPS, hPz⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    have hvS : v ∈ S := hs v (Finset.mem_insert_self v s)
    rw [Finset.coe_insert]
    by_cases hvm : v ∈ Submodule.span Fq (s : Set C)
    · refine ⟨N, P, hPs, hPN, hP0, hPS, fun x => ?_⟩
      rw [Submodule.span_insert_eq_span hvm]; exact hPz x
    · set w := evA Fq N P v with hwdef
      have hw : w ≠ 0 := fun h => hvm ((hPz v).1 h)
      have hwS : w ∈ S := by
        rw [hwdef]; unfold evA
        exact sum_mem fun i _ => mul_mem (hPS i) (pow_mem hvS _)
      have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
      have hq1 : w ^ Fintype.card Fq = w ^ (Fintype.card Fq - 1) * w := by
        rw [← pow_succ]; congr 1; omega
      set Q : ℕ → C := fun n => if n = 0 then -w ^ (Fintype.card Fq - 1) else if n = 1 then 1 else 0
        with hQdef
      have hQs : ∀ i, 1 < i → Q i = 0 := fun i hi => by
        simp only [hQdef]; rw [if_neg (by omega), if_neg (by omega)]
      have hQS : ∀ i, Q i ∈ S := fun i => by
        simp only [hQdef]
        split_ifs
        · exact neg_mem (pow_mem hwS _)
        · exact one_mem _
        · exact zero_mem _
      have hev : ∀ y, evA Fq 1 Q y = y ^ Fintype.card Fq - w ^ (Fintype.card Fq - 1) * y := by
        intro y; simp [evA, Finset.sum_range_succ, hQdef]; ring
      refine ⟨1 + N, addCompG (Fintype.card Fq) Q P, fun n hn => addCompG_support_le Fq hQs hPs hn,
        ?_, ?_, ?_, ?_⟩
      · rw [addCompG_coeff_top Fq hQs hPs]; simp [hQdef, hPN]
      · rw [addCompG_zero_apply]; simp [hQdef, hw, hP0]
      · intro n; unfold addCompG
        exact sum_mem fun i _ => mul_mem (hQS i) (pow_mem (hPS _) _)
      · intro x
        rw [evA_comp hQs hPs, hev, Submodule.mem_span_insert]
        constructor
        · intro h
          have hyw : (evA Fq N P x / w) ^ Fintype.card Fq = evA Fq N P x / w := by
            rw [div_pow, div_eq_div_iff (pow_ne_zero _ hw) hw, sub_eq_zero.1 h, hq1]; ring
          obtain ⟨c, hc⟩ := (pow_card_eq_self_iff (evA Fq N P x / w)).1 hyw
          refine ⟨c, x - c • v, (hPz _).1 ?_, by abel⟩
          rw [← addLinG_apply, map_sub, map_smul, addLinG_apply, addLinG_apply, Algebra.smul_def,
            hc, ← hwdef, div_mul_cancel₀ _ hw, sub_self]
        · rintro ⟨c, z, hz, rfl⟩
          have : evA Fq N P (c • v + z) = algebraMap Fq C c * w := by
            rw [← addLinG_apply, map_add, map_smul, addLinG_apply, addLinG_apply, (hPz z).2 hz,
              add_zero, Algebra.smul_def]
          rw [this, mul_pow, ← map_pow, FiniteField.pow_card, hq1]; ring

/-- **Subspace polynomial.** The `𝔽_q`-span of a finite set `s` is the zero set of a separable
additive polynomial with constant coefficient one, whose coefficients lie in any subfield
containing `s` (Goss, *Basic Structures*, Cor. 1.2.2; induction `P' = (X^q - P(v)^{q-1}X) ∘ P`). -/
theorem exists_subspacePoly [Algebra Fq C] (S : Subfield C) (s : Finset C)
    (hs : ∀ v ∈ s, v ∈ S) :
    ∃ (N : ℕ) (P : ℕ → C), (∀ i, N < i → P i = 0) ∧ P N ≠ 0 ∧ P 0 = 1 ∧ (∀ i, P i ∈ S) ∧
      ∀ x, evA Fq N P x = 0 ↔ x ∈ Submodule.span Fq (s : Set C) := by
  obtain ⟨N, P, hPs, hPN, hP0, hPS, hPz⟩ := exists_subspacePoly_aux (Fq := Fq) S s hs
  refine ⟨N, fun i => (P 0)⁻¹ * P i, fun i hi => by simp [hPs i hi], by simp [hPN, hP0],
    by simp [hP0], fun i => mul_mem (inv_mem (hPS 0)) (hPS i), fun x => ?_⟩
  have : evA Fq N (fun i => (P 0)⁻¹ * P i) x = (P 0)⁻¹ * evA Fq N P x := by
    unfold evA; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, mul_eq_zero, or_iff_right (inv_ne_zero hP0), hPz]

/-- Exact right division: an additive `f` vanishing on the zeros of a separable additive `P`
factors as `g ∘ P`. -/
theorem exists_right_factor [IsAlgClosed C] {P : ℕ → C} {A : ℕ} (hPs : ∀ i, A < i → P i = 0)
    (hPA : P A ≠ 0) (hP0 : P 0 ≠ 0) {f : ℕ → C} {M : ℕ} (hfs : ∀ i, M < i → f i = 0)
    (hvan : ∀ x, evA Fq A P x = 0 → evA Fq M f x = 0) :
    ∃ g : ℕ → C, (∃ N, ∀ i, N < i → g i = 0) ∧ addCompG (Fintype.card Fq) g P = f := by
  obtain ⟨g, ⟨Ng, hNg⟩, hdiv⟩ := addCompG_right_div (Fq := Fq) hPs hPA (M + 1) f
    (fun n hn => hfs n (by omega))
  refine ⟨g, ⟨Ng, hNg⟩, ?_⟩
  have hgPs : ∀ n, Ng + A < n → addCompG (Fintype.card Fq) g P n = 0 :=
    fun n hn => addCompG_support_le Fq hNg hPs hn
  rcases Nat.eq_zero_or_pos A with hA0 | hApos
  · funext n; exact (sub_eq_zero.1 (hdiv n (by omega))).symm
  · have hvan' : ∀ x, evA Fq A P x = 0 →
        evA Fq (A - 1) (f - addCompG (Fintype.card Fq) g P) x = 0 := by
      intro x hx
      have hsupp : ∀ n, A - 1 < n → (f - addCompG (Fintype.card Fq) g P) n = 0 :=
        fun n hn => hdiv n (by omega)
      rw [← evA_eq_of_le (N := M + Ng + A) hsupp (by omega), evA_sub,
        evA_eq_of_le hfs (by omega), evA_eq_of_le hgPs (by omega), evA_comp hNg hPs, hx,
        evA_zero_x, hvan x hx, sub_zero]
    have hz := evA_vanish_imp_zero (Fq := Fq) hPs hPA hP0 hApos hvan'
    funext n
    refine (sub_eq_zero.1 ?_).symm
    rcases Nat.lt_or_ge n A with hn | hn
    · exact hz n (by omega)
    · exact hdiv n hn

/-- The right factor has coefficients in any subfield containing those of `P` and `g ∘ P`
(downward recursion on the coefficients). -/
theorem right_factor_mem {S : Subfield C} {P g f : ℕ → C} {A : ℕ} (hPs : ∀ i, A < i → P i = 0)
    (hPA : P A ≠ 0) (hg : ∃ N, ∀ i, N < i → g i = 0) (hPS : ∀ i, P i ∈ S) (hfS : ∀ i, f i ∈ S)
    (h : addCompG (Fintype.card Fq) g P = f) : ∀ i, g i ∈ S := by
  obtain ⟨N, hN⟩ := hg
  have step : ∀ n, (∀ j, n < j → g j ∈ S) → g n ∈ S := by
    intro n H
    have hM := congrFun h (n + A)
    simp only [addCompG] at hM
    have hnmem : n ∈ Finset.range (n + A + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hnmem, Nat.add_sub_cancel_left] at hM
    have hR : ∑ i ∈ (Finset.range (n + A + 1)).erase n,
        g i * P (n + A - i) ^ Fintype.card Fq ^ i ∈ S := by
      refine sum_mem fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hi
      rcases Nat.lt_or_gt_of_ne hi.1 with hlt | hgt
      · rw [hPs (n + A - i) (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
        exact zero_mem _
      · exact mul_mem (H i hgt) (pow_mem (hPS _) _)
    obtain ⟨R, hRS, hReq⟩ : ∃ R ∈ S, g n * P A ^ Fintype.card Fq ^ n + R = f (n + A) :=
      ⟨_, hR, hM⟩
    have hPA' : P A ^ Fintype.card Fq ^ n ≠ 0 := pow_ne_zero _ hPA
    have hgn : g n = (f (n + A) - R) / P A ^ Fintype.card Fq ^ n := by
      rw [eq_div_iff hPA', ← hReq]; ring
    rw [hgn]
    exact div_mem (sub_mem (hfS _) hRS) (pow_mem (hPS A) _)
  have key : ∀ k n, N ≤ n + k → g n ∈ S := by
    intro k
    induction k with
    | zero => intro n hn; exact step n fun j hj => by rw [hN j (by omega)]; exact zero_mem _
    | succ k ih => intro n hn; exact step n fun j hj => ih j (by omega)
  exact fun i => key N i (by omega)

/-- Right cancellation of a nonzero additive polynomial. -/
theorem addCompG_right_cancel {X B : ℕ → C} (hX : ∃ N, ∀ i, N < i → X i = 0)
    (hB : ∃ N, ∀ i, N < i → B i = 0) (hB0 : B ≠ 0) (h : addCompG (Fintype.card Fq) X B = 0) :
    X = 0 := by
  by_contra hne
  obtain ⟨A, hA, hAs⟩ := exists_top_coeff hX hne
  obtain ⟨A', hA', hA's⟩ := exists_top_coeff hB hB0
  have := addCompG_coeff_top Fq hAs hA's
  rw [h] at this
  exact mul_ne_zero hA (pow_ne_zero _ hA') this.symm

/-- **Quotient module** `φ / ker P`: if the zero set of a separable additive `P` with algebraic
coefficients is `φ_T`-stable, then `P ∘ φ_T = φ'_T ∘ P` for a Drinfeld module `φ'`. -/
theorem exists_quotient_module [IsAlgClosed C] (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    {P : ℕ → C} {A : ℕ} (hPs : ∀ i, A < i → P i = 0) (hPA : P A ≠ 0) (hP0 : P 0 ≠ 0)
    (halg : ∀ i, IsAlgebraic (RatFunc Fq) (P i))
    (hstab : ∀ x, evA Fq A P x = 0 → evA Fq A P (evA Fq φ.r φ.phiCoeffsG x) = 0) :
    ∃ φ' : DrinfeldData Fq C, IsMorphG φ φ' P := by
  classical
  set f := addCompG (Fintype.card Fq) P φ.phiCoeffsG with hfdef
  have hφs := phiCoeffsG_support φ
  have hfs : ∀ n, A + φ.r < n → f n = 0 := fun n hn => addCompG_support_le Fq hPs hφs hn
  have hfvan : ∀ x, evA Fq A P x = 0 → evA Fq (A + φ.r) f x = 0 := by
    intro x hx; rw [evA_comp hPs hφs]; exact hstab x hx
  obtain ⟨g, hgs, hgP⟩ := exists_right_factor hPs hPA hP0 hfs hfvan
  have hftop : f (A + φ.r) ≠ 0 := by
    rw [hfdef, addCompG_coeff_top Fq hPs hφs]
    exact mul_ne_zero hPA (pow_ne_zero _ (phiCoeffsG_top φ))
  have hgne : g ≠ 0 := by
    rintro rfl; rw [addCompG_zero_left] at hgP; exact hftop (by rw [← hgP]; rfl)
  obtain ⟨R, hgR, hgRs⟩ := exists_top_coeff hgs hgne
  have htop := addCompG_coeff_top Fq hgRs hPs
  have hR : R = φ.r := by
    rcases lt_trichotomy R φ.r with h | h | h
    · exfalso; apply hftop; rw [← hgP]; exact addCompG_support_le Fq hgRs hPs (by omega)
    · exact h
    · exfalso
      rw [hgP, hfs (R + A) (by omega)] at htop
      exact mul_ne_zero hgR (pow_ne_zero _ hPA) htop.symm
  subst hR
  have hg0 : g 0 = theta Fq C := by
    have h0 := congrFun hgP 0
    rw [addCompG_zero_apply, hfdef, addCompG_zero_apply] at h0
    have : g 0 * P 0 = theta Fq C * P 0 := by
      rw [h0, mul_comm]; simp [DrinfeldData.phiCoeffsG]
    exact mul_right_cancel₀ hP0 this
  set S := (algebraicClosure (RatFunc Fq) C).toSubfield
  have hgS := right_factor_mem (S := S) hPs hPA hgs (fun i => mem_algebraicClosure_iff.2 (halg i))
    (fun n => by
      rw [hfdef]; unfold addCompG
      exact sum_mem fun i _ => mul_mem (mem_algebraicClosure_iff.2 (halg i))
        (pow_mem (phiCoeffsG_mem_algebraicClosure φ _) _)) hgP
  let φ' : DrinfeldData Fq C :=
    { s := 1
      s_pos := one_pos
      r := φ.r
      r_pos := φ.r_pos
      κ := fun j => if j = 0 then 0 else g j
      κ_alg := fun j => by
        split_ifs
        · exact isAlgebraic_zero
        · exact mem_algebraicClosure_iff.1 (hgS j)
      κ_top := by simp [φ.r_pos.ne', hgR]
      κ_supp := fun j hj => by
        rcases hj with rfl | hj
        · simp
        · simp [hgRs j hj, show j ≠ 0 by omega] }
  have hφ'c : φ'.phiCoeffsG = g := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [DrinfeldData.phiCoeffsG, hg0]
    · simp [DrinfeldData.phiCoeffsG, φ', hj]
  refine ⟨φ', hs, rfl, ⟨A, hPs⟩, ?_⟩
  rw [hφ'c, hgP]

/-- **Endomorphism of the quotient.** If `P ∘ U` vanishes on the zeros of `P ∘ B` (`U, B`
endomorphisms of `φ`, `B ≠ 0`), then `D ∘ P ∘ B = P ∘ U` for an endomorphism `D` of `φ'`. -/
theorem exists_endo_of_kernel [IsAlgClosed C] {φ φ' : DrinfeldData Fq C} {P U B : ℕ → C}
    (hP : IsMorphG φ φ' P) (hPne : P ≠ 0) (hU : IsMorphG φ φ U) (hB : IsMorphG φ φ B)
    (hBne : B ≠ 0) {NP NU NB : ℕ} (hPs : ∀ i, NP < i → P i = 0) (hUs : ∀ i, NU < i → U i = 0)
    (hBs : ∀ i, NB < i → B i = 0)
    (hker : ∀ x, evA Fq NP P (evA Fq NB B x) = 0 → evA Fq NP P (evA Fq NU U x) = 0) :
    ∃ D : ℕ → C, IsMorphG φ' φ' D ∧ D 0 * B 0 = U 0 := by
  classical
  have hP0 : P 0 ≠ 0 := IsMorphG.coeff_zero_ne_zero hP hPne
  have hB0 : B 0 ≠ 0 := IsMorphG.coeff_zero_ne_zero hB hBne
  obtain ⟨TP, hPT, hPTs⟩ := exists_top_coeff ⟨NP, hPs⟩ hPne
  obtain ⟨TB, hBT, hBTs⟩ := exists_top_coeff ⟨NB, hBs⟩ hBne
  have hTP : TP ≤ NP := by by_contra h; exact hPT (hPs TP (by omega))
  have hTB : TB ≤ NB := by by_contra h; exact hBT (hBs TB (by omega))
  set Bp := addCompG (Fintype.card Fq) P B with hBpdef
  set f := addCompG (Fintype.card Fq) P U with hfdef
  have hBps : ∀ n, TP + TB < n → Bp n = 0 := fun n hn => addCompG_support_le Fq hPTs hBTs hn
  have hBpt : Bp (TP + TB) ≠ 0 := by
    rw [hBpdef, addCompG_coeff_top Fq hPTs hBTs]; exact mul_ne_zero hPT (pow_ne_zero _ hBT)
  have hBp0 : Bp 0 ≠ 0 := by rw [hBpdef, addCompG_zero_apply]; exact mul_ne_zero hP0 hB0
  have hfs : ∀ n, NP + NU < n → f n = 0 := fun n hn => addCompG_support_le Fq hPs hUs hn
  obtain ⟨D, ⟨ND, hND⟩, hDB⟩ := exists_right_factor hBps hBpt hBp0 hfs (fun x hx => by
    rw [evA_comp hPs hUs]
    apply hker
    rw [evA_comp hPTs hBTs] at hx
    rw [evA_eq_of_le hBTs hTB, evA_eq_of_le hPTs hTP]; exact hx)
  obtain ⟨hφs1, hφ's1, ⟨NP', hNP'⟩, hPc⟩ := hP
  obtain ⟨-, -, -, hUc⟩ := hU
  obtain ⟨-, -, -, hBc⟩ := hB
  set c := φ.phiCoeffsG
  set c' := φ'.phiCoeffsG
  have key : addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) D c') Bp =
      addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) c' D) Bp := by
    calc addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) D c') Bp
        = addCompG (Fintype.card Fq) D (addCompG (Fintype.card Fq)
            (addCompG (Fintype.card Fq) c' P) B) := by simp only [hBpdef, addCompG_assoc Fq]
      _ = addCompG (Fintype.card Fq) D (addCompG (Fintype.card Fq)
            (addCompG (Fintype.card Fq) P c) B) := by rw [hPc]
      _ = addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) D Bp) c := by
            rw [addCompG_assoc Fq P c B, ← hBc]; simp only [hBpdef, addCompG_assoc Fq]
      _ = addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) P c) U := by
            rw [hDB, hfdef, addCompG_assoc Fq, hUc, addCompG_assoc Fq]
      _ = addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) c' P) U := by rw [hPc]
      _ = addCompG (Fintype.card Fq) (addCompG (Fintype.card Fq) c' D) Bp := by
            rw [addCompG_assoc Fq, addCompG_assoc Fq, hDB]
  have hX := addCompG_right_cancel (Fq := Fq)
    (X := addCompG (Fintype.card Fq) D c' - addCompG (Fintype.card Fq) c' D)
    ⟨ND + φ'.r + φ'.r + ND, fun n hn => by
      simp only [Pi.sub_apply]
      rw [addCompG_support_le Fq hND (phiCoeffsG_support φ') (by omega),
        addCompG_support_le Fq (phiCoeffsG_support φ') hND (by omega), sub_zero]⟩
    ⟨TP + TB, hBps⟩ (fun h => hBp0 (by rw [h]; rfl))
    (by rw [addCompG_sub_left, key, sub_self])
  refine ⟨D, ⟨hφ's1, hφ's1, ⟨ND, hND⟩, sub_eq_zero.1 hX⟩, ?_⟩
  have h0 := congrFun hDB 0
  rw [addCompG_zero_apply, hBpdef, hfdef, addCompG_zero_apply, addCompG_zero_apply] at h0
  have : P 0 * (D 0 * B 0) = P 0 * U 0 := by rw [← h0]; ring
  exact mul_left_cancel₀ hP0 this

/-- A nonzero additive polynomial is surjective on an algebraically closed field. -/
theorem evA_surjective [IsAlgClosed C] {b : ℕ → C} {N : ℕ} (hbN : b N ≠ 0) :
    Function.Surjective (evA Fq N b) := by
  intro y
  have hpc : (polA Fq N b).coeff (Fintype.card Fq ^ N) ≠ 0 := by
    rw [polA_coeff N b le_rfl]; exact hbN
  have hdeg : (polA Fq N b).natDegree = Fintype.card Fq ^ N :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polA_natDegree_le N b) hpc
  have hpos : 0 < (polA Fq N b).degree := by
    rw [Polynomial.degree_eq_natDegree (fun h => hpc (by rw [h, Polynomial.coeff_zero])), hdeg]
    exact_mod_cast pow_pos Fintype.card_pos N
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (polA Fq N b - Polynomial.C y)
    (by rw [Polynomial.degree_sub_C hpos]; exact hpos.ne')
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, polA_eval, sub_eq_zero] at hx
  exact hx

/-- The zero set of a nonzero additive polynomial is finite. -/
theorem evA_zeroSet_finite {b : ℕ → C} {N : ℕ} (hbN : b N ≠ 0) :
    {x | evA Fq N b x = 0}.Finite := by
  have hp0 : polA Fq N b ≠ 0 := fun h =>
    hbN (by rw [← polA_coeff (Fq := Fq) N b le_rfl, h, Polynomial.coeff_zero])
  refine (polA Fq N b).roots.toFinset.finite_toSet.subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot,
    polA_eval]
  exact hx

variable (Fq) in
/-- The kernel `H = ∑_{i<m} u^i(ker a^i)` (image of the lattice `∑_{i<m} z^i Λ`, `z = u/a`). -/
def isogKer [Algebra Fq C] (u a : Module.End Fq C) (m : ℕ) : Submodule Fq C :=
  ⨆ i ∈ Finset.range m, (LinearMap.ker (a ^ i)).map (u ^ i)

theorem mem_isogKer_of [Algebra Fq C] {u a : Module.End Fq C} {m i : ℕ} (hi : i < m) {y : C}
    (hy : (a ^ i) y = 0) : (u ^ i) y ∈ isogKer Fq u a m := by
  unfold isogKer
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_range.2 hi)
    (Submodule.mem_map_of_mem (LinearMap.mem_ker.2 hy)))

theorem isogKer_stab [Algebra Fq C] {u a t : Module.End Fq C} {m : ℕ} (hut : Commute u t)
    (hat : Commute a t) {x : C} (hx : x ∈ isogKer Fq u a m) : t x ∈ isogKer Fq u a m := by
  have hle : isogKer Fq u a m ≤ (isogKer Fq u a m).comap t := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨y, hy, rfl⟩
    show t ((u ^ i) y) ∈ isogKer Fq u a m
    have h1 := LinearMap.congr_fun (hut.pow_left i).eq y
    have h2 := LinearMap.congr_fun (hat.pow_left i).eq y
    simp only [Module.End.mul_apply] at h1 h2
    rw [← h1]
    refine mem_isogKer_of (Finset.mem_range.1 hi) ?_
    rw [h2, LinearMap.mem_ker.1 hy, map_zero]
  exact hle hx

/-- `a x ∈ H ⇒ u x ∈ H` (multiplication by `z` preserves `∑ z^i Λ`), using `u^m = a^m t`. -/
theorem isogKer_step [Algebra Fq C] {u a t : Module.End Fq C} {m : ℕ} (hm : m ≠ 0)
    (hua : Commute u a) (hat : Commute a t) (hum : u ^ m = a ^ m * t)
    (ha : Function.Surjective a) {x : C}
    (hx : a x ∈ isogKer Fq u a m) : u x ∈ isogKer Fq u a m := by
  classical
  have hL : ∀ k g, 1 ≤ k → k ≤ m → (a ^ k) g = 0 → (u ^ k) g ∈ isogKer Fq u a m := by
    intro k g hk1 hkm hg
    rcases Nat.lt_or_ge k m with hlt | hge
    · exact mem_isogKer_of hlt hg
    · have hkm' : k = m := le_antisymm hkm hge
      subst hkm'
      have h2 := LinearMap.congr_fun (hat.pow_left k).eq g
      simp only [Module.End.mul_apply] at h2
      rw [hum, Module.End.mul_apply, h2, hg, map_zero]
      exact zero_mem _
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hx
  have hh : ∀ i, ∃ h, (a ^ i) h = 0 ∧ (u ^ i) h = μ i := by
    intro i
    obtain ⟨h, hh, he⟩ := Submodule.mem_map.1 (μ i).2
    exact ⟨h, LinearMap.mem_ker.1 hh, he⟩
  choose h hh0 hhe using hh
  choose g hg using fun i => ha (h i)
  set y := ∑ i ∈ Finset.range m, (u ^ i) (g i)
  have hxy : a (x - y) = 0 := by
    rw [map_sub, map_sum, ← hμ, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc := LinearMap.congr_fun (hua.pow_left i).eq (g i)
    simp only [Module.End.mul_apply] at hc
    rw [← hc, hg, hhe, sub_self]
  rw [show u x = u (x - y) + u y by rw [map_sub, sub_add_cancel], map_sum]
  refine add_mem ?_ (sum_mem fun i hi => ?_)
  · have := hL 1 (x - y) le_rfl (Nat.one_le_iff_ne_zero.2 hm) (by rw [pow_one]; exact hxy)
    rwa [pow_one] at this
  · have := hL (i + 1) (g i) (by omega) (Finset.mem_range.1 hi)
      (by rw [pow_succ, Module.End.mul_apply, hg, hh0])
    rwa [pow_succ', Module.End.mul_apply] at this

theorem isogKer_fg [Algebra Fq C] {u a : Module.End Fq C} {m : ℕ}
    (hker : ∀ i, (LinearMap.ker (a ^ i) : Set C).Finite) : (isogKer Fq u a m).FG := by
  refine Submodule.fg_biSup _ _ fun i _ => Submodule.FG.map _ ?_
  exact ⟨(hker i).toFinset, by rw [Set.Finite.coe_toFinset, Submodule.span_eq]⟩

theorem isogKer_le [Algebra Fq C] {u a : Module.End Fq C} {m : ℕ} (S : Subfield C)
    (hFq : ∀ c : Fq, algebraMap Fq C c ∈ S) (hker : ∀ i, ∀ x, (a ^ i) x = 0 → x ∈ S)
    (hu : ∀ x ∈ S, u x ∈ S) : ∀ x ∈ isogKer Fq u a m, x ∈ S := by
  have hit : ∀ (k : ℕ) (y : C), y ∈ S → (u ^ k) y ∈ S := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', Module.End.mul_apply]; exact hu _ (ih y hy)
  let T : Submodule Fq C :=
    { carrier := S
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun c x hx => by
        rw [Algebra.smul_def]; exact S.mul_mem (hFq c) hx }
  have hle : isogKer Fq u a m ≤ T := by
    refine iSup₂_le fun i _ => ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hit i y (hker i y (LinearMap.mem_ker.1 hy))
  exact fun x hx => hle hx


/-- Coefficients of `polA` lie in any subfield containing the `b i`. -/
theorem polA_coeff_mem {S : Subfield C} (N : ℕ) {b : ℕ → C} (hb : ∀ i, b i ∈ S) (n : ℕ) :
    (polA Fq N b).coeff n ∈ S := by
  unfold polA
  rw [Polynomial.finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  by_cases h : Fintype.card Fq ^ i = n
  · subst h; rw [Polynomial.coeff_monomial_same]; exact hb i
  · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h)]; exact zero_mem _

/-- Evaluation of a composite through an identity of composites with equal total bound. -/
theorem evA_comp_eq {b c b' c' : ℕ → C} {Nb Nc Nb' Nc' : ℕ} (hb : ∀ i, Nb < i → b i = 0)
    (hc : ∀ i, Nc < i → c i = 0) (hb' : ∀ i, Nb' < i → b' i = 0) (hc' : ∀ i, Nc' < i → c' i = 0)
    (h : addCompG (Fintype.card Fq) b c = addCompG (Fintype.card Fq) b' c')
    (hN : Nb + Nc = Nb' + Nc') (x : C) :
    evA Fq Nb b (evA Fq Nc c x) = evA Fq Nb' b' (evA Fq Nc' c' x) := by
  rw [← evA_comp hb hc, ← evA_comp hb' hc', h, hN]

/-- **W2-9a.** There are `φ'`, an isogeny `P : φ → φ'` of differential one and an endomorphism `D`
of `φ'` with `(dD)^m = θ`, `m = m_φ`, whose coefficients are algebraic over `k` (`sec:norm`,
"Separating the endomorphism field"). Proved algebraically (opus-c1u), without uniformization:
`φ' = φ/H` for `H = ∑_{i<m} u^i(ker a^i)`, the image under `e_Λ` of the lattice `∑ z^i Λ`
(`z = θ^{1/m} = dU/dB`, see the split above), and `D ∘ P ∘ B = P ∘ U`. -/
theorem exists_isog_theta_root {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) :
    ∃ (φ' : DrinfeldData Fq C) (P D : ℕ → C), IsMorphG φ φ' P ∧ P 0 = 1 ∧ IsMorphG φ' φ' D ∧
      D 0 ^ Field.finInsepDegree (RatFunc Fq) (endField φ) = theta Fq C ∧
      ∀ j, IsAlgebraic (RatFunc Fq) (D j) := by
  classical
  have hE := endField_finiteDimensional_rel φ hs
  obtain ⟨z, hz, -⟩ := sep_structure_gen (Fq := Fq) (endField φ)
  set m := Field.finInsepDegree (RatFunc Fq) (endField φ)
  have hzθ : (z : C) ^ m = theta Fq C := by
    have := congrArg (fun w : endField φ => (w : C)) hz
    simpa [theta] using this
  have hm : m ≠ 0 := by
    intro h; rw [h, pow_zero] at hzθ; exact theta_ne_one_rsh (Fq := Fq) (C := C) hzθ.symm
  obtain ⟨d, ⟨U, hU, rfl⟩, i, j, hij, hzd⟩ := endField_eq_div hs z.2
  have hφ : IsMorphG φ φ φ.phiCoeffsG := isMorphG_phiCoeffsG φ hs
  have hφs := phiCoeffsG_support φ
  set B := addCompPowG (Fintype.card Fq) φ.phiCoeffsG j - addCompPowG (Fintype.card Fq) φ.phiCoeffsG i with hBdef
  have hB : IsMorphG φ φ B := isMorphG_sub (isMorphG_pow_endo hφ j) (isMorphG_pow_endo hφ i)
  have hB0 : B 0 = theta Fq C ^ j - theta Fq C ^ i := by
    simp only [hBdef, Pi.sub_apply, addCompPowG_zero]
    simp [DrinfeldData.phiCoeffsG]
  have hα : B 0 ≠ 0 := hB0 ▸ theta_pow_sub_ne_zero_G hij
  have hα0 : theta Fq C ^ j - theta Fq C ^ i ≠ 0 := theta_pow_sub_ne_zero_G hij
  have hU0 : U 0 = B 0 * z := by rw [hzd, hB0]; field_simp
  have hz0 : (z : C) ≠ 0 := by
    intro h; rw [h, zero_pow hm] at hzθ; exact theta_ne_zero_rsh (Fq := Fq) (C := C) hzθ.symm
  have hUne : U ≠ 0 := by
    intro h; have := hU0; rw [h] at this; exact mul_ne_zero hα hz0 this.symm
  obtain ⟨NU, hUt, hUs⟩ := exists_top_coeff hU.2.2.1 hUne
  have hsj := addCompPowG_support_top (Fq := Fq) φ.phiCoeffsG hφs (phiCoeffsG_top φ) j
  have hsi := addCompPowG_support_top (Fq := Fq) φ.phiCoeffsG hφs (phiCoeffsG_top φ) i
  have hrij : φ.r * i < φ.r * j := Nat.mul_lt_mul_of_pos_left hij φ.r_pos
  have hBs : ∀ n, φ.r * j < n → B n = 0 := by
    intro n hn
    simp only [B, Pi.sub_apply, hsj.1 n hn, hsi.1 n (by omega), sub_zero]
  have hBt : B (φ.r * j) ≠ 0 := by
    simp only [B, Pi.sub_apply, hsi.1 _ hrij, sub_zero]; exact hsj.2
  have hBne : B ≠ 0 := fun h => hBt (by rw [h]; rfl)
  have hBt' : B ≠ 0 := hBne
  let _ : Algebra Fq C := ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  set u := addLinG Fq NU U
  set a := addLinG Fq (φ.r * j) B
  set t := addLinG Fq φ.r φ.phiCoeffsG
  have hut : Commute u t := by
    show u * t = t * u
    ext x
    simp only [Module.End.mul_apply, u, t, addLinG_apply]
    exact evA_comp_eq hUs hφs hφs hUs hU.2.2.2 (by omega) x
  have hua : Commute u a := by
    show u * a = a * u
    ext x
    simp only [Module.End.mul_apply, u, a, addLinG_apply]
    exact evA_comp_eq hUs hBs hBs hUs (isMorphG_endo_comm hU hB) (by omega) x
  have hat : Commute a t := by
    show a * t = t * a
    ext x
    simp only [Module.End.mul_apply, a, t, addLinG_apply]
    exact evA_comp_eq hBs hφs hφs hBs (isMorphG_endo_comm hB hφ) (by omega) x
  -- `U^m = B^m ∘ φ_T`
  have hpowseq : addCompPowG (Fintype.card Fq) U m = addCompG (Fintype.card Fq) (addCompPowG (Fintype.card Fq) B m) φ.phiCoeffsG := by
    by_contra hne
    have hsub := isMorphG_sub (isMorphG_pow_endo hU m)
      (isMorphG_comp_any hφ (isMorphG_pow_endo hB m))
    apply IsMorphG.coeff_zero_ne_zero hsub (sub_ne_zero.2 hne)
    simp only [Pi.sub_apply, addCompPowG_zero, addCompG_zero_apply, hU0, mul_pow, hzθ]
    simp [DrinfeldData.phiCoeffsG]
  have hsU := addCompPowG_support_top (Fq := Fq) U hUs hUt m
  have hsB := addCompPowG_support_top (Fq := Fq) B hBs hBt m
  have hum : u ^ m = a ^ m * t := by
    ext x
    rw [Module.End.mul_apply, Module.End.pow_apply, Module.End.pow_apply]
    change (evA Fq NU U)^[m] x = (evA Fq (φ.r * j) B)^[m] (evA Fq φ.r φ.phiCoeffsG x)
    rw [← evA_addCompPowG U hUs, ← evA_addCompPowG B hBs, ← evA_comp hsB.1 hφs,
      ← evA_eq_of_le hsU.1 (le_max_left (NU * m) (φ.r * j * m + φ.r)),
      ← evA_eq_of_le (fun n hn => addCompG_support_le Fq hsB.1 hφs hn)
        (le_max_right (NU * m) (φ.r * j * m + φ.r)), hpowseq]
  have ha : Function.Surjective a := evA_surjective hBt
  have hapow : ∀ k x, (a ^ k) x = evA Fq (φ.r * j * k) (addCompPowG (Fintype.card Fq) B k) x := by
    intro k x
    rw [Module.End.pow_apply, evA_addCompPowG B hBs]; rfl
  have hker : ∀ k, (LinearMap.ker (a ^ k) : Set C).Finite := by
    intro k
    refine (evA_zeroSet_finite (Fq := Fq) (addCompPowG_support_top (Fq := Fq) B hBs hBt k).2).subset ?_
    intro x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx
    simp only [Set.mem_setOf_eq, ← hapow, hx]
  set S := (algebraicClosure (RatFunc Fq) C).toSubfield
  have hSalg : ∀ x, IsAlgebraic (RatFunc Fq) x → x ∈ S := fun x hx => mem_algebraicClosure_iff.2 hx
  have hFq : ∀ c : Fq, algebraMap Fq C c ∈ S := fun c => hSalg _ (isAlgebraic_algebraMap _)
  have hkerS : ∀ k x, (a ^ k) x = 0 → x ∈ S := by
    intro k x hx
    rw [hapow] at hx
    have htop := (addCompPowG_support_top (Fq := Fq) B hBs hBt k).2
    have hp0 : polA Fq (φ.r * j * k) (addCompPowG (Fintype.card Fq) B k) ≠ 0 := by
      intro h
      have := polA_coeff (Fq := Fq) (φ.r * j * k) (addCompPowG (Fintype.card Fq) B k) le_rfl
      rw [h, Polynomial.coeff_zero] at this
      exact htop this.symm
    exact mem_algClosure_of_root hp0
      (polA_coeff_mem (S := S) _ (fun n => hSalg _
        (isMorphG_coeff_isAlgebraic (isMorphG_pow_endo hB k) n)) )
      (by rw [polA_eval]; exact hx)
  have huS : ∀ x ∈ S, u x ∈ S := by
    intro x hx
    simp only [u, addLinG_apply, evA]
    exact sum_mem fun n _ => mul_mem (hSalg _ (isMorphG_coeff_isAlgebraic hU n)) (pow_mem hx _)
  set H := isogKer Fq u a m
  obtain ⟨s, hsH⟩ := isogKer_fg (u := u) (m := m) hker
  have hHS := isogKer_le (u := u) (a := a) (m := m) S hFq hkerS huS
  obtain ⟨NP, P, hPs, hPN, hP1, hPS, hPz⟩ := exists_subspacePoly (Fq := Fq) S s
    (fun v hv => hHS v (by rw [← hsH]; exact Submodule.subset_span hv))
  rw [hsH] at hPz
  have hPalg : ∀ n, IsAlgebraic (RatFunc Fq) (P n) := fun n => mem_algebraicClosure_iff.1 (hPS n)
  obtain ⟨φ', hP⟩ := exists_quotient_module φ hs hPs hPN (by rw [hP1]; exact one_ne_zero) hPalg
    (fun x hx => (hPz _).2 (isogKer_stab hut hat ((hPz x).1 hx)))
  have hPne : P ≠ 0 := fun h => one_ne_zero (by rw [← hP1, h]; rfl)
  obtain ⟨D, hD, hD0⟩ := exists_endo_of_kernel hP hPne hU hB hBne hPs hUs hBs
    (fun x hx => (hPz _).2 (isogKer_step hm hua hat hum ha ((hPz _).1 hx)))
  have hDz : D 0 = z := by
    rw [hU0, mul_comm (B 0)] at hD0
    exact mul_right_cancel₀ hα hD0
  exact ⟨φ', P, D, hP, hP1, hD, by rw [hDz]; exact hzθ, isMorphG_coeff_isAlgebraic hD⟩

/-- `exists_normData` from `exists_isog_theta_root`: `D^{∘m} = φ'_T` by uniqueness and
`φ^♮ = natModule D`. -/
theorem normData_of_theta_root {φ : DrinfeldData Fq C} {φ' : DrinfeldData Fq C} {P D : ℕ → C}
    (hP : IsMorphG φ φ' P) (hP0 : P 0 = 1) (hD : IsMorphG φ' φ' D)
    (h0 : D 0 ^ Field.finInsepDegree (RatFunc Fq) (endField φ) = theta Fq C)
    (halg : ∀ j, IsAlgebraic (RatFunc Fq) (D j)) : Nonempty (NormData φ) := by
  set m := Field.finInsepDegree (RatFunc Fq) (endField φ)
  have hm : m ≠ 0 := by
    intro h; rw [h, pow_zero] at h0; exact theta_ne_one_rsh (Fq := Fq) (C := C) h0.symm
  have hDne : D ≠ 0 := by
    intro h; rw [h] at h0; simp [hm] at h0; exact theta_ne_zero_rsh (Fq := Fq) (C := C) h0.symm
  obtain ⟨d, hDt, hDs⟩ := exists_top_coeff hD.2.2.1 hDne
  have hpow := addCompPowG_eq_phi_of_diff hD m h0
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      apply phiCoeffsG_top φ'
      rw [← hpow]
      refine (addCompPowG_support_top D hDs hDt m).1 _ ?_
      rw [h, zero_mul]; exact φ'.r_pos
    · exact h
  refine ⟨⟨m, rfl, φ', P, hP, hP0, D, hD, hpow, natModule D m d hd hDt hm halg hDs, rfl, ?_⟩⟩
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [DrinfeldData.phiCoeffsG, natModule, h0]
  · simp [DrinfeldData.phiCoeffsG, natModule, hj.ne']

end NormHelpers

/-- **W2-9 (L). Existence of the normalization data.** Every module over `𝔽_q[T]` (coefficients in
an algebraically closed field) has a `NormData`. Route (`sec:norm`, "Separating the endomorphism
field"): `φ*` from the lattice `𝒪_E Λ_φ` (isogeny of differential one, defined over `k̄` since the
kernel is algebraic torsion), `D` the endomorphism with differential `θ^{1/m}` (by `endField_sep`
and `End(φ*) = 𝒪_E`), `D^{∘m} = φ*_T` by uniqueness of morphisms with given differential,
`φnat = D^{(m)}`. In setting (F) descend from `k̄ ⊂ C_∞`. -/
theorem exists_normData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (hs : φ.s = 1) : Nonempty (NormData φ) := by
  obtain ⟨φ', P, D, hP, hP0, hD, h0, halg⟩ := exists_isog_theta_root φ hs
  exact normData_of_theta_root hP hP0 hD h0 halg

/-- **W2-10 (M). Existence of the isogeny classes.** Route: `exists_reverse_isogeny` and
`isMorphG_comp` make "isogenous" an equivalence relation on `{(N i).φnat}`; choose one
representative per class and an isogeny from each member; distinct classes are non-isogenous
by construction. -/
theorem exists_classData {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) : Nonempty (ClassData F N) := by
  let R : Fin F.n → Fin F.n → Prop := fun i j =>
    ∃ b, IsMorphG (N i).φnat (N j).φnat b ∧ b ≠ 0
  have hrefl : ∀ i, R i i := fun i => ⟨addIdG, isMorphG_id _ (N i).φnat_s⟩
  have hsymm : ∀ i j, R i j → R j i := by
    rintro i j ⟨b, hb, hb0⟩
    exact exists_reverse_isogeny hb hb0
  have htrans : ∀ i j k, R i j → R j k → R i k := by
    rintro i j k ⟨b, hb, hb0⟩ ⟨c, hc, hc0⟩
    exact ⟨_, isMorphG_comp hb hc hb0 hc0⟩
  let m : Fin F.n → Fin F.n := fun i =>
    (Finset.univ.filter (fun j => R j i)).min' ⟨i, by simp [hrefl i]⟩
  have hm_rel : ∀ i, R (m i) i := fun i => by
    have := Finset.min'_mem (Finset.univ.filter (fun j => R j i)) ⟨i, by simp [hrefl i]⟩
    simpa using this
  have hm_le : ∀ i j, R j i → m i ≤ j := fun i j h =>
    Finset.min'_le _ _ (by simp [h])
  have hm_eq : ∀ i j, R i j → m i = m j := by
    intro i j h
    apply le_antisymm
    · exact hm_le i _ (htrans _ _ _ (hm_rel j) (hsymm _ _ h))
    · exact hm_le j _ (htrans _ _ _ (hm_rel i) h)
  have hmm : ∀ i, m (m i) = m i := fun i => hm_eq _ _ (hm_rel i)
  let reps : Finset (Fin F.n) := Finset.univ.image m
  have hmem : ∀ i, m i ∈ reps := fun i => Finset.mem_image_of_mem m (Finset.mem_univ i)
  have hrep : ∀ x ∈ reps, m x = x := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact hmm a
  let e := reps.equivFin
  let cls : Fin F.n → Fin reps.card := fun i => e ⟨m i, hmem i⟩
  have hcls : ∀ i, (e.symm (cls i) : Fin F.n) = m i := fun i => by simp [cls]
  let iso : ∀ i, ℕ → C := fun i => Classical.choose (hsymm _ _ (hm_rel i))
  have hiso : ∀ i, IsMorphG (N i).φnat (N (m i)).φnat (iso i) ∧ iso i ≠ 0 :=
    fun i => Classical.choose_spec (hsymm _ _ (hm_rel i))
  refine ⟨{
    ℓ := reps.card
    cls := cls
    cls_surj := ?_
    ψ := fun lam => (N (e.symm lam : Fin F.n)).φnat
    ψ_s := fun lam => (N _).φnat_s
    iso := iso
    iso_morph := ?_
    iso_ne := fun i => (hiso i).2
    sep := ?_ }⟩
  · intro lam
    refine ⟨(e.symm lam : Fin F.n), ?_⟩
    have h := hrep _ (e.symm lam).2
    simp only [cls]
    rw [show (⟨m (e.symm lam : Fin F.n), hmem _⟩ : reps) = e.symm lam from Subtype.ext h]
    simp
  · intro i
    show IsMorphG (N i).φnat (N (e.symm (cls i) : Fin F.n)).φnat (iso i)
    rw [hcls]
    exact (hiso i).1
  · intro lam lam' hne b hb
    by_contra hb0
    apply hne
    have hR : R (e.symm lam : Fin F.n) (e.symm lam' : Fin F.n) := ⟨b, hb, hb0⟩
    have h1 := hm_eq _ _ hR
    rw [hrep _ (e.symm lam).2, hrep _ (e.symm lam').2] at h1
    exact e.symm.injective (Subtype.ext h1)


/-- **W2-11a (M). Eq. `midentity` (a), coefficientwise, over any field.**
`e_{φ^♮} = e_{φ'}^{(m)}`: `c_n(φ^♮) = c_n(φ')^m`. Route: `m` is a power of `p`
(`finInsepDegree_eq_pow`, using `hE`), so `x ↦ x^m` is a ring endomorphism commuting with
composition of additive series. `D ∘ e_{φ'} = e_{φ'} ∘ (D 0 · Z)` (both solve `φ'_T ∘ F = F ∘ θ`
with linear coefficient `D 0`; uniqueness by the recursion `crec`, `θ^{q^n} ≠ θ`). Raise coefficients
to the `m`-th power: `g = e_{φ'}^{(m)}` satisfies `φ^♮_T ∘ g = g ∘ θ` (since `(D 0)^m = θ`) and
`g_0 = 1`; conclude by uniqueness. Field-independent, so it serves both settings. -/
theorem midentity_expCoeff {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {φ : DrinfeldData Fq C} (N : NormData φ)
    (hE : FiniteDimensional (RatFunc Fq) (endField φ)) (n : ℕ) :
    N.φnat.expCoeff n = N.φ'.expCoeff n ^ N.m := by
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hm : N.m = ringChar Fq ^ k := N.m_eq.trans hk
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar C (ringChar Fq) := ExpChar.prime hp
  let fr := iterateFrobenius C (ringChar Fq) k
  have hfr : ∀ x : C, fr x = x ^ N.m := fun x => by rw [hm]; exact iterateFrobenius_def _ _ _
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have hD := IsMorphG.addCompG_expCoeff N.D_morph
  have hD0 : N.D 0 ^ N.m = theta Fq C := by
    have := congrFun N.D_pow 0
    rw [addCompPowG_zero] at this
    rw [this]; simp [DrinfeldData.phiCoeffsG]
  have hg : addCompG (Fintype.card Fq) N.φnat.phiCoeffsG (fun n => N.φ'.expCoeff n ^ N.m) =
      fun n => N.φ'.expCoeff n ^ N.m * theta Fq C ^ (Fintype.card Fq ^ n) := by
    funext n
    have h2 := congrArg fr (congrFun hD n)
    simp only [addCompG] at h2 ⊢
    simp only [map_sum, map_mul, map_pow] at h2
    simp only [hfr] at h2
    simp only [N.φnat_coeff]
    rw [hD0] at h2
    exact h2
  have hu := functional_unique_G N.φnat N.φnat_s _ hg
  have := congrFun hu n
  simp only [DrinfeldData.expCoeff, one_pow, mul_one] at this
  exact this.symm

theorem summable_expCoeff_apply_G {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [KinfAlg Fq K] (φ : DrinfeldData Fq K) (hs : φ.s = 1) (z : K) :
    Summable (fun m => φ.expCoeff m * z ^ (Fintype.card Fq ^ m)) := by
  have hQ0 : φ.Q0 = Fintype.card Fq := by
    rw [DrinfeldData.Q0, hs, pow_one]
  obtain ⟨C, hC⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  have hC' : ∀ m, ‖φ.expCoeff m‖ ≤
      (Fintype.card Fq : ℝ) ^ (((Fintype.card Fq : ℕ) : ℝ) ^ m *
        (C - (m : ℝ) / (φ.r : ℝ))) := by
    intro m
    simpa [hQ0] using hC m
  exact DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K)
    (Q := Fintype.card Fq) (r := φ.r) (two_le_card_G (Fq := Fq)) φ.r_pos hC' z

/-- **W2-11 (S). Eq. `midentity` (a): exponential.** `e_{φ^♮}(u^m) = e_{φ'}(u)^m`. Route:
`midentity_expCoeff` (with `endField_finiteDimensional`) and continuity/additivity of `x ↦ x^m`
on the `tsum` (`m` a power of `p`). -/
theorem midentity_exp {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) (u : K) :
    N.φnat.expVal (u ^ N.m) = N.φ'.expVal u ^ N.m := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hE := endField_finiteDimensional φ N.P_morph.1
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hm : N.m = ringChar Fq ^ k := N.m_eq.trans hk
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP K (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar K (ringChar Fq) := ExpChar.prime hp
  let fr := iterateFrobenius K (ringChar Fq) k
  have hfr : ∀ x : K, fr x = x ^ N.m := fun x => by rw [hm]; exact iterateFrobenius_def _ _ _
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have hQ' : N.φ'.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs', pow_one]
  have hQn : N.φnat.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, N.φnat_s, pow_one]
  have hcont : Continuous fr := by
    have : (fr : K → K) = fun x => x ^ N.m := funext hfr
    rw [this]; exact continuous_pow _
  simp only [DrinfeldData.expVal, addConst, hQ', hQn]
  conv_rhs => rw [← hfr]
  rw [Summable.map_tsum (summable_expCoeff_apply_G N.φ' hs' u) fr hcont]
  refine tsum_congr fun n => ?_
  rw [map_mul, hfr, hfr, midentity_expCoeff N hE n, ← pow_mul, ← pow_mul, mul_comm N.m]

/-- `m_φ > 0` (it is a power of `p`). -/
theorem NormData.m_pos {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) : 0 < N.m := by
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ)
    (endField_finiteDimensional φ N.P_morph.1)
  rw [N.m_eq, hk]
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  exact pow_pos hp.pos k

/-- **W2-12 (M). Eq. `midentity` (b): lattice.** `Λ_{φ^♮} = (Λ_{φ'})^m` (set of `m`-th powers).
Route: W2-11 and injectivity of Frobenius. -/
theorem midentity_lattice {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) :
    N.φnat.kerExp = {y | ∃ x ∈ N.φ'.kerExp, y = x ^ N.m} := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hm := N.m_pos
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y hm
    refine ⟨x, ?_, hx.symm⟩
    have h : N.φnat.expVal (x ^ N.m) = 0 := by rw [hx]; exact hy
    rw [midentity_exp] at h
    exact pow_eq_zero_iff hm.ne' |>.1 h
  · rintro ⟨x, hx, rfl⟩
    show N.φnat.expVal (x ^ N.m) = 0
    rw [midentity_exp]
    have hx0 : N.φ'.expVal x = 0 := hx
    rw [hx0, zero_pow hm.ne']



section EndAlg2
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem addCompG_addIdG_left (c : ℕ → C) : addCompG (Fintype.card Fq) addIdG c = c := by
  funext n
  simp only [addCompG, addIdG]
  rw [Finset.sum_eq_single 0 (by intro i _ hi; simp [hi]) (by simp)]
  simp

theorem addCompG_addIdG_right (c : ℕ → C) : addCompG (Fintype.card Fq) c addIdG = c := by
  funext n
  simp only [addCompG, addIdG]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
  · simp

theorem addCompG_map (f : C →+* C) (a b : ℕ → C) :
    (fun n => f (addCompG (Fintype.card Fq) a b n)) =
      addCompG (Fintype.card Fq) (fun n => f (a n)) (fun n => f (b n)) := by
  funext n
  simp [addCompG, map_sum, map_mul, map_pow]

theorem comm_addCompPowG {b D : ℕ → C}
    (h : addCompG (Fintype.card Fq) b D = addCompG (Fintype.card Fq) D b) (j : ℕ) :
    addCompG (Fintype.card Fq) b (addCompPowG (Fintype.card Fq) D j) =
      addCompG (Fintype.card Fq) (addCompPowG (Fintype.card Fq) D j) b := by
  induction j with
  | zero => simp only [addCompPowG, addCompG_addIdG_left, addCompG_addIdG_right]
  | succ j ih =>
    simp only [addCompPowG]
    rw [← addCompG_assoc Fq, h, addCompG_assoc Fq, ih, ← addCompG_assoc Fq]

/-- `x ↦ x^m` for `m` a power of `p`, as a ring endomorphism. -/
theorem exists_frob (m : ℕ) (hm : ∃ k, m = ringChar Fq ^ k) :
    ∃ fr : C →+* C, ∀ x, fr x = x ^ m := by
  obtain ⟨k, rfl⟩ := hm
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar C (ringChar Fq) := ExpChar.prime hp
  exact ⟨iterateFrobenius C (ringChar Fq) k, fun x => iterateFrobenius_def _ _ _⟩

theorem endDiffs_nat [IsAlgClosed C] {φ : DrinfeldData Fq C} (N : NormData φ)
    (hm : ∃ k, N.m = ringChar Fq ^ k) :
    endDiffs N.φnat = {y | ∃ x ∈ endDiffs N.φ', y = x ^ N.m} := by
  obtain ⟨fr, hfr⟩ := exists_frob (C := C) N.m hm
  have hmpos : 0 < N.m := by
    obtain ⟨k, hk⟩ := hm
    have : CharP Fq (ringChar Fq) := ringChar.charP Fq
    obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
    rw [hk]; exact pow_pos hp.pos k
  have hnat : N.φnat.phiCoeffsG = fun j => fr (N.D j) := funext fun j => by
    rw [N.φnat_coeff, hfr]
  have hDm := N.D_morph
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨-, -, ⟨Nc, hNc⟩, hcc⟩ := hc
    have hroot : ∀ j, ∃ z : C, z ^ N.m = c j := fun j => IsAlgClosed.exists_pow_nat_eq _ hmpos
    let b : ℕ → C := fun j => Classical.choose (hroot j)
    have hb : ∀ j, fr (b j) = c j := fun j => by rw [hfr]; exact Classical.choose_spec (hroot j)
    have hbc : (fun j => fr (b j)) = c := funext hb
    have hcomm : addCompG (Fintype.card Fq) b N.D = addCompG (Fintype.card Fq) N.D b := by
      have h1 := addCompG_map (Fq := Fq) fr b N.D
      have h2 := addCompG_map (Fq := Fq) fr N.D b
      rw [hbc, ← hnat, hcc, hnat] at h1
      rw [hbc] at h2
      rw [← h2] at h1
      funext n
      exact fr.injective (congrFun h1 n)
    refine ⟨b 0, ⟨b, ⟨hDm.1, hDm.1, ⟨Nc, fun i hi => ?_⟩, ?_⟩, rfl⟩, ?_⟩
    · have := hb i
      rw [hNc i hi, map_eq_zero] at this
      exact this
    · rw [← N.D_pow]; exact comm_addCompPowG hcomm N.m
    · rw [← hb 0, hfr]
  · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    have hcomm := isMorphG_endo_comm hb hDm
    obtain ⟨-, -, ⟨Nb, hNb⟩, -⟩ := hb
    refine ⟨fun j => fr (b j), ⟨N.φnat_s, N.φnat_s, ⟨Nb, fun i hi => by simp [hNb i hi]⟩, ?_⟩,
      hfr _⟩
    rw [hnat, ← addCompG_map, ← addCompG_map, hcomm]

/-- `k(S^m) = k((k(S))^m)` for `m` a power of `p`. -/
theorem adjoin_pow_eq (m : ℕ) (hm : ∃ k, m = ringChar Fq ^ k) (S : Set C) :
    IntermediateField.adjoin (RatFunc Fq) {y | ∃ x ∈ S, y = x ^ m} =
      IntermediateField.adjoin (RatFunc Fq)
        {y | ∃ x ∈ IntermediateField.adjoin (RatFunc Fq) S, y = x ^ m} := by
  obtain ⟨fr, hfr⟩ := exists_frob (C := C) m hm
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨x, hx, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨x, IntermediateField.subset_adjoin _ _ hx, rfl⟩
  · set E := IntermediateField.adjoin (RatFunc Fq) {y | ∃ x ∈ S, y = x ^ m}
    let T : IntermediateField (RatFunc Fq) C :=
      { Subfield.comap fr E.toSubfield with
        algebraMap_mem' := fun c => by
          show fr (algebraMap (RatFunc Fq) C c) ∈ E
          rw [hfr, ← map_pow]
          exact E.algebraMap_mem _ }
    have hST : IntermediateField.adjoin (RatFunc Fq) S ≤ T := by
      apply IntermediateField.adjoin_le_iff.2
      intro x hx
      show fr x ∈ E
      rw [hfr]
      exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨x, hx, rfl⟩
    have : fr x ∈ E := hST hx
    rwa [hfr] at this

end EndAlg2


/-- For a finite extension `E/k` with inseparable degree `m`, every `x^m` (`x ∈ E`) is separable. -/
theorem isSeparable_pow_finInsepDegree {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (E : IntermediateField (RatFunc Fq) C) [FiniteDimensional (RatFunc Fq) E] {x : C}
    (hx : x ∈ E) : IsSeparable (RatFunc Fq) (x ^ Field.finInsepDegree (RatFunc Fq) E) := by
  set y : E := ⟨x, hx⟩
  set Es := separableClosure (RatFunc Fq) E
  have : FiniteDimensional Es E := Module.Finite.of_restrictScalars_finite (RatFunc Fq) Es E
  have hint : IsIntegral Es y := Algebra.IsIntegral.isIntegral y
  have hdvd := minpoly.degree_dvd hint
  rw [IsPurelyInseparable.minpoly_natDegree_eq] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hm : Field.finInsepDegree (RatFunc Fq) E = Module.finrank Es E := rfl
  have hmem : y ^ Field.finInsepDegree (RatFunc Fq) E ∈ Es := by
    rw [hm, hc, pow_mul, ← IsPurelyInseparable.algebraMap_elemReduct_eq]
    exact pow_mem (IsPurelyInseparable.elemReduct Es y).2 c
  have hsep : IsSeparable (RatFunc Fq) (y ^ Field.finInsepDegree (RatFunc Fq) E) := hmem
  have h := minpoly.algHom_eq (E.val) E.val.injective (y ^ Field.finInsepDegree (RatFunc Fq) E)
  unfold IsSeparable
  have hval : E.val (y ^ Field.finInsepDegree (RatFunc Fq) E) =
      x ^ Field.finInsepDegree (RatFunc Fq) E := by simp [y]
  rw [← hval, h]
  exact hsep

/-- The rank relation `rank φ' = m · rank φ^♮`. -/
theorem NormData.rank_eq {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {φ : DrinfeldData Fq C}
    (N : NormData φ) (hm : 0 < N.m) : N.φ'.r = N.m * N.φnat.r := by
  obtain ⟨-, -, ⟨ND, hND⟩, -⟩ := N.D_morph
  have hθ : theta Fq C ≠ 0 := by
    intro h
    have : algebraMap (RatFunc Fq) C RatFunc.X = algebraMap (RatFunc Fq) C 0 := by
      rw [map_zero]; exact h
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc Fq) C).injective this)
  have hDne : N.D ≠ 0 := by
    intro h
    have := congrFun N.D_pow 0
    rw [addCompPowG_zero, h] at this
    simp only [Pi.zero_apply, zero_pow hm.ne', DrinfeldData.phiCoeffsG, if_pos rfl] at this
    exact hθ this.symm
  obtain ⟨d, hDd, hDs⟩ := exists_top_coeff ⟨ND, hND⟩ hDne
  have htop := addCompPowG_support_top (Fq := Fq) N.D hDs hDd N.m
  rw [N.D_pow] at htop
  -- top of φ'.phiCoeffsG is at r'
  have h1 : N.φ'.r = d * N.m := by
    rcases lt_trichotomy N.φ'.r (d * N.m) with h | h | h
    · exact absurd (phiCoeffsG_support N.φ' _ h) htop.2
    · exact h
    · exact absurd (htop.1 _ h) (phiCoeffsG_top N.φ')
  have hnat_top : N.φnat.phiCoeffsG d ≠ 0 := by rw [N.φnat_coeff]; exact pow_ne_zero _ hDd
  have hnat_s : ∀ j, d < j → N.φnat.phiCoeffsG j = 0 := by
    intro j hj; rw [N.φnat_coeff, hDs j hj, zero_pow hm.ne']
  have h2 : N.φnat.r = d := by
    rcases lt_trichotomy N.φnat.r d with h | h | h
    · exact absurd (phiCoeffsG_support N.φnat _ h) hnat_top
    · exact h
    · exact absurd (hnat_s _ h) (phiCoeffsG_top N.φnat)
  rw [h1, h2, mul_comm]
theorem endDiffs_subset_endField_of_isog {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P Q : ℕ → C} (hP : IsMorphG φ ψ P) (hQ : IsMorphG ψ φ Q)
    (hP0 : P 0 ≠ 0) (hQ0 : Q 0 ≠ 0) : endDiffs φ ⊆ endField ψ := by
  rintro _ ⟨b, hb, rfl⟩
  have h1 : P 0 * (b 0 * Q 0) ∈ endField ψ := IntermediateField.subset_adjoin _ _
    ⟨_, isMorphG_comp_any (isMorphG_comp_any hQ hb) hP, by simp only [addCompG_zero_apply]⟩
  have h2 : P 0 * Q 0 ∈ endField ψ := IntermediateField.subset_adjoin _ _
    ⟨_, isMorphG_comp_any hQ hP, by simp only [addCompG_zero_apply]⟩
  have : b 0 = P 0 * (b 0 * Q 0) / (P 0 * Q 0) := by field_simp
  rw [this]
  exact div_mem h1 h2

/-- Isogenous modules have the same endomorphism field. -/
theorem endField_eq_of_isog {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0) :
    endField φ = endField ψ := by
  obtain ⟨Q, hQ, hQne⟩ := exists_reverse_isogeny hP hne
  have hP0 := IsMorphG.coeff_zero_ne_zero hP hne
  have hQ0 := IsMorphG.coeff_zero_ne_zero hQ hQne
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.2 (endDiffs_subset_endField_of_isog hP hQ hP0 hQ0)
  · exact IntermediateField.adjoin_le_iff.2 (endDiffs_subset_endField_of_isog hQ hP hQ0 hP0)

/-- **W2-13 (M). Eq. `midentity` (c): endomorphism field and rank.** `E_{φ^♮} = E_{φ'}^m`
(`= E_φ^m`, `φ'` isogenous to `φ`), `E_{φ^♮}/k` is separable and `rank φ' = m · rank φ^♮`.
Route: `kΛ_{φ^♮} = (kΛ_{φ'})^m` (W2-12), compare stabilizers (`endField_period_dim`); separability
from `endField_sep`; rank from `deg D = n` and `D^{∘m} = φ'_T`. -/
theorem midentity_end {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) :
    endField N.φnat = IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ x ∈ endField N.φ', y = x ^ N.m} ∧
    Algebra.IsSeparable (RatFunc Fq) (endField N.φnat) ∧
    N.φ'.r = N.m * N.φnat.r := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hE := endField_finiteDimensional φ N.P_morph.1
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hm : ∃ k, N.m = ringChar Fq ^ k := ⟨k, N.m_eq.trans hk⟩
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have hEq : endField N.φ' = endField φ := (endField_eq_of_isog N.P_morph hPne).symm
  have h1 : endField N.φnat = IntermediateField.adjoin (RatFunc Fq)
      {y | ∃ x ∈ endField N.φ', y = x ^ N.m} := by
    show IntermediateField.adjoin (RatFunc Fq) (endDiffs N.φnat) = _
    rw [endDiffs_nat N hm]
    exact adjoin_pow_eq N.m hm _
  refine ⟨h1, ?_, N.rank_eq N.m_pos⟩
  rw [h1, IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro _ ⟨x, hx, rfl⟩
  rw [hEq] at hx
  rw [N.m_eq]
  exact isSeparable_pow_finInsepDegree (endField φ) hx

/-! #### Helpers for Lemma `reshape` (opus-pc3) -/

section ReshapeHelpers
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem NormData.D0_pow {φ : DrinfeldData Fq C} (N : NormData φ) : N.D 0 ^ N.m = theta Fq C := by
  have := congrFun N.D_pow 0
  rw [addCompPowG_zero] at this
  rw [this]; simp [DrinfeldData.phiCoeffsG]

/-- `midentity_expCoeff` with `m` a power of `p` as hypothesis (any field). -/
theorem midentity_expCoeff_of_pow {φ : DrinfeldData Fq C} (N : NormData φ)
    {k : ℕ} (hm : N.m = ringChar Fq ^ k) (n : ℕ) :
    N.φnat.expCoeff n = N.φ'.expCoeff n ^ N.m := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : ExpChar C (ringChar Fq) := ExpChar.prime hp
  let fr := iterateFrobenius C (ringChar Fq) k
  have hfr : ∀ x : C, fr x = x ^ N.m := fun x => by rw [hm]; exact iterateFrobenius_def _ _ _
  have hD := IsMorphG.addCompG_expCoeff N.D_morph
  have hD0 := N.D0_pow
  have hg : addCompG (Fintype.card Fq) N.φnat.phiCoeffsG (fun n => N.φ'.expCoeff n ^ N.m) =
      fun n => N.φ'.expCoeff n ^ N.m * theta Fq C ^ (Fintype.card Fq ^ n) := by
    funext n
    have h2 := congrArg fr (congrFun hD n)
    simp only [addCompG] at h2 ⊢
    simp only [map_sum, map_mul, map_pow] at h2
    simp only [hfr] at h2
    simp only [N.φnat_coeff]
    rw [hD0] at h2
    exact h2
  have hu := functional_unique_G N.φnat N.φnat_s _ hg
  have := congrFun hu n
  simp only [DrinfeldData.expCoeff, one_pow, mul_one] at this
  exact this.symm

/-- `θ^{-(mB + m - k)} = (D_0^k θ^{-(B+1)})^m`. -/
theorem theta_inv_pow_nat {φ : DrinfeldData Fq C} (N : NormData φ) (B k : ℕ) (hk : k < N.m) :
    (theta Fq C)⁻¹ ^ (N.m * B + (N.m - 1 - k) + 1) =
      (N.D 0 ^ k * (theta Fq C)⁻¹ ^ (B + 1)) ^ N.m := by
  have hθ := theta_ne_zero_rsh (Fq := Fq) (C := C)
  have he : (B + 1) * N.m = (N.m * B + (N.m - 1 - k) + 1) + k := by
    rw [add_mul, one_mul, mul_comm]; omega
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, N.D0_pow, ← pow_mul, he,
    pow_add (theta Fq C)⁻¹ (N.m * B + (N.m - 1 - k) + 1) k]
  field_simp
  rw [one_div, ← mul_pow, mul_inv_cancel₀ hθ, one_pow]

theorem funCoeff_nat {φ : DrinfeldData Fq C} (N : NormData φ) {κ : ℕ}
    (hm : N.m = ringChar Fq ^ κ) (B k : ℕ) (hk : k < N.m) :
    N.φnat.funCoeff (N.m * B + (N.m - 1 - k)) = fun n =>
      (N.φ'.expCoeff n * (N.D 0 ^ k * (theta Fq C)⁻¹ ^ (B + 1)) ^ (Fintype.card Fq ^ n)) ^ N.m := by
  funext n
  simp only [DrinfeldData.funCoeff, DrinfeldData.Q0, N.φnat_s, pow_one]
  rw [midentity_expCoeff_of_pow N hm, pow_mul (theta Fq C)⁻¹, theta_inv_pow_nat N B k hk]
  ring

theorem isMorphG_addCompPowG {φ : DrinfeldData Fq C} (N : NormData φ) (k : ℕ) :
    IsMorphG N.φ' N.φ' (addCompPowG (Fintype.card Fq) N.D k) := by
  induction k with
  | zero => exact (isMorphG_id N.φ' N.D_morph.1).1
  | succ k ih => exact isMorphG_comp_any ih N.D_morph

theorem NormData.D_supp {φ : DrinfeldData Fq C} (N : NormData φ) (hm : N.m ≠ 0) :
    (∀ i, N.φnat.r < i → N.D i = 0) ∧ N.D N.φnat.r ≠ 0 := by
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · have := phiCoeffsG_support N.φnat i hi
    rw [N.φnat_coeff] at this
    exact pow_eq_zero_iff hm |>.1 this
  · apply phiCoeffsG_top N.φnat
    rw [N.φnat_coeff, h, zero_pow hm]

theorem addSubst_pow_char {n : ℕ} (κ : ℕ) (a : ℕ → C) {f : MvPowerSeries (Fin n) C}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    addSubst (Fintype.card Fq) (fun j => a j ^ ringChar Fq ^ κ) (f ^ ringChar Fq ^ κ) =
      addSubst (Fintype.card Fq) a f ^ ringChar Fq ^ κ := by
  have := charP_mvPowerSeries (C := C) (n := n) Fq
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have hf' : MvPowerSeries.constantCoeff (f ^ ringChar Fq ^ κ) = 0 := by
    rw [map_pow, hf, zero_pow (pow_ne_zero _ hp.ne_zero)]
  funext μ
  show MvPowerSeries.coeff μ (addSubst (Fintype.card Fq) (fun j => a j ^ ringChar Fq ^ κ)
      (f ^ ringChar Fq ^ κ)) = MvPowerSeries.coeff μ (addSubst (Fintype.card Fq) a f ^ ringChar Fq ^ κ)
  rw [coeff_addSubst_eq_partial (Fq := Fq) _ hf' μ.degree le_rfl,
    coeff_pow_congr (D := μ.degree)
      (fun ν hν => coeff_addSubst_eq_partial (Fq := Fq) a hf μ.degree hν) _ le_rfl,
    sum_pow_char_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← map_pow]
  ring

/-- Formal part of the block identity: `e_{φ^♮}((ξ/θ^{c+1})^m)`, `c = mB + m-1-k`, is the `m`-th
power of `D^{∘k}(e_{φ'}(ξ/θ^{B+1}))`. -/
theorem addSubst_nat_eq {φ : DrinfeldData Fq C} (N : NormData φ) {κ : ℕ}
    (hmk : N.m = ringChar Fq ^ κ) {n : ℕ} {f : MvPowerSeries (Fin n) C}
    (hf : MvPowerSeries.constantCoeff f = 0) (B k : ℕ) (hk : k < N.m) :
    addSubst (Fintype.card Fq) (N.φnat.funCoeff (N.m * B + (N.m - 1 - k))) (f ^ N.m) =
      (∑ i ∈ Finset.range (k * N.φnat.r + 1),
        MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i) *
          addSubst (Fintype.card Fq) (N.φ'.funCoeff B) f ^ (Fintype.card Fq ^ i)) ^ N.m := by
  have hm0 : N.m ≠ 0 := by omega
  have hs' : N.φ'.s = 1 := N.D_morph.1
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  have hsupp := (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).1
  rw [funCoeff_nat N hmk B k hk]
  set w := N.D 0 ^ k * (theta Fq C)⁻¹ ^ (B + 1)
  rw [hmk, addSubst_pow_char κ (fun j => N.φ'.expCoeff j * w ^ (Fintype.card Fq ^ j)) hf]
  congr 1
  rw [addSubst_smul_arg' N.φ'.expCoeff w f,
    ← addSubst_funCoeff_isog (isMorphG_addCompPowG N k)
      (fun i hi => hsupp i (by rw [mul_comm]; exact hi)) hf B,
    addCompPowG_zero, funCoeff_eq_scaled N.φ' hs' B, addSubst_smul_arg']
  congr 1
  simp only [w, map_mul]
  ring

theorem valAt_eq_ιL (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C))
    [𝔭.IsPrime] (Q : ℕ) (a : ℕ → C) (x : FormalArg C n) :
    valAt ev1 𝔭 Q a x = ιL 𝔭 (MvPowerSeries.C (ev1 Q a x.c) + addSubst Q a x.f) := by
  simp only [valAt, ιL, RingHom.comp_apply, map_add]
  rfl

/-- The block identity at the level of values (any constant-part convention `ev1` satisfying the
same identity on constants). -/
theorem valAt_nat_eq {φ : DrinfeldData Fq C} (N : NormData φ) {κ : ℕ}
    (hmk : N.m = ringChar Fq ^ κ) (hm : N.m ≠ 0) (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (x : FormalArg C n) (B k : ℕ)
    (hk : k < N.m)
    (hconst : ev1 (Fintype.card Fq) (N.φnat.funCoeff (N.m * B + (N.m - 1 - k))) (x.c ^ N.m) =
      (∑ i ∈ Finset.range (k * N.φnat.r + 1), addCompPowG (Fintype.card Fq) N.D k i *
        ev1 (Fintype.card Fq) (N.φ'.funCoeff B) x.c ^ (Fintype.card Fq ^ i)) ^ N.m) :
    valAt ev1 𝔭 (Fintype.card Fq) (N.φnat.funCoeff (N.m * B + (N.m - 1 - k))) (x.pow N.m hm) =
      (∑ i ∈ Finset.range (k * N.φnat.r + 1),
        ιL 𝔭 (MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i)) *
          valAt ev1 𝔭 (Fintype.card Fq) (N.φ'.funCoeff B) x ^ (Fintype.card Fq ^ i)) ^ N.m := by
  have := charP_mvPowerSeries (C := C) (n := n) Fq
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  simp only [valAt_eq_ιL]
  rw [show (x.pow N.m hm).c = x.c ^ N.m from rfl, show (x.pow N.m hm).f = x.f ^ N.m from rfl,
    hconst, addSubst_nat_eq N hmk x.f_zero B k hk]
  simp only [← map_pow, ← map_mul, ← map_sum]
  congr 1
  rw [map_pow, hmk, ← add_pow_char_pow]
  congr 1
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_card_pow_MvPS Fq, map_mul, map_pow]
  ring

theorem funColAt_eq_colOf (ev1 : ℕ → (ℕ → C) → C → C) {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (χ : DrinfeldData Fq C) (hs : χ.s = 1)
    (len : ℕ)
    (x : FormalArg C n) (a : Fin len) (j : Fin χ.r) :
    funColAt ev1 𝔭 χ len x (a, j) = colOf (fun B => valAt ev1 𝔭 (Fintype.card Fq) (χ.funCoeff B) x)
      (Fintype.card Fq ^ (j.1 + 1)) a.1 := by
  have hQ : χ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [funColAt, colOf, hQ]

/-- **Lemma `reshape` for `φ'` and `φ^♮`, any constant-part convention.** -/
theorem reshape_func_gen (ev1 : ℕ → (ℕ → C) → C → C) {φ : DrinfeldData Fq C} (N : NormData φ)
    (hm : N.m ≠ 0) {κ : ℕ} (hmk : N.m = ringChar Fq ^ κ)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg C n)
    (hconst : ∀ B k, k < N.m →
      ev1 (Fintype.card Fq) (N.φnat.funCoeff (N.m * B + (N.m - 1 - k))) (x.c ^ N.m) =
      (∑ i ∈ Finset.range (k * N.φnat.r + 1), addCompPowG (Fintype.card Fq) N.D k i *
        ev1 (Fintype.card Fq) (N.φ'.funCoeff B) x.c ^ (Fintype.card Fq ^ i)) ^ N.m) :
    AlgEquivalent (RatFunc (LL C n 𝔭))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt ev1 𝔭 N.φ' len x j) :
        LaurentSeries (LL C n 𝔭)))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (funColAt ev1 𝔭 N.φnat (N.m * len) (x.pow N.m hm) j) : LaurentSeries (LL C n 𝔭))) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have := charP_LL (C := C) Fq 𝔭
  obtain ⟨hD, hDt⟩ := N.D_supp hm
  have hr : N.φ'.r = N.m * N.φnat.r := N.rank_eq (Nat.pos_of_ne_zero hm)
  have hinj : Function.Injective ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C))) :=
    RingHom.injective _
  have key := reshape_core (L := LL C n 𝔭) (ringChar Fq) (len := len) hmk hq hr
    (fun B => valAt ev1 𝔭 (Fintype.card Fq) (N.φ'.funCoeff B) x)
    (fun c => valAt ev1 𝔭 (Fintype.card Fq) (N.φnat.funCoeff c) (x.pow N.m hm))
    (fun k i => ιL 𝔭 (MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i)))
    (fun k _ h => by
      apply (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).2
      have h' : ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C)))
          (addCompPowG (Fintype.card Fq) N.D k (k * N.φnat.r)) =
          ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C))) 0 := by
        simpa using h
      rw [mul_comm]; exact hinj h')
    (fun B k hk => valAt_nat_eq N hmk hm ev1 𝔭 x B k hk (hconst B k hk))
  have e1 : (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt ev1 𝔭 N.φ' len x j) :
      LaurentSeries (LL C n 𝔭))) = fun ij : Fin len × Fin N.φ'.r =>
      HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (colOf (fun B => valAt ev1 𝔭 (Fintype.card Fq) (N.φ'.funCoeff B) x)
          (Fintype.card Fq ^ (ij.2.1 + 1)) ij.1.1) := by
    funext ⟨a, j⟩; rw [funColAt_eq_colOf _ _ _ N.D_morph.1]
  have e2 : (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
      (funColAt ev1 𝔭 N.φnat (N.m * len) (x.pow N.m hm) j) : LaurentSeries (LL C n 𝔭))) =
      fun ij : Fin (N.m * len) × Fin N.φnat.r => HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (colOf (fun c => valAt ev1 𝔭 (Fintype.card Fq) (N.φnat.funCoeff c) (x.pow N.m hm))
          (Fintype.card Fq ^ (ij.2.1 + 1)) ij.1.1) := by
    funext ⟨a, j⟩; rw [funColAt_eq_colOf _ _ _ N.φnat_s]
  rw [e1, e2]
  exact key

theorem FormalArg.smul_one_rsh {n : ℕ} (x : FormalArg C n) : x.smul 1 = x := by
  cases x; simp [FormalArg.smul]

end ReshapeHelpers

/-- `e_χ` applied to `θ^{-(b+1)} z` is the constant part of `f_{χ}` at index `b`. -/
theorem addConst_funCoeff_rsh {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (χ : DrinfeldData Fq K) (hs : χ.s = 1) (b : ℕ) (z : K) :
    addConst (Fintype.card Fq) (χ.funCoeff b) z = χ.expVal ((theta Fq K)⁻¹ ^ (b + 1) * z) := by
  have hQ : χ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  simp only [DrinfeldData.expVal, addConst, DrinfeldData.funCoeff, hQ]
  refine tsum_congr fun j => ?_
  rw [mul_pow, pow_mul]
  ring

/-- Constant part of the block identity in setting (N). -/
theorem addConst_nat_eq {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) (c0 : K) (B k : ℕ) (hk : k < N.m) :
    addConst (Fintype.card Fq) (N.φnat.funCoeff (N.m * B + (N.m - 1 - k))) (c0 ^ N.m) =
      (∑ i ∈ Finset.range (k * N.φnat.r + 1), addCompPowG (Fintype.card Fq) N.D k i *
        addConst (Fintype.card Fq) (N.φ'.funCoeff B) c0 ^ (Fintype.card Fq ^ i)) ^ N.m := by
  have := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have hm0 : N.m ≠ 0 := by omega
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  have hsupp := (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).1
  rw [addConst_funCoeff_rsh _ N.φnat_s, theta_inv_pow_nat N B k hk, ← mul_pow, midentity_exp]
  congr 1
  simp only [addConst_funCoeff_rsh _ hs']
  have h := IsMorphism.eval_expVal (isMorphG_addCompPowG N k)
    ((theta Fq K)⁻¹ ^ (B + 1) * c0)
  rw [addCompPowG_zero] at h
  rw [mul_assoc, ← h]
  refine tsum_eq_sum fun i hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [hsupp i (by rw [mul_comm]; omega), zero_mul]


/-! #### Lemma `reshape` -/

/-- **W2-14 (L). Lemma `reshape`, functional columns, setting (N).** The columns of length `len`
of `φ` at `u` and the columns of length `m len` of `φ^♮` at `u^m` generate algebraically
equivalent fields over `L(t)`. Route (manuscript proof of Lemma `reshape`, last sentence):
`isog_func` for `P : φ → φ'` (differential one); the block decomposition (`split`)
`σ^j f_{φ^♮,u^m}(s) = ∑_{a<m} s^{m-1-a} B_{aj}(s^m)`,
`B_{aj}(t) = ∑_d b_{ad}^{m q^j} (σ^{d+j} f)^{(m)}(t)` (triangular in the twists), with
`H^{(m)}(t^m) = H(t)^m`; substitute `s = t + w`, `(t+w)^m = t^m + w^m`, basis `(t+w)^{m-1-a}` of
`L(t)[w]/(w^{ml})` over `L(t)[w^m]/(w^{ml})`; the inverse comparison only takes `m`-th roots. Uses
`midentity_expCoeff`. (The evaluated version of Lemma `reshape` is not needed: Theorem `joint`
only uses the functional fields.) -/
theorem reshape_func {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {φ : DrinfeldData Fq K} (N : NormData φ) (hm : N.m ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg K n) :
    AlgEquivalent (RatFunc (LL K n 𝔭))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭) (funColAt arithEv1 𝔭 φ len x j) :
        LaurentSeries (LL K n 𝔭)))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL K n 𝔭)
        (funColAt arithEv1 𝔭 N.φnat (N.m * len) (x.pow N.m hm) j) : LaurentSeries (LL K n 𝔭))) := by
  have hE := endField_finiteDimensional φ N.P_morph.1
  obtain ⟨κ, hk⟩ := finInsepDegree_eq_ringChar_pow (endField φ) hE
  have hmk : N.m = ringChar Fq ^ κ := N.m_eq.trans hk
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have h1 := isog_func N.P_morph hPne 𝔭 len x
  rw [N.P_zero, FormalArg.smul_one_rsh] at h1
  exact h1.trans (reshape_func_gen arithEv1 N hm hmk 𝔭 len x
    (fun B k hk => addConst_nat_eq N x.c B k hk))

/-- **W2-14 (L). Lemma `reshape`, functional columns, setting (F).** Same route, constant parts `0`. -/
theorem reshape_func_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {φ : DrinfeldData Fq C} (N : NormData φ) (hm : N.m ≠ 0)
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (len : ℕ) (x : FormalArg C n) :
    AlgEquivalent (RatFunc (LL C n 𝔭))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭) (funColAt relEv1 𝔭 φ len x j) :
        LaurentSeries (LL C n 𝔭)))
      (fun j => (HahnSeries.ofPowerSeries ℤ (LL C n 𝔭)
        (funColAt relEv1 𝔭 N.φnat (N.m * len) (x.pow N.m hm) j) : LaurentSeries (LL C n 𝔭))) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : ExpChar (RatFunc Fq) (ringChar Fq) := ExpChar.prime hp
  obtain ⟨κ, hk⟩ := finInsepDegree_pow_of_ne_zero (F := RatFunc Fq) (E := endField φ)
    (ringChar Fq) (N.m_eq ▸ hm)
  have hmk : N.m = ringChar Fq ^ κ := N.m_eq.trans hk
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have h1 := isog_func_rel N.P_morph hPne 𝔭 len x
  rw [N.P_zero, FormalArg.smul_one_rsh] at h1
  refine h1.trans (reshape_func_gen relEv1 N hm hmk 𝔭 len x (fun B k hk => ?_))
  simp [relEv1, hm]

/-! #### Finiteness of `g` -/

/-! Helpers for W2-16 (opus-w2). -/
theorem trdeg_adjoin_lt_of_acl {k L : Type*} [Field k] [Field L] [Algebra k L] (G S0 : Set L)
    (hS0 : S0.Finite) (hG : G ⊆ algebraicClosure (IntermediateField.adjoin k S0) L) :
    Algebra.trdeg k (IntermediateField.adjoin k G) < Cardinal.aleph0 := by
  set F := IntermediateField.adjoin k S0
  set E := algebraicClosure F L
  have h1 : Algebra.EssFiniteType k F :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hS0)
  have h2 : FinTrdeg k E := FinTrdeg.trans k F E
  have hle : IntermediateField.adjoin k G ≤ E.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 hG
  let f : IntermediateField.adjoin k G →ₐ[k] E :=
    { toFun := fun z => ⟨z.1, hle z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : E => (z : L)) h :)
  exact (trdeg_le_of_injective f hf).trans_lt (trdeg_lt_aleph0 k E)

theorem obsConst_zero {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (ψ : DrinfeldData Fq K) (len : ℕ) (idx : ObsIdxAt ψ len) : obsConst ψ len 0 idx = 0 := by
  have hq : ψ.Q0 ≠ 0 := by have := ψ.two_le_Q0G; omega
  rcases idx with _ | _ | _ <;>
    simp [obsConst, addConst, zero_pow (pow_ne_zero _ hq)]

/-- **W2-16 (M). `g` is finite** (so `toNat` in `DeltaN` loses nothing). Route: `C_{λj}` is a
finite-dimensional `E_λ`-space (inside `W_{λj}`, spanned by finitely many `u_i`); only the levels
`j ≤ max b_i` have `C_{λj} ≠ 0`; by `isog_lincomb_obs` the field generated by all observations at
elements of `C_{λj}` is algebraic over the one generated by a finite basis, so has finite
transcendence degree. -/
theorem gPeriod_finite {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N) (c : Fin F.n → K)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] :
    Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭) < Cardinal.aleph0 := by
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  let ι : K →ₐ[RatFunc Fq] LL K F.n 𝔭 :=
    { (ιL 𝔭).comp MvPowerSeries.C with commutes' := fun r => ιL_C_algebraMap 𝔭 r }
  have hιobs : ∀ (ψ : DrinfeldData Fq K) len x idx,
      obsAt arithEv1 𝔭 ψ len ⟨x, 0, by simp⟩ idx = ι (obsConst ψ len x idx) := by
    intro ψ len x idx
    rw [obsAt_const]; rfl
  let g : K →+* F.S 𝔭 := algebraMap K (F.S 𝔭)
  have hg : Function.Injective g := RingHom.injective g
  set B := Finset.univ.sup cd.b
  have hfin : ∀ lam j, ∃ (d : ℕ) (s : Fin d → K), (∀ x, g x ∈ cd.W c 𝔭 lam j →
      ∃ e : Fin d → K, (∀ i, e i ∈ endField (cd.ψ lam)) ∧ x = ∑ i, e i * s i) := by
    intro lam j
    set E := endField (cd.ψ lam)
    let gl : K →ₗ[E] F.S 𝔭 := (Algebra.linearMap K (F.S 𝔭)).restrictScalars E
    have hgl : Function.Injective gl := hg
    set Pre := (cd.W c 𝔭 lam j).comap gl
    have hWfin : FiniteDimensional E (cd.W c 𝔭 lam j) := by
      apply FiniteDimensional.span_of_finite
      refine (Set.finite_range (cd.u c 𝔭)).subset ?_
      rintro _ ⟨i, -, -, rfl⟩; exact ⟨i, rfl⟩
    have hmap : Pre.map gl ≤ cd.W c 𝔭 lam j := Submodule.map_comap_le _ _
    have : FiniteDimensional E (Pre.map gl) := Submodule.finiteDimensional_of_le hmap
    have : FiniteDimensional E Pre :=
      LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective gl hgl Pre).symm
    obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := E) (M := Pre)
    refine ⟨d, fun i => (s i : K), fun x hx => ?_⟩
    have hx' : (⟨x, hx⟩ : Pre) ∈ Submodule.span E (Set.range s) := by rw [hs]; trivial
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx'
    refine ⟨fun i => (e i : K), fun i => (e i).2, ?_⟩
    have := congrArg Subtype.val he
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [← this]
    rfl
  choose d s hspan using hfin
  let fn : (Σ lam : Fin cd.ℓ, Σ j : Fin (B + 1), Σ _ : Fin (d lam j), ObsIdxAt (cd.ψ lam) j) →
      LL K F.n 𝔭 := fun t => ι (obsConst (cd.ψ t.1) t.2.1 (s t.1 t.2.1 t.2.2.1) t.2.2.2)
  have hS0 : (Set.range fn).Finite := Set.finite_range fn
  rw [ClassData.periodField, AlgEquiv.trdeg_eq (IntermediateField.equivMap _ ι),
    IntermediateField.adjoin_map]
  refine trdeg_adjoin_lt_of_acl _ _ hS0 ?_
  rintro _ ⟨y, ⟨lam, j, x, hj, ⟨-, hxW⟩, idx, rfl⟩, rfl⟩
  by_cases hjB : B < j
  · have hW : cd.W c 𝔭 lam j = ⊥ := by
      rw [ClassData.W, Submodule.span_eq_bot]
      rintro _ ⟨i, -, hi, rfl⟩
      have : cd.b i ≤ B := Finset.le_sup (Finset.mem_univ i)
      omega
    rw [hW, Submodule.mem_bot] at hxW
    have : x = 0 := hg (by rw [map_zero]; exact hxW)
    rw [this, obsConst_zero, map_zero]; exact zero_mem _
  · rw [not_lt] at hjB
    obtain ⟨e, he, rfl⟩ := hspan lam j x hxW
    set xs : Fin (d lam j) → FormalArg K F.n := fun i => ⟨s lam j i, 0, by simp⟩
    have hlin : FormalArg.lin e xs = ⟨∑ i, e i * s lam j i, 0, by simp⟩ := by
      simp [FormalArg.lin, xs]
    have h := isog_lincomb_obs (cd.ψ_s lam) 𝔭 e he xs (fun _ => j) j (fun _ => le_rfl) idx
    rw [hlin, hιobs] at h
    refine acl_mono ?_ (mem_algebraicClosure_iff.2 h)
    rintro _ ⟨i, j', rfl⟩
    exact ⟨⟨lam, ⟨j, by omega⟩, i, j'⟩, (hιobs _ _ _ _).symm⟩

end Wave2

/-! ### Proposition `columns`, Theorem `joint` and the assembly

Moved to `Drinfeld/PhaseCMain.lean` (opus-wire, 2026-12-24): sections `ColumnsProofs` and
`Wave3`, including `joint_functional_*` and `mainA_drinfeld_*_assembly`, now sit downstream of
the Zariski route `PhaseCZariski.translate_core_proof`. -/

end

end DenisAxSchanuel
