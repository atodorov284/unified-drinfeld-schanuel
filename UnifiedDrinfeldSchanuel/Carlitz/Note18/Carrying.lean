module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.KernelCarry
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.FactorialAlignment
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.BlockLimit
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Base-`q` carrying for products of factorial kernels (C24; Note 18, Lemma 3)

A product of kernels `∏_{j ∈ m} K_r(T_{n+j})` (a multiset `m` of indices) is
rewritten by repeated carrying `K_r(T_h)^q (T_{h+1} - θ) = K_r(T_{h+1}) (T_{h+1} - θ^{q^r})`
into a product over base-`q` digits `δ` of the same weight `∑ q^j`, times a
polynomial in `θ^{q^r}` of degree at most `#m`. The extra factors are independent of
the Frobenius column `r`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `∏_{j ∈ m} K_r(T_{n+j})`. -/
def kerProd (r n : ℕ) (m : Multiset ℕ) : Polynomial F := (m.map fun j => Kat (F := F) r (n + j)).prod

/-- The weight `∑_{j ∈ m} q^j`. -/
def kerWeight (F : Type*) [Fintype F] (m : Multiset ℕ) : ℕ := (m.map fun j => q F ^ j).sum

omit [Fintype F] in
private theorem u_ne_zero : (u : KInf F) ≠ 0 := by
  intro hz
  have h := w_u (F := F)
  rw [hz, map_zero] at h
  exact exp_ne_zero h.symm

/-- One normalized kernel factor tends to `1`:
`θ^{-r q^(n+j)} K_r(T_{n+j}) → 1`. -/
theorem tendsto_normalized_Kat (r j : ℕ) :
    Tendsto (fun n : ℕ => (u : KInf F) ^ (r * q F ^ (n + j)) *
      polynomialMap (Kat (F := F) r (n + j))) atTop (𝓝 1) := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hqpos : 0 < q F := Nat.zero_lt_of_lt hq
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  have hfactor (n : ℕ) :
      (u : KInf F) ^ (r * q F ^ (n + j)) *
        polynomialMap (Kat (F := F) r (n + j)) =
      ∏ i ∈ Finset.range r,
        (1 - (u : KInf F) ^ (q F ^ (n + j)) * theta ^ (q F ^ i)) := by
    rw [Kat, eval_K, Kr_eval, map_prod]
    have hpow : (u : KInf F) ^ (r * q F ^ (n + j)) =
        ∏ _i ∈ Finset.range r, (u : KInf F) ^ (q F ^ (n + j)) := by
      simp only [Finset.prod_const, Finset.card_range, ← pow_mul, Nat.mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_sub, Tpow, map_pow, map_pow, hX, mul_sub]
    congr 1
    rw [theta, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ u_ne_zero)]
  simp_rw [hfactor]
  rw [show (1 : KInf F) = ∏ _i ∈ Finset.range r, (1 - 0 * theta ^ (q F ^ 0)) by simp]
  apply tendsto_finsetProd
  intro i _
  have hz : Tendsto (fun n : ℕ => (u : KInf F) ^ (q F ^ (n + j))) atTop (𝓝 0) := by
    simpa [pow_add] using
      (tendsto_scaled_u_pow (F := F) (q F ^ j) (pow_pos hqpos j))
  simpa using (tendsto_const_nhds.sub (hz.mul_const (theta ^ (q F ^ i))) :
    Tendsto (fun n : ℕ => (1 : KInf F) -
      (u : KInf F) ^ (q F ^ (n + j)) * theta ^ (q F ^ i)) atTop
      (𝓝 (1 - 0 * theta ^ (q F ^ i))))

/-- **(2.13), canonical product form.**  For a fixed finite multiset `m` of
indices, the normalized product of the kernels tends to `1`:
`θ^{-r (∑_{j∈m} q^j) q^n} ∏_{j∈m} K_r(T_{n+j}) → 1`.
Taking for `m` the base-`q` digit multiset `δ` of `W` gives [P, Lemma 2.4
(2.13)] with `K_{W,r}(n) = ∏_j K_r(T_{n+j})^{δ_j}`. -/
theorem tendsto_normalized_kerProd (r : ℕ) (m : Multiset ℕ) :
    Tendsto (fun n : ℕ => (u : KInf F) ^ (r * kerWeight F m * q F ^ n) *
      polynomialMap (kerProd (F := F) r n m)) atTop (𝓝 1) := by
  classical
  induction m using Multiset.induction with
  | empty =>
      simp [kerProd, kerWeight]
  | cons a s ih =>
      have hfun :
          (fun n : ℕ => (u : KInf F) ^ (r * kerWeight F (a ::ₘ s) * q F ^ n) *
            polynomialMap (kerProd (F := F) r n (a ::ₘ s))) =
          (fun n : ℕ => ((u : KInf F) ^ (r * q F ^ (n + a)) *
              polynomialMap (Kat (F := F) r (n + a))) *
            ((u : KInf F) ^ (r * kerWeight F s * q F ^ n) *
              polynomialMap (kerProd (F := F) r n s))) := by
        funext n
        simp only [kerProd, kerWeight, Multiset.map_cons, Multiset.sum_cons,
          Multiset.prod_cons, map_mul]
        have hexp : r * (q F ^ a + (s.map fun j => q F ^ j).sum) * q F ^ n =
            r * q F ^ (n + a) + r * (s.map fun j => q F ^ j).sum * q F ^ n := by
          rw [pow_add]
          ring
        rw [hexp, pow_add]
        ring
      rw [hfun]
      simpa using (tendsto_normalized_Kat (F := F) r a).mul ih

/-- **C24.** Iterated carrying with `r`-independent correction factors. -/
theorem exists_carry (n : ℕ) (m : Multiset ℕ) :
    ∃ δ : Multiset ℕ, (∀ j, δ.count j < q F) ∧ kerWeight F δ = kerWeight F m ∧
      Multiset.card δ ≤ Multiset.card m ∧
      ∃ (U : Polynomial (Polynomial F)) (V : Polynomial F), V ≠ 0 ∧ U.natDegree ≤ Multiset.card m ∧
        ∀ r, V * kerProd r n m = kerProd r n δ * U.eval (X ^ (q F ^ r)) := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  induction hc : Multiset.card m using Nat.strong_induction_on generalizing m with
  | _ c ih =>
  by_cases hall : ∀ j, m.count j < q F
  · exact ⟨m, hall, rfl, hc.le, 1, 1, one_ne_zero, by simp, by simp⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  set rep := Multiset.replicate (q F) j
  have hle : rep ≤ m := Multiset.le_count_iff_replicate_le.mp hj
  set m' := m - rep + {j + 1}
  have hcard : Multiset.card m' = c - q F + 1 := by
    simp only [m', Multiset.card_add, Multiset.card_sub hle, Multiset.card_replicate, rep,
      Multiset.card_singleton, hc]
  have hqc : q F ≤ c := by
    rw [← hc]
    simpa [rep] using Multiset.card_le_card hle
  obtain ⟨δ, hδ, hw, hcδ, U', V', hV', hU', hrel⟩ :=
    ih (c - q F + 1) (by omega) m' hcard
  have hsplit (f : ℕ → Polynomial F) : (m.map f).prod = ((m - rep).map f).prod * f j ^ q F := by
    conv_lhs => rw [← Multiset.sub_add_cancel hle]
    simp [rep, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
  have hwsplit : kerWeight F m = kerWeight F (m - rep) + q F * q F ^ j := by
    unfold kerWeight
    conv_lhs => rw [← Multiset.sub_add_cancel hle]
    simp [rep, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate]
  refine ⟨δ, hδ, ?_, ?_, U' * (C (Tpow F (n + j + 1)) - X), V' * (Tpow F (n + j + 1) - X),
    mul_ne_zero hV' (Tpow_succ_sub_X_ne_zero (n + j)), ?_, ?_⟩
  · rw [hw, hwsplit]
    simp [kerWeight, m', Multiset.map_add, Multiset.sum_add, pow_succ]
    ring
  · omega
  · refine (natDegree_mul_le).trans ?_
    have : (C (Tpow F (n + j + 1)) - X : Polynomial (Polynomial F)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    omega
  · intro r
    have h1 := hrel r
    have hK := Kat_pow_mul (F := F) r (n + j)
    simp only [kerProd] at h1 ⊢
    rw [hsplit, eval_mul]
    have hm' : ((m'.map fun i => Kat (F := F) r (n + i))).prod =
        (((m - rep).map fun i => Kat (F := F) r (n + i))).prod * Kat r (n + (j + 1)) := by
      simp [m', Multiset.map_add, Multiset.prod_add]
    rw [hm'] at h1
    simp only [eval_sub, eval_C, eval_X]
    rw [← Nat.add_assoc] at h1
    calc
      V' * (Tpow F (n + j + 1) - X) *
          ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod * Kat r (n + j) ^ q F)
        = V' * ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod *
            (Kat r (n + j) ^ q F * (Tpow F (n + j + 1) - X))) := by ring
      _ = V' * ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod *
            Kat r (n + j + 1)) * (Tpow F (n + j + 1) - X ^ (q F ^ r)) := by rw [hK]; ring
      _ = _ := by rw [h1]; ring

/-- Indices shifted down after removing the zeros. -/
def digitShift (m : Multiset ℕ) : Multiset ℕ := (m.filter (0 < ·)).map (· - 1)

theorem eq_replicate_add_shift (m : Multiset ℕ) :
    m = Multiset.replicate (m.count 0) 0 + (digitShift m).map (· + 1) := by
  classical
  conv_lhs => rw [← Multiset.filter_add_not (· = 0) m]
  congr 1
  · rw [Multiset.filter_eq' m 0]
  · rw [digitShift, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (Multiset.filter (fun x => ¬x = 0) m)]
    have : Multiset.filter (fun x => ¬x = 0) m = Multiset.filter (0 < ·) m :=
      Multiset.filter_congr fun x _ => by omega
    rw [this]
    apply Multiset.map_congr rfl
    intro x hx
    have := (Multiset.mem_filter.mp hx).2
    simp only [Function.comp_apply, id]
    omega

omit [Field F] in
theorem kerWeight_decomp (m : Multiset ℕ) :
    kerWeight F m = m.count 0 + q F * kerWeight F (digitShift m) := by
  conv_lhs => rw [eq_replicate_add_shift m]
  simp only [kerWeight, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, Multiset.map_map, Function.comp_def, pow_zero, smul_eq_mul, mul_one,
    pow_succ]
  congr 1
  rw [Multiset.sum_map_mul_right, mul_comm]

theorem count_digitShift (m : Multiset ℕ) (j : ℕ) : (digitShift m).count j = m.count (j + 1) := by
  classical
  rw [digitShift, ← Multiset.count_map_eq_count' (· + 1) _ (add_left_injective 1),
    Multiset.map_map]
  conv_rhs => rw [← Multiset.filter_add_not (0 < ·) m, Multiset.count_add]
  have h0 : Multiset.count (j + 1) (Multiset.filter (fun x => ¬0 < x) m) = 0 :=
    Multiset.count_eq_zero.mpr fun h => by
      have := (Multiset.mem_filter.mp h).2; omega
  rw [h0, add_zero]
  congr 1
  conv_rhs => rw [← Multiset.map_id (Multiset.filter (0 < ·) m)]
  apply Multiset.map_congr rfl
  intro x hx
  have := (Multiset.mem_filter.mp hx).2
  simp only [Function.comp_apply, id]
  omega

/-- Base-`q` digits are unique: the carried product depends only on the weight. -/
theorem eq_of_kerWeight_eq {m m' : Multiset ℕ} (hm : ∀ j, m.count j < q F)
    (hm' : ∀ j, m'.count j < q F) (h : kerWeight F m = kerWeight F m') : m = m' := by
  have hq : 2 ≤ q F := Fintype.one_lt_card
  induction hW : kerWeight F m using Nat.strong_induction_on generalizing m m' with
  | _ W ih =>
  have d := kerWeight_decomp (F := F) m
  have d' := kerWeight_decomp (F := F) m'
  have h0 : m.count 0 = m'.count 0 := by
    have e1 : kerWeight F m % q F = m.count 0 := by
      rw [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm 0)]
    have e2 : kerWeight F m' % q F = m'.count 0 := by
      rw [d', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hm' 0)]
    rw [← e1, ← e2, h]
  have hs : kerWeight F (digitShift m) = kerWeight F (digitShift m') := by
    have e := d.symm.trans (h.trans d')
    rw [h0] at e
    have e2 : q F * kerWeight F (digitShift m) = q F * kerWeight F (digitShift m') := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) e2
  by_cases hz : digitShift m = 0
  · have hz' : digitShift m' = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have : 0 < kerWeight F (digitShift m') :=
        lt_of_lt_of_le (pow_pos (by omega : 0 < q F) x)
          (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx))
      rw [← hs, hz] at this
      simp [kerWeight] at this
    rw [eq_replicate_add_shift m, eq_replicate_add_shift m', hz, hz', h0]
  · have hlt : kerWeight F (digitShift m) < W := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hz
      have hpos : 0 < kerWeight F (digitShift m) :=
        lt_of_lt_of_le (pow_pos (by omega : 0 < q F) x)
          (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx))
      rw [← hW, d]
      nlinarith
    have := ih _ hlt (fun j => by rw [count_digitShift]; exact hm _)
      (fun j => by rw [count_digitShift]; exact hm' _) hs rfl
    rw [eq_replicate_add_shift m, eq_replicate_add_shift m', this, h0]

end

end Carlitz
