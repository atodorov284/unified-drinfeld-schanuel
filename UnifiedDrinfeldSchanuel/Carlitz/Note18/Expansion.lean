module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Carrying
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.KernelValue

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The coefficient expansion of nonlinear errors ([P, Lemma 3.2], `α = 1`)

Every Frobenius-dependent quantity in the expansion of a polynomial in the early
errors is the value at `U = θ^{q^r}` of a polynomial in `U` with `r`-independent
coefficients (`twEval`), except for products of factorial kernels. Those are
brought to the canonical kernel `K_{W,r}(n)` of their weight `W` by carrying.

This file sets up:

* `twEval r Φ = Φ(θ^{q^r})` for `Φ ∈ A[U]`, and degree bounds for coefficients;
* the base-`q` digit multiset `digitsMs W` and the canonical kernel `Kcan r n W`;
* carrying with explicit degree bounds (`exists_carry_bounded`), and the product
  rule `Kcan W₁ · Kcan W₂ = Kcan (W₁ + W₂) · U(θ^{q^r}) / V` (`exists_Kcan_mul`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### Evaluation at `θ^{q^r}` and coefficient degrees -/

/-- `Φ(θ^{q^r})` for a polynomial `Φ ∈ A[U]` whose coefficients do not depend on `r`. -/
def twEval (r : ℕ) (Φ : Polynomial (A F)) : A F := Φ.eval (X ^ (q F ^ r))

theorem twEval_add (r : ℕ) (Φ Ψ : Polynomial (A F)) :
    twEval r (Φ + Ψ) = twEval r Φ + twEval r Ψ := eval_add

theorem twEval_mul (r : ℕ) (Φ Ψ : Polynomial (A F)) :
    twEval r (Φ * Ψ) = twEval r Φ * twEval r Ψ := eval_mul

theorem twEval_C (r : ℕ) (a : A F) : twEval r (C a) = a := eval_C

theorem twEval_prod {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → Polynomial (A F)) :
    twEval r (∏ i ∈ s, f i) = ∏ i ∈ s, twEval r (f i) := eval_prod _ _ _

theorem twEval_one (r : ℕ) : twEval (F := F) r 1 = 1 := eval_one

theorem twEval_zero (r : ℕ) : twEval (F := F) r 0 = 0 := eval_zero

/-- All coefficients of `Φ ∈ A[U]` have `θ`-degree at most `H`. -/
def CoeffDegLE (H : ℕ) (Φ : Polynomial (A F)) : Prop := ∀ i, (Φ.coeff i).natDegree ≤ H

omit [Fintype F] in
theorem CoeffDegLE.mono {H H' : ℕ} {Φ : Polynomial (A F)} (h : CoeffDegLE H Φ) (hH : H ≤ H') :
    CoeffDegLE H' Φ := fun i => (h i).trans hH

omit [Fintype F] in
theorem CoeffDegLE.zero (H : ℕ) : CoeffDegLE H (0 : Polynomial (A F)) := fun i => by simp

omit [Fintype F] in
theorem CoeffDegLE.C {H : ℕ} {a : A F} (ha : a.natDegree ≤ H) : CoeffDegLE H (C a) := by
  intro i
  rw [coeff_C]
  split_ifs <;> simp [ha]

omit [Fintype F] in
theorem CoeffDegLE.add {H : ℕ} {Φ Ψ : Polynomial (A F)} (h : CoeffDegLE H Φ)
    (h' : CoeffDegLE H Ψ) : CoeffDegLE H (Φ + Ψ) := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (h i) (h' i))

omit [Fintype F] in
theorem CoeffDegLE.mul {H H' : ℕ} {Φ Ψ : Polynomial (A F)} (h : CoeffDegLE H Φ)
    (h' : CoeffDegLE H' Ψ) : CoeffDegLE (H + H') (Φ * Ψ) := fun i => by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact (natDegree_mul_le).trans (Nat.add_le_add (h _) (h' _))

omit [Fintype F] in
theorem CoeffDegLE.smul {H H' : ℕ} {a : A F} {Φ : Polynomial (A F)} (ha : a.natDegree ≤ H)
    (h : CoeffDegLE H' Φ) : CoeffDegLE (H + H') (Polynomial.C a * Φ) :=
  (CoeffDegLE.C ha).mul h

/-! ### Base-`q` digits and the canonical kernel -/

/-- The base-`q` digit multiset of `W`: the index `j` occurs as often as the `j`-th
digit of `W`. -/
def digitsMs (F : Type*) [Field F] [Fintype F] (W : ℕ) : Multiset ℕ :=
  if h : W = 0 then 0 else
    have : W / q F < W := Nat.div_lt_self (Nat.pos_of_ne_zero h) Fintype.one_lt_card
    Multiset.replicate (W % q F) 0 + (digitsMs F (W / q F)).map (· + 1)
termination_by W

theorem digitsMs_zero : digitsMs F 0 = 0 := by
  rw [digitsMs]; simp

theorem digitsMs_of_ne_zero {W : ℕ} (hW : W ≠ 0) :
    digitsMs F W = Multiset.replicate (W % q F) 0 + (digitsMs F (W / q F)).map (· + 1) := by
  rw [digitsMs]
  simp [hW]

theorem kerWeight_digitsMs (W : ℕ) : kerWeight F (digitsMs F W) = W := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [digitsMs_zero, kerWeight]
  have hq : 1 < q F := Fintype.one_lt_card
  rw [digitsMs_of_ne_zero hW.ne']
  have h := ih (W / q F) (Nat.div_lt_self hW hq)
  simp only [kerWeight, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, Multiset.map_map, Function.comp_def, pow_zero, smul_eq_mul,
    mul_one, pow_succ] at h ⊢
  have hmul : ((digitsMs F (W / q F)).map fun j => q F ^ j * q F).sum =
      ((digitsMs F (W / q F)).map fun j => q F ^ j).sum * q F := by
    rw [Multiset.sum_map_mul_right]
  rw [hmul, h]
  exact Nat.mod_add_div' W (q F)

theorem count_digitsMs_lt (W j : ℕ) : (digitsMs F W).count j < q F := by
  have hq : 1 < q F := Fintype.one_lt_card
  induction W using Nat.strong_induction_on generalizing j with
  | _ W ih =>
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [digitsMs_zero]; omega
  rw [digitsMs_of_ne_zero hW.ne', Multiset.count_add]
  rcases j with _ | j
  · have : (Multiset.map (· + 1) (digitsMs F (W / q F))).count 0 = 0 := by
      rw [Multiset.count_eq_zero]
      simp
    rw [this, Multiset.count_replicate_self]
    exact Nat.mod_lt _ (by omega)
  · have h0 : ¬ (0 = j + 1) := by omega
    simp only [Multiset.count_replicate, h0, ↓reduceIte, zero_add]
    rw [Multiset.count_map_eq_count' (· + 1) _ (add_left_injective 1)]
    exact ih _ (Nat.div_lt_self hW hq) j

omit [Field F] in
theorem kerWeight_add (a b : Multiset ℕ) : kerWeight F (a + b) = kerWeight F a + kerWeight F b := by
  simp [kerWeight, Multiset.map_add, Multiset.sum_add]

theorem card_le_kerWeight (m : Multiset ℕ) : Multiset.card m ≤ kerWeight F m := by
  have hq : 1 ≤ q F := Fintype.card_pos
  unfold kerWeight
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have : 1 ≤ q F ^ a := Nat.one_le_pow _ _ hq
    omega

theorem lt_of_mem_le_kerWeight {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) : j < kerWeight F m + 1 := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hle : q F ^ j ≤ kerWeight F m := by
    unfold kerWeight
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hj)
  have : j < q F ^ j := Nat.lt_pow_self hq
  omega

/-- The canonical kernel `K_{W,r}(n) = ∏_j K_r(T_{n+j})^{δ_j}` of a weight `W`. -/
def Kcan (r n W : ℕ) : A F := kerProd r n (digitsMs F W)

@[simp] theorem Kcan_zero (r n : ℕ) : Kcan (F := F) r n 0 = 1 := by
  simp [Kcan, kerProd, digitsMs_zero]

theorem Kcan_pow (r n j : ℕ) : Kcan (F := F) r n (q F ^ j) = Kat r (n + j) := by
  have hdig : digitsMs F (q F ^ j) = {j} := by
    apply eq_of_kerWeight_eq (F := F) (count_digitsMs_lt _)
    · intro i
      rw [Multiset.count_singleton]
      have : 1 < q F := Fintype.one_lt_card
      split_ifs <;> omega
    · rw [kerWeight_digitsMs]; simp [kerWeight]
  simp [Kcan, hdig, kerProd]

/-- [P, (2.13)] for the canonical kernel: `θ^{-rWq^n} K_{W,r}(n) → 1`. This discharges the
hypothesis `hK` of `KernelRel.cancellation`. -/
theorem tendsto_normalized_Kcan (W r : ℕ) :
    Filter.Tendsto (fun n : ℕ => (u : KInf F) ^ (q F ^ n * (W * r)) *
      polynomialMap (Kcan (F := F) r n W)) Filter.atTop (nhds 1) := by
  have h := tendsto_normalized_kerProd (F := F) r (digitsMs F W)
  rw [kerWeight_digitsMs] at h
  convert h using 4
  · ring
  · rfl

/-! ### Carrying with degree bounds -/

/-- **C24 with bounds.** Iterated carrying, recording that the `r`-independent correction
factors have `θ`-degree `O(q^n)`. -/
theorem exists_carry_bounded (n : ℕ) (m : Multiset ℕ) (B : ℕ) (hB : ∀ j ∈ m, j < B) :
    ∃ δ : Multiset ℕ, (∀ j, δ.count j < q F) ∧ kerWeight F δ = kerWeight F m ∧
      ∃ (U : Polynomial (A F)) (V : A F), V ≠ 0 ∧ U.natDegree ≤ Multiset.card m ∧
        V.natDegree ≤ Multiset.card m * q F ^ (n + B + Multiset.card m) ∧
        CoeffDegLE (Multiset.card m * q F ^ (n + B + Multiset.card m)) U ∧
        ∀ r, V * kerProd r n m = kerProd r n δ * twEval r U := by
  classical
  have hq : 2 ≤ q F := Fintype.one_lt_card
  induction hc : Multiset.card m using Nat.strong_induction_on generalizing m B with
  | _ c ih =>
  by_cases hall : ∀ j, m.count j < q F
  · refine ⟨m, hall, rfl, 1, 1, one_ne_zero, by simp, by simp, ?_, fun r => by
      simp [twEval]⟩
    exact (CoeffDegLE.C (by simp)).mono (Nat.zero_le _)
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  set rep := Multiset.replicate (q F) j
  have hle : rep ≤ m := Multiset.le_count_iff_replicate_le.mp hj
  have hjm : j ∈ m := Multiset.count_pos.mp (by omega)
  have hjB : j < B := hB j hjm
  set m' := m - rep + {j + 1}
  have hcard : Multiset.card m' = c - q F + 1 := by
    simp only [m', Multiset.card_add, Multiset.card_sub hle, Multiset.card_replicate, rep,
      Multiset.card_singleton, hc]
  have hqc : q F ≤ c := by
    rw [← hc]
    simpa [rep] using Multiset.card_le_card hle
  have hB' : ∀ i ∈ m', i < B + 1 := by
    intro i hi
    simp only [m', Multiset.mem_add, Multiset.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact Nat.lt_succ_of_lt (hB i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi))
    · omega
  obtain ⟨δ, hδ, hw, U', V', hV', hU', hVdeg, hUdeg, hrel⟩ :=
    ih (c - q F + 1) (by omega) m' (B + 1) hB' hcard
  have hsplit (f : ℕ → Polynomial F) : (m.map f).prod = ((m - rep).map f).prod * f j ^ q F := by
    conv_lhs => rw [← Multiset.sub_add_cancel hle]
    simp [rep, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
  have hwsplit : kerWeight F m = kerWeight F (m - rep) + q F * q F ^ j := by
    unfold kerWeight
    conv_lhs => rw [← Multiset.sub_add_cancel hle]
    simp [rep, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate]
  -- the bound for the new factor and for the recursive one
  set E := n + B + c
  have hpowE : q F ^ (n + (B + 1) + (c - q F + 1)) ≤ q F ^ E :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hTdeg : (Tpow F (n + j + 1)).natDegree ≤ q F ^ E := by
    rw [Tpow, natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlinV : (Tpow F (n + j + 1) - X).natDegree ≤ q F ^ E :=
    (natDegree_sub_le _ _).trans (max_le hTdeg (by
      rw [natDegree_X]; exact Nat.one_le_pow _ _ (by omega)))
  have hboundRec : (c - q F + 1) * q F ^ (n + (B + 1) + (c - q F + 1)) + q F ^ E ≤
      c * q F ^ E := by
    have h1 : (c - q F + 1) * q F ^ (n + (B + 1) + (c - q F + 1)) ≤ (c - q F + 1) * q F ^ E :=
      Nat.mul_le_mul_left _ hpowE
    have h2 : (c - q F + 1) * q F ^ E + q F ^ E = (c - q F + 2) * q F ^ E := by ring
    have h3 : (c - q F + 2) * q F ^ E ≤ c * q F ^ E := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨δ, hδ, ?_, U' * (C (Tpow F (n + j + 1)) - X), V' * (Tpow F (n + j + 1) - X),
    mul_ne_zero hV' (Tpow_succ_sub_X_ne_zero (n + j)), ?_, ?_, ?_, ?_⟩
  · rw [hw, hwsplit]
    simp [kerWeight, m', Multiset.map_add, Multiset.sum_add, pow_succ]
    ring
  · refine (natDegree_mul_le).trans ?_
    have : (C (Tpow F (n + j + 1)) - X : Polynomial (Polynomial F)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    omega
  · refine (natDegree_mul_le).trans ?_
    omega
  · have hlin : CoeffDegLE (q F ^ E) (C (Tpow F (n + j + 1)) - X : Polynomial (A F)) := by
      intro i
      rw [coeff_sub, coeff_C, coeff_X]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · split_ifs <;> simp [hTdeg]
      · split_ifs <;> simp
    exact ((hUdeg.mul hlin).mono (by omega))
  · intro r
    have h1 := hrel r
    have hK := Kat_pow_mul (F := F) r (n + j)
    simp only [kerProd] at h1 ⊢
    rw [hsplit, twEval_mul]
    have hm' : ((m'.map fun i => Kat (F := F) r (n + i))).prod =
        (((m - rep).map fun i => Kat (F := F) r (n + i))).prod * Kat r (n + (j + 1)) := by
      simp [m', Multiset.map_add, Multiset.prod_add]
    rw [hm'] at h1
    simp only [twEval, eval_sub, eval_C, eval_X] at h1 ⊢
    rw [← Nat.add_assoc] at h1
    calc
      V' * (Tpow F (n + j + 1) - X) *
          ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod * Kat r (n + j) ^ q F)
        = V' * ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod *
            (Kat r (n + j) ^ q F * (Tpow F (n + j + 1) - X))) := by ring
      _ = V' * ((((m - rep).map fun i => Kat (F := F) r (n + i))).prod *
            Kat r (n + j + 1)) * (Tpow F (n + j + 1) - X ^ (q F ^ r)) := by rw [hK]; ring
      _ = _ := by rw [h1]; ring

/-- The carrying bound used for products of canonical kernels of weight at most `M`. -/
def carryBound (F : Type*) [Fintype F] (n M : ℕ) : ℕ := M * q F ^ (n + 2 * M + 1)

/-- Product rule for canonical kernels: `V · K_{W₁,r} K_{W₂,r} = K_{W₁+W₂,r} · U(θ^{q^r})`
with `r`-independent `U, V` of degree `O(q^n)`. -/
theorem exists_Kcan_mul (n W₁ W₂ M : ℕ) (hM : W₁ + W₂ ≤ M) :
    ∃ (U : Polynomial (A F)) (V : A F), V ≠ 0 ∧ U.natDegree ≤ M ∧
      V.natDegree ≤ carryBound F n M ∧ CoeffDegLE (carryBound F n M) U ∧
      ∀ r, V * (Kcan r n W₁ * Kcan r n W₂) = Kcan r n (W₁ + W₂) * twEval r U := by
  classical
  set m := digitsMs F W₁ + digitsMs F W₂
  have hw : kerWeight F m = W₁ + W₂ := by
    rw [kerWeight_add, kerWeight_digitsMs, kerWeight_digitsMs]
  have hcard : Multiset.card m ≤ M := (card_le_kerWeight (F := F) m).trans (hw ▸ hM)
  have hB : ∀ j ∈ m, j < M + 1 := fun j hj =>
    (lt_of_mem_le_kerWeight (F := F) hj).trans_le (by omega)
  obtain ⟨δ, hδ, hδw, U, V, hV, hUd, hVd, hUc, hrel⟩ := exists_carry_bounded (F := F) n m (M + 1) hB
  have hδ' : δ = digitsMs F (W₁ + W₂) :=
    eq_of_kerWeight_eq hδ (count_digitsMs_lt _) (by rw [hδw, hw, kerWeight_digitsMs])
  have hbound : Multiset.card m * q F ^ (n + (M + 1) + Multiset.card m) ≤ carryBound F n M := by
    unfold carryBound
    have hq : 1 ≤ q F := Fintype.card_pos
    exact Nat.mul_le_mul hcard (Nat.pow_le_pow_right hq (by omega))
  refine ⟨U, V, hV, hUd.trans hcard, hVd.trans hbound, hUc.mono hbound, fun r => ?_⟩
  have := hrel r
  rw [hδ'] at this
  simpa [Kcan, kerProd, m, Multiset.map_add, Multiset.prod_add] using this

/-- The base-`q` digit multiset of `W` has at most `(q - 1)(log_q W + 1)` elements. -/
theorem card_digitsMs_le (W : ℕ) :
    Multiset.card (digitsMs F W) ≤ (q F - 1) * (Nat.log (q F) W + 1) := by
  have hq : 1 < q F := Fintype.one_lt_card
  induction W using Nat.strong_induction_on with
  | _ W ih =>
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp [digitsMs_zero]
  rw [digitsMs_of_ne_zero hW.ne', Multiset.card_add, Multiset.card_replicate, Multiset.card_map]
  have hmod : W % q F ≤ q F - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
  rcases Nat.lt_or_ge W (q F) with hlt | hge
  · rw [Nat.div_eq_of_lt hlt, digitsMs_zero, Multiset.card_zero]
    nlinarith
  · have h := ih (W / q F) (Nat.div_lt_self hW hq)
    have hlog : Nat.log (q F) (W / q F) + 1 = Nat.log (q F) W := by
      rw [Nat.log_div_base]
      have : 1 ≤ Nat.log (q F) W := Nat.log_pos hq hge
      omega
    rw [← hlog]
    nlinarith

/-- `K(M) = 2(q-1)(log_q M + 1)` bounds the carrying degree for weights up to `M`. -/
def carryDeg (F : Type*) [Fintype F] (M : ℕ) : ℕ := 2 * (q F - 1) * (Nat.log (q F) M + 1)

/-- Product rule for canonical kernels with the carrying degree bounded by the digit count. -/
theorem exists_Kcan_mul' (n W₁ W₂ M : ℕ) (hM : W₁ + W₂ ≤ M) :
    ∃ (U : Polynomial (A F)) (V : A F), V ≠ 0 ∧ U.natDegree ≤ carryDeg F M ∧
      V.natDegree ≤ carryBound F n M ∧ CoeffDegLE (carryBound F n M) U ∧
      ∀ r, V * (Kcan r n W₁ * Kcan r n W₂) = Kcan r n (W₁ + W₂) * twEval r U := by
  classical
  set m := digitsMs F W₁ + digitsMs F W₂
  have hw : kerWeight F m = W₁ + W₂ := by
    rw [kerWeight_add, kerWeight_digitsMs, kerWeight_digitsMs]
  have hcard : Multiset.card m ≤ M := (card_le_kerWeight (F := F) m).trans (hw ▸ hM)
  have hB : ∀ j ∈ m, j < M + 1 := fun j hj =>
    (lt_of_mem_le_kerWeight (F := F) hj).trans_le (by omega)
  obtain ⟨δ, hδ, hδw, U, V, hV, hUd, hVd, hUc, hrel⟩ := exists_carry_bounded (F := F) n m (M + 1) hB
  have hδ' : δ = digitsMs F (W₁ + W₂) :=
    eq_of_kerWeight_eq hδ (count_digitsMs_lt _) (by rw [hδw, hw, kerWeight_digitsMs])
  have hbound : Multiset.card m * q F ^ (n + (M + 1) + Multiset.card m) ≤ carryBound F n M := by
    unfold carryBound
    have hq : 1 ≤ q F := Fintype.card_pos
    exact Nat.mul_le_mul hcard (Nat.pow_le_pow_right hq (by omega))
  have hdig : Multiset.card m ≤ carryDeg F M := by
    have h1 := card_digitsMs_le (F := F) W₁
    have h2 := card_digitsMs_le (F := F) W₂
    have hq : 1 < q F := Fintype.one_lt_card
    have l1 : Nat.log (q F) W₁ ≤ Nat.log (q F) M := Nat.log_mono_right (by omega)
    have l2 : Nat.log (q F) W₂ ≤ Nat.log (q F) M := Nat.log_mono_right (by omega)
    rw [Multiset.card_add]
    unfold carryDeg
    have : (q F - 1) * (Nat.log (q F) W₁ + 1) ≤ (q F - 1) * (Nat.log (q F) M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have : (q F - 1) * (Nat.log (q F) W₂ + 1) ≤ (q F - 1) * (Nat.log (q F) M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  refine ⟨U, V, hV, hUd.trans hdig, hVd.trans hbound, hUc.mono hbound, fun r => ?_⟩
  have := hrel r
  rw [hδ'] at this
  simpa [Kcan, kerProd, m, Multiset.map_add, Multiset.prod_add] using this

theorem carryDeg_mono {M M' : ℕ} (h : M ≤ M') : carryDeg F M ≤ carryDeg F M' := by
  unfold carryDeg
  have hq : 1 < q F := Fintype.one_lt_card
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right h) 1)

theorem carryBound_mono (n : ℕ) {M M' : ℕ} (h : M ≤ M') : carryBound F n M ≤ carryBound F n M' := by
  unfold carryBound
  have hq : 1 ≤ q F := Fintype.card_pos
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right hq (by omega))

/-! ### Twisted fractions -/

/-- `v r = Φ(θ^{q^r}) / b` for an `r`-independent `Φ ∈ A[U]` of `U`-degree `≤ T` and a
nonzero `b ∈ A`, all of `θ`-degree `≤ H`. -/
def TwFrac (T H : ℕ) (v : ℕ → KInf F) : Prop :=
  ∃ (Φ : Polynomial (A F)) (b : A F), b ≠ 0 ∧ b.natDegree ≤ H ∧ Φ.natDegree ≤ T ∧
    CoeffDegLE H Φ ∧ ∀ r, v r = polynomialMap (twEval r Φ) / polynomialMap b

omit [Fintype F] in
theorem polynomialMap_ne_zero {b : A F} (hb : b ≠ 0) : polynomialMap (F := F) b ≠ 0 :=
  (map_ne_zero_iff _ polynomialMap_injective).mpr hb

theorem TwFrac.mono {T T' H H' : ℕ} {v : ℕ → KInf F} (h : TwFrac T H v) (hT : T ≤ T')
    (hH : H ≤ H') : TwFrac T' H' v := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := h
  exact ⟨Φ, b, hb, hbd.trans hH, hΦd.trans hT, hΦc.mono hH, hv⟩

theorem TwFrac.zero (T H : ℕ) : TwFrac (F := F) T H (fun _ => 0) :=
  ⟨0, 1, one_ne_zero, by simp, by simp, CoeffDegLE.zero H, fun _ => by simp [twEval]⟩

theorem TwFrac.ofPoly {T H : ℕ} {Φ : Polynomial (A F)} (hT : Φ.natDegree ≤ T)
    (hH : CoeffDegLE H Φ) : TwFrac T H (fun r => polynomialMap (twEval r Φ)) :=
  ⟨Φ, 1, one_ne_zero, by simp, hT, hH, fun _ => by simp⟩

theorem TwFrac.ofFrac {T H : ℕ} {Φ : Polynomial (A F)} {b : A F} (hb : b ≠ 0)
    (hbd : b.natDegree ≤ H) (hT : Φ.natDegree ≤ T) (hH : CoeffDegLE H Φ) :
    TwFrac T H (fun r => polynomialMap (twEval r Φ) / polynomialMap b) :=
  ⟨Φ, b, hb, hbd, hT, hH, fun _ => rfl⟩

theorem TwFrac.add {T₁ T₂ H₁ H₂ : ℕ} {v w : ℕ → KInf F} (hv : TwFrac T₁ H₁ v)
    (hw : TwFrac T₂ H₂ w) : TwFrac (max T₁ T₂) (H₁ + H₂) (fun r => v r + w r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := hv
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := hw
  refine ⟨C c * Φ + C b * Ψ, b * c, mul_ne_zero hb hc, (natDegree_mul_le).trans (by omega),
    (natDegree_add_le _ _).trans (max_le_max ((natDegree_C_mul_le _ _).trans hΦd)
      ((natDegree_C_mul_le _ _).trans hΨd)), ?_, fun r => ?_⟩
  · exact ((hΦc.smul hcd).mono (by omega)).add ((hΨc.smul hbd).mono (by omega))
  · have hb' := polynomialMap_ne_zero hb
    have hc' := polynomialMap_ne_zero hc
    show v r + w r = _
    rw [hv, hw, twEval_add, twEval_mul, twEval_mul, twEval_C, twEval_C]
    simp only [map_add, map_mul]
    field_simp

theorem TwFrac.mul {T₁ T₂ H₁ H₂ : ℕ} {v w : ℕ → KInf F} (hv : TwFrac T₁ H₁ v)
    (hw : TwFrac T₂ H₂ w) : TwFrac (T₁ + T₂) (H₁ + H₂) (fun r => v r * w r) := by
  obtain ⟨Φ, b, hb, hbd, hΦd, hΦc, hv⟩ := hv
  obtain ⟨Ψ, c, hc, hcd, hΨd, hΨc, hw⟩ := hw
  refine ⟨Φ * Ψ, b * c, mul_ne_zero hb hc, (natDegree_mul_le).trans (by omega),
    (natDegree_mul_le).trans (by omega), hΦc.mul hΨc, fun r => ?_⟩
  show v r * w r = _
  rw [hv, hw, twEval_mul]
  simp only [map_mul]
  rw [div_mul_div_comm]

theorem TwFrac.sum {ι : Type*} (s : Finset ι) {T H : ℕ} {v : ι → ℕ → KInf F}
    (hv : ∀ i ∈ s, TwFrac T H (v i)) :
    TwFrac T (s.card * H) (fun r => ∑ i ∈ s, v i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TwFrac.zero (F := F) T 0
  | insert a s ha ih =>
    have h := (hv a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    exact h.mono (by simp) (by ring_nf; omega)

/-! ### Kernel-twisted families of polynomials in `S` -/

/-- `Q_r = Q̃(θ^{q^r})`, the column multiplier clearing the kernel denominators. -/
def Qtw (Qt : Polynomial (A F)) (r : ℕ) : KInf F := polynomialMap (twEval r Qt)

/-- A family `r ↦ f r` of polynomials in `S` is *kernel-twisted* (multiplier exponent `ℓ`,
`U`-degree `T`, height `H`, `S`-degree `M`, columns `r ≤ d`) if every coefficient of `S^W`,
times `Q_r^ℓ`, is the canonical kernel `K_{W,r}(n)` times a twisted fraction. -/
def IsKT (n d ℓ T H M : ℕ) (Qt : Polynomial (A F)) (f : ℕ → Polynomial (KInf F)) : Prop :=
  (∀ r ≤ d, ∀ W, M < W → (f r).coeff W = 0) ∧
  ∃ v : ℕ → ℕ → KInf F, ∀ W ≤ M, TwFrac T H (v W) ∧
    ∀ r ≤ d, Qtw Qt r ^ ℓ * (f r).coeff W = polynomialMap (Kcan r n W) * v W r

variable {n d : ℕ} {Qt : Polynomial (A F)}

theorem IsKT.mono {ℓ T H M T' H' M' : ℕ} {f : ℕ → Polynomial (KInf F)}
    (h : IsKT n d ℓ T H M Qt f) (hT : T ≤ T') (hH : H ≤ H') (hM : M ≤ M') :
    IsKT n d ℓ T' H' M' Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨fun r hr W hW => hz r hr W (by omega), fun W r => if W ≤ M then v W r else 0,
    fun W _ => ?_⟩
  by_cases hWM : W ≤ M
  · simp only [hWM, ↓reduceIte]
    exact ⟨(hv W hWM).1.mono hT hH, (hv W hWM).2⟩
  · simp only [hWM, ↓reduceIte]
    refine ⟨TwFrac.zero _ _, fun r hr => ?_⟩
    rw [hz r hr W (by omega), mul_zero, mul_zero]

/-- Raising the multiplier exponent by one multiplies by `Q̃(θ^{q^r})`. -/
theorem IsKT.succ {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (KInf F)}
    (h : IsKT n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) :
    IsKT n d (ℓ + 1) (T + TQ) (H + HQ) M Qt f := by
  obtain ⟨hz, v, hv⟩ := h
  refine ⟨hz, fun W r => v W r * Qtw Qt r, fun W hW => ⟨(hv W hW).1.mul (TwFrac.ofPoly hQd hQc),
    fun r hr => ?_⟩⟩
  rw [pow_succ, mul_comm (Qtw Qt r ^ ℓ), mul_assoc, (hv W hW).2 r hr]
  ring

theorem IsKT.add_ell {ℓ T H M TQ HQ : ℕ} {f : ℕ → Polynomial (KInf F)}
    (h : IsKT n d ℓ T H M Qt f) (hQd : Qt.natDegree ≤ TQ) (hQc : CoeffDegLE HQ Qt) (k : ℕ) :
    IsKT n d (ℓ + k) (T + k * TQ) (H + k * HQ) M Qt f := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := ih.succ hQd hQc
    rw [show T + (k + 1) * TQ = T + k * TQ + TQ by ring,
      show H + (k + 1) * HQ = H + k * HQ + HQ by ring]
    exact this

/-- Constants: `f r = Φ₀(θ^{q^r})`, a twisted constant in `S`. -/
theorem IsKT.const {T H : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T)
    (hH : CoeffDegLE H Φ₀) :
    IsKT n d 0 T H 0 Qt (fun r => Polynomial.C (polynomialMap (twEval r Φ₀))) := by
  refine ⟨fun r _ W hW => by simp [coeff_C, show W ≠ 0 by omega], fun _ r => polynomialMap (twEval r Φ₀),
    fun W hW => ⟨TwFrac.ofPoly hT hH, fun r _ => ?_⟩⟩
  obtain rfl : W = 0 := by omega
  simp

theorem IsKT.add {ℓ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (KInf F)}
    (hf : IsKT n d ℓ T₁ H₁ M₁ Qt f) (hg : IsKT n d ℓ T₂ H₂ M₂ Qt g) :
    IsKT n d ℓ (max T₁ T₂) (H₁ + H₂) (max M₁ M₂) Qt (fun r => f r + g r) := by
  have hf' := hf.mono (le_refl T₁) (le_refl H₁) (le_max_left M₁ M₂)
  have hg' := hg.mono (le_refl T₂) (le_refl H₂) (le_max_right M₁ M₂)
  obtain ⟨hzf, v, hv⟩ := hf'
  obtain ⟨hzg, w, hw⟩ := hg'
  refine ⟨fun r hr W hW => by rw [coeff_add, hzf r hr W hW, hzg r hr W hW, add_zero],
    fun W r => v W r + w W r, fun W hW => ⟨(hv W hW).1.add (hw W hW).1, fun r hr => ?_⟩⟩
  rw [coeff_add, mul_add, (hv W hW).2 r hr, (hw W hW).2 r hr, mul_add]

theorem IsKT.sum {ι : Type*} (s : Finset ι) {ℓ T H M : ℕ} {f : ι → ℕ → Polynomial (KInf F)}
    (hf : ∀ i ∈ s, IsKT n d ℓ T H M Qt (f i)) :
    IsKT n d ℓ T (s.card * H) M Qt (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun r _ W _ => by simp, fun _ _ => 0, fun W _ => ⟨TwFrac.zero _ _, fun r _ => ?_⟩⟩
    simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, max_self] at h ⊢
    exact h.mono le_rfl (by ring_nf; omega) le_rfl

/-- Products: the canonical kernels of the two factors are carried into the canonical
kernel of the total weight. -/
theorem IsKT.mul {ℓ₁ ℓ₂ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (KInf F)}
    (hf : IsKT n d ℓ₁ T₁ H₁ M₁ Qt f) (hg : IsKT n d ℓ₂ T₂ H₂ M₂ Qt g) :
    IsKT n d (ℓ₁ + ℓ₂) (T₁ + T₂ + (M₁ + M₂))
      ((M₁ + M₂ + 1) * (H₁ + H₂ + carryBound F n (M₁ + M₂))) (M₁ + M₂) Qt
      (fun r => f r * g r) := by
  classical
  obtain ⟨hzf, v, hv⟩ := hf
  obtain ⟨hzg, w, hw⟩ := hg
  have hcarry := fun W₁ W₂ => exists_Kcan_mul (F := F) n W₁ W₂ (W₁ + W₂) le_rfl
  choose U V hV hUd hVd hUc hrel using hcarry
  set M := M₁ + M₂
  -- the pairs that can contribute to the coefficient of `S^W`
  let S (W : ℕ) := (Finset.HasAntidiagonal.antidiagonal W).filter fun x => x.1 ≤ M₁ ∧ x.2 ≤ M₂
  have hcoeff (r : ℕ) (hr : r ≤ d) (W : ℕ) :
      (f r * g r).coeff W = ∑ x ∈ S W, (f r).coeff x.1 * (g r).coeff x.2 := by
    rw [coeff_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · rfl
    · rcases not_and_or.mp hx with h | h
      · rw [hzf r hr _ (by omega), zero_mul]
      · rw [hzg r hr _ (by omega), mul_zero]
  refine ⟨fun r hr W hW => ?_, fun W r => ∑ x ∈ S W, v x.1 r * w x.2 r *
    (polynomialMap (twEval r (U x.1 x.2)) / polynomialMap (V x.1 x.2)), fun W hW => ⟨?_, ?_⟩⟩
  · rw [hcoeff r hr W]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    omega
  · have hcard : (S W).card ≤ M + 1 :=
      (Finset.card_filter_le _ _).trans (by simp; omega)
    have hterm : ∀ x ∈ S W, TwFrac (T₁ + T₂ + M) (H₁ + H₂ + carryBound F n M)
        (fun r => v x.1 r * w x.2 r *
          (polynomialMap (twEval r (U x.1 x.2)) / polynomialMap (V x.1 x.2))) := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hcb : carryBound F n (x.1 + x.2) ≤ carryBound F n M := carryBound_mono n (by omega)
      exact ((hv x.1 hx.2.1).1.mul (hw x.2 hx.2.2).1).mul
        (TwFrac.ofFrac (hV _ _) ((hVd _ _).trans hcb) ((hUd _ _).trans (by omega))
          ((hUc _ _).mono hcb))
    exact (TwFrac.sum (S W) hterm).mono le_rfl (Nat.mul_le_mul_right _ hcard)
  · intro r hr
    rw [hcoeff r hr W, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := (hv x.1 hx.2.1).2 r hr
    have h2 := (hw x.2 hx.2.2).2 r hr
    have hV' := polynomialMap_ne_zero (hV x.1 x.2)
    have hK : polynomialMap (Kcan r n x.1) * polynomialMap (Kcan r n x.2) =
        polynomialMap (Kcan r n W) * (polynomialMap (twEval r (U x.1 x.2)) /
          polynomialMap (V x.1 x.2)) := by
      rw [← hx.1, mul_div_assoc', eq_div_iff hV', ← map_mul, ← map_mul, ← map_mul,
        mul_comm _ (V x.1 x.2), hrel]
    calc Qtw Qt r ^ (ℓ₁ + ℓ₂) * ((f r).coeff x.1 * (g r).coeff x.2)
        = (Qtw Qt r ^ ℓ₁ * (f r).coeff x.1) * (Qtw Qt r ^ ℓ₂ * (g r).coeff x.2) := by ring
      _ = polynomialMap (Kcan r n x.1) * polynomialMap (Kcan r n x.2) * (v x.1 r * w x.2 r) := by
        rw [h1, h2]; ring
      _ = _ := by rw [hK]; ring

/-- Products with the sharp carrying degree: the canonical kernels of the two factors are carried into the canonical
kernel of the total weight. -/
theorem IsKT.mul' {ℓ₁ ℓ₂ T₁ T₂ H₁ H₂ M₁ M₂ : ℕ} {f g : ℕ → Polynomial (KInf F)}
    (hf : IsKT n d ℓ₁ T₁ H₁ M₁ Qt f) (hg : IsKT n d ℓ₂ T₂ H₂ M₂ Qt g) {Mx : ℕ}
    (hMx : M₁ + M₂ ≤ Mx) :
    IsKT n d (ℓ₁ + ℓ₂) (T₁ + T₂ + carryDeg F Mx)
      ((M₁ + M₂ + 1) * (H₁ + H₂ + carryBound F n (M₁ + M₂))) (M₁ + M₂) Qt
      (fun r => f r * g r) := by
  classical
  obtain ⟨hzf, v, hv⟩ := hf
  obtain ⟨hzg, w, hw⟩ := hg
  have hcarry := fun W₁ W₂ => exists_Kcan_mul' (F := F) n W₁ W₂ (W₁ + W₂) le_rfl
  choose U V hV hUd hVd hUc hrel using hcarry
  set M := M₁ + M₂
  -- the pairs that can contribute to the coefficient of `S^W`
  let S (W : ℕ) := (Finset.HasAntidiagonal.antidiagonal W).filter fun x => x.1 ≤ M₁ ∧ x.2 ≤ M₂
  have hcoeff (r : ℕ) (hr : r ≤ d) (W : ℕ) :
      (f r * g r).coeff W = ∑ x ∈ S W, (f r).coeff x.1 * (g r).coeff x.2 := by
    rw [coeff_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · rfl
    · rcases not_and_or.mp hx with h | h
      · rw [hzf r hr _ (by omega), zero_mul]
      · rw [hzg r hr _ (by omega), mul_zero]
  refine ⟨fun r hr W hW => ?_, fun W r => ∑ x ∈ S W, v x.1 r * w x.2 r *
    (polynomialMap (twEval r (U x.1 x.2)) / polynomialMap (V x.1 x.2)), fun W hW => ⟨?_, ?_⟩⟩
  · rw [hcoeff r hr W]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    omega
  · have hcard : (S W).card ≤ M + 1 :=
      (Finset.card_filter_le _ _).trans (by simp; omega)
    have hterm : ∀ x ∈ S W, TwFrac (T₁ + T₂ + carryDeg F Mx) (H₁ + H₂ + carryBound F n M)
        (fun r => v x.1 r * w x.2 r *
          (polynomialMap (twEval r (U x.1 x.2)) / polynomialMap (V x.1 x.2))) := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hcb : carryBound F n (x.1 + x.2) ≤ carryBound F n M := carryBound_mono n (by omega)
      exact ((hv x.1 hx.2.1).1.mul (hw x.2 hx.2.2).1).mul
        (TwFrac.ofFrac (hV _ _) ((hVd _ _).trans hcb)
          ((hUd _ _).trans (carryDeg_mono (by omega))) ((hUc _ _).mono hcb))
    exact (TwFrac.sum (S W) hterm).mono le_rfl (Nat.mul_le_mul_right _ hcard)
  · intro r hr
    rw [hcoeff r hr W, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := (hv x.1 hx.2.1).2 r hr
    have h2 := (hw x.2 hx.2.2).2 r hr
    have hV' := polynomialMap_ne_zero (hV x.1 x.2)
    have hK : polynomialMap (Kcan r n x.1) * polynomialMap (Kcan r n x.2) =
        polynomialMap (Kcan r n W) * (polynomialMap (twEval r (U x.1 x.2)) /
          polynomialMap (V x.1 x.2)) := by
      rw [← hx.1, mul_div_assoc', eq_div_iff hV', ← map_mul, ← map_mul, ← map_mul,
        mul_comm _ (V x.1 x.2), hrel]
    calc Qtw Qt r ^ (ℓ₁ + ℓ₂) * ((f r).coeff x.1 * (g r).coeff x.2)
        = (Qtw Qt r ^ ℓ₁ * (f r).coeff x.1) * (Qtw Qt r ^ ℓ₂ * (g r).coeff x.2) := by ring
      _ = polynomialMap (Kcan r n x.1) * polynomialMap (Kcan r n x.2) * (v x.1 r * w x.2 r) := by
        rw [h1, h2]; ring
      _ = _ := by rw [hK]; ring

/-! ### Uniformity in the truncation index `n` -/

omit [Fintype F] in
theorem CoeffDegLE.sum {ι : Type*} (s : Finset ι) {H : ℕ} {Φ : ι → Polynomial (A F)}
    (h : ∀ i ∈ s, CoeffDegLE H (Φ i)) : CoeffDegLE H (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffDegLE.zero (F := F) H
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype F] in
theorem CoeffDegLE.prod {ι : Type*} (s : Finset ι) {H : ι → ℕ} {Φ : ι → Polynomial (A F)}
    (h : ∀ i ∈ s, CoeffDegLE (H i) (Φ i)) : CoeffDegLE (∑ i ∈ s, H i) (∏ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffDegLE.C (F := F) (H := 0) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A family of families, kernel-twisted for every `n ≥ n₀` with `U`-degree and height
`c · q^n` uniform in `n`. -/
def UKT (n₀ d : ℕ) (Qt : ℕ → Polynomial (A F)) (ℓ M : ℕ)
    (f : ℕ → ℕ → Polynomial (KInf F)) : Prop :=
  ∃ T c, ∀ n ≥ n₀, IsKT n d ℓ T (c * q F ^ n) M (Qt n) (f n)

variable {n₀ : ℕ} {Qs : ℕ → Polynomial (A F)}

theorem UKT.monoM {ℓ M M' : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)} (h : UKT n₀ d Qs ℓ M f)
    (hM : M ≤ M') : UKT n₀ d Qs ℓ M' f := by
  obtain ⟨T, c, h⟩ := h
  exact ⟨T, c, fun n hn => (h n hn).mono le_rfl le_rfl hM⟩

theorem UKT.add {ℓ M₁ M₂ : ℕ} {f g : ℕ → ℕ → Polynomial (KInf F)} (hf : UKT n₀ d Qs ℓ M₁ f)
    (hg : UKT n₀ d Qs ℓ M₂ g) : UKT n₀ d Qs ℓ (max M₁ M₂) (fun n r => f n r + g n r) := by
  obtain ⟨T₁, c₁, hf⟩ := hf
  obtain ⟨T₂, c₂, hg⟩ := hg
  exact ⟨max T₁ T₂, c₁ + c₂, fun n hn => ((hf n hn).add (hg n hn)).mono le_rfl
    (by rw [add_mul]) le_rfl⟩

theorem UKT.mul {ℓ₁ ℓ₂ M₁ M₂ : ℕ} {f g : ℕ → ℕ → Polynomial (KInf F)}
    (hf : UKT n₀ d Qs ℓ₁ M₁ f) (hg : UKT n₀ d Qs ℓ₂ M₂ g) :
    UKT n₀ d Qs (ℓ₁ + ℓ₂) (M₁ + M₂) (fun n r => f n r * g n r) := by
  obtain ⟨T₁, c₁, hf⟩ := hf
  obtain ⟨T₂, c₂, hg⟩ := hg
  refine ⟨T₁ + T₂ + (M₁ + M₂),
    (M₁ + M₂ + 1) * (c₁ + c₂ + (M₁ + M₂) * q F ^ (2 * (M₁ + M₂) + 1)), fun n hn => ?_⟩
  refine ((hf n hn).mul (hg n hn)).mono le_rfl (le_of_eq ?_) le_rfl
  unfold carryBound
  rw [show n + 2 * (M₁ + M₂) + 1 = (2 * (M₁ + M₂) + 1) + n by ring, pow_add]
  ring

theorem UKT.sum {ι : Type*} (s : Finset ι) {ℓ M : ℕ} {f : ι → ℕ → ℕ → Polynomial (KInf F)}
    (hf : ∀ i ∈ s, UKT n₀ d Qs ℓ M (f i)) :
    UKT n₀ d Qs ℓ M (fun n r => ∑ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun n _ => ?_⟩
    simpa using IsKT.sum (n := n) (d := d) (Qt := Qs n) (ℓ := ℓ) (T := 0) (H := 0) (M := M)
      (∅ : Finset ι) (f := fun _ _ => 0) (by simp)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha, max_self] at h ⊢
    exact h

theorem UKT.raise {ℓ ℓ' M TQ cQ : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)}
    (h : UKT n₀ d Qs ℓ M f) (hℓ : ℓ ≤ ℓ') (hQd : ∀ n, (Qs n).natDegree ≤ TQ)
    (hQc : ∀ n, CoeffDegLE (cQ * q F ^ n) (Qs n)) : UKT n₀ d Qs ℓ' M f := by
  obtain ⟨T, c, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  refine ⟨T + k * TQ, c + k * cQ, fun n hn => ?_⟩
  refine ((h n hn).add_ell (hQd n) (hQc n) k).mono le_rfl (le_of_eq ?_) le_rfl
  ring

theorem UKT.const {H₀ T₀ : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T₀)
    (hH : CoeffDegLE H₀ Φ₀) :
    UKT n₀ d Qs 0 0 (fun _ r => Polynomial.C (polynomialMap (twEval r Φ₀))) := by
  refine ⟨T₀, H₀, fun n _ => (IsKT.const hT hH).mono le_rfl ?_ le_rfl⟩
  have : 1 ≤ q F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  nlinarith

theorem UKT.one : UKT n₀ d Qs 0 0 (fun _ _ => (1 : Polynomial (KInf F))) := by
  have h := UKT.const (n₀ := n₀) (d := d) (Qs := Qs) (T₀ := 0) (H₀ := 0) (Φ₀ := 1)
    (by simp) (CoeffDegLE.C (by simp))
  simpa [twEval] using h

theorem UKT.pow {ℓ M : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)} (h : UKT n₀ d Qs ℓ M f) (k : ℕ) :
    UKT n₀ d Qs (k * ℓ) (k * M) (fun n r => f n r ^ k) := by
  induction k with
  | zero => simpa using UKT.one (n₀ := n₀) (d := d) (Qs := Qs)
  | succ k ih =>
    have := ih.mul h
    simp only [← pow_succ] at this
    rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, show (k + 1) * M = k * M + M by ring]
    exact this

theorem UKT.prod {ι : Type*} (s : Finset ι) {ℓ M : ι → ℕ} {f : ι → ℕ → ℕ → Polynomial (KInf F)}
    (hf : ∀ i ∈ s, UKT n₀ d Qs (ℓ i) (M i) (f i)) :
    UKT n₀ d Qs (∑ i ∈ s, ℓ i) (∑ i ∈ s, M i) (fun n r => ∏ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UKT.one (n₀ := n₀) (d := d) (Qs := Qs)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.sum_insert ha] at h ⊢
    exact h

/-! ### The `U`-model of a kernel polynomial -/

/-- Over `F = F_q`, the `q^r`-th power of `P ∈ F[θ]` is `P(θ^{q^r})`. -/
theorem pow_q_pow_eq_eval (r : ℕ) (P : A F) :
    P ^ (q F ^ r) = (P.map (algebraMap F (A F))).eval (X ^ (q F ^ r)) := by
  have hexp : ∀ m, (P.map (algebraMap F (A F))).eval (X ^ m) = expand F m P := by
    intro m
    rw [eval_map, coe_expand, Polynomial.algebraMap_eq]
  rw [hexp]
  induction r with
  | zero => simp
  | succ r ih =>
    have hc : expand F (q F) P = P ^ q F := FiniteField.Polynomial.expand_card P
    rw [pow_succ, expand_mul, hc, map_pow, ← ih, ← pow_mul]

/-- `N(U, T_h) ∈ A[U]`: the kernel polynomial `N ∈ F[θ][T]` with `θ` renamed `U` and
`T = T_h`. Its value at `U = θ^{q^r}` is `N^{(r)}(T_h)`. -/
def umodel (N : Polynomial (A F)) (h : ℕ) : Polynomial (A F) :=
  N.eval₂ (Polynomial.mapRingHom (algebraMap F (A F))) (Polynomial.C (Tpow F h))

theorem twEval_umodel (r h : ℕ) (N : Polynomial (A F)) :
    twEval r (umodel N h) = (twist r N).eval (Tpow F h) := by
  rw [twist, eval_map]
  change (Polynomial.evalRingHom (X ^ (q F ^ r))) (N.eval₂ _ _) = _
  rw [hom_eval₂, coe_evalRingHom, eval_C]
  congr 1
  refine RingHom.ext fun P => ?_
  show (P.map (algebraMap F (A F))).eval (X ^ (q F ^ r)) = polyFrobenius r P
  rw [polyFrobenius_apply]
  exact (pow_q_pow_eq_eval r P).symm

theorem natDegree_umodel_le (N : Polynomial (A F)) (h : ℕ) :
    (umodel N h).natDegree ≤ coeffBound N := by
  rw [umodel, eval₂_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro l _
  refine (natDegree_mul_le).trans ?_
  rw [← C_pow, natDegree_C, add_zero, coe_mapRingHom,
    natDegree_map_eq_of_injective (algebraMap F (A F)).injective]
  exact coeff_natDegree_le_coeffBound N l

theorem coeffDegLE_umodel (N : Polynomial (A F)) (h : ℕ) :
    CoeffDegLE (N.natDegree * q F ^ h) (umodel N h) := by
  rw [umodel, eval₂_eq_sum_range]
  apply CoeffDegLE.sum
  intro l hl
  have hl' : l ≤ N.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h1 : CoeffDegLE 0 ((Polynomial.mapRingHom (algebraMap F (A F))) (N.coeff l)) := by
    intro i
    simp [coeff_map]
  have h2 : CoeffDegLE (N.natDegree * q F ^ h) (Polynomial.C (Tpow F h) ^ l) := by
    rw [← C_pow]
    apply CoeffDegLE.C
    rw [Tpow, ← pow_mul, natDegree_X_pow]
    nlinarith [Nat.mul_le_mul_right (q F ^ h) hl']
  simpa using h1.mul h2

theorem natDegree_Kat_le {r h : ℕ} (hrh : r ≤ h) : (Kat (F := F) r h).natDegree ≤ r * q F ^ h := by
  have hq : 1 ≤ q F := Fintype.card_pos
  rw [Kat, eval_K, Kr_eval_eq]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ Finset.range r, (Tpow F h - X ^ (q F ^ i)).natDegree
      ≤ ∑ _i ∈ Finset.range r, q F ^ h := by
        apply Finset.sum_le_sum
        intro i hi
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Tpow, natDegree_X_pow]
        · rw [natDegree_X_pow]
          exact Nat.pow_le_pow_right hq (by have := Finset.mem_range.mp hi; omega)
    _ = r * q F ^ h := by simp

theorem Kat_ne_zero {r h : ℕ} (hrh : r ≤ h) : Kat (F := F) r h ≠ 0 := by
  have hq : 1 < q F := Fintype.one_lt_card
  rw [Kat, eval_K, Kr_eval_eq, Finset.prod_ne_zero_iff]
  intro i hi hz
  have hi' : i < h := (Finset.mem_range.mp hi).trans_le hrh
  have := congrArg natDegree (sub_eq_zero.mp hz)
  rw [Tpow, natDegree_X_pow, natDegree_X_pow] at this
  exact absurd this (Nat.pow_lt_pow_right hq hi').ne'

omit [Fintype F] in
private theorem clear_denominator_aux {K : Type*} [Field K] (Qj P K' Nn Kj : K) (hQ : Qj ≠ 0) :
    Qj * P * (K' * Nn / (Qj * Kj)) = K' * (Nn * P / Kj) := by
  by_cases hK : Kj = 0
  · simp [hK]
  · field_simp

/-! ### The early-error polynomials -/

/-- The coefficient of `S^{q^j}` in the early-error polynomial, [P, (3.6)] with `α = 1`:
`K_r(T_{n+j}) N^{(r)}(T_{n+j}) / (Q^{(r)}(T_{n+j}) K_j(T_{n+j}))`. -/
def errCoef (N Q : Polynomial (A F)) (n r j : ℕ) : KInf F :=
  polynomialMap (Kat r (n + j)) * polynomialMap ((twist r N).eval (Tpow F (n + j))) /
    (polynomialMap ((twist r Q).eval (Tpow F (n + j))) * polynomialMap (Kat j (n + j)))

/-- The early-error polynomial `E_{r,n}(S) = ∑_{1 ≤ j ≤ g} c_{r,j} S^{q^j}`, [P, (3.6)]. -/
def errPoly (N Q : Polynomial (A F)) (n g r : ℕ) : Polynomial (KInf F) :=
  ∑ j ∈ Finset.Icc 1 g, Polynomial.C (errCoef N Q n r j) * X ^ (q F ^ j)

/-- `Q̃ = ∏_{1 ≤ j ≤ g} Q(U, T_{n+j})`; its value at `θ^{q^r}` is `∏_j Q^{(r)}(T_{n+j})`. -/
def Qtot (Q : Polynomial (A F)) (n g : ℕ) : Polynomial (A F) :=
  ∏ j ∈ Finset.Icc 1 g, umodel Q (n + j)

theorem Qtw_Qtot (Q : Polynomial (A F)) (n g r : ℕ) :
    Qtw (Qtot Q n g) r =
      ∏ j ∈ Finset.Icc 1 g, polynomialMap ((twist r Q).eval (Tpow F (n + j))) := by
  rw [Qtw, Qtot, twEval, eval_prod, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [← twEval, twEval_umodel]

/-- [P, (3.7)]: at `S = 1/D_n` the early-error polynomial is the sum of the first `g`
aligned error terms. -/
theorem errPoly_eval (N Q : Polynomial (A F)) (n g r : ℕ) :
    (errPoly N Q n g r).eval (polynomialMap (D (Fq := F) n))⁻¹ =
      ∑ j ∈ Finset.Icc 1 g, alignedKernelTerm N Q r (n + j) := by
  rw [errPoly, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hD := D_factorial_identity (Fq := F) (n + j) j (by omega)
  rw [Nat.add_sub_cancel] at hD
  rw [eval_mul, eval_C, eval_pow, eval_X, errCoef, alignedKernelTerm, hD, map_mul, map_pow,
    ← eval_K, ← Kat]
  simp only [Kat]
  ring

/-- The early-error polynomials are kernel-twisted with multiplier exponent `1`. -/
theorem isKT_errPoly (N Q : Polynomial (A F)) (n g d : ℕ)
    (hQ0 : ∀ r ≤ d, ∀ j ∈ Finset.Icc 1 g, (twist r Q).eval (Tpow F (n + j)) ≠ 0) :
    IsKT n d 1 (coeffBound N + g * coeffBound Q)
      (g * ((g + N.natDegree + g * Q.natDegree) * q F ^ (n + g))) (q F ^ g) (Qtot Q n g)
      (errPoly N Q n g) := by
  classical
  have hq : 1 < q F := Fintype.one_lt_card
  have hcoeff (r W : ℕ) : (errPoly N Q n g r).coeff W =
      ∑ j ∈ Finset.Icc 1 g, if W = q F ^ j then errCoef N Q n r j else 0 := by
    rw [errPoly, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul_X_pow]
  let Φ (j : ℕ) : Polynomial (A F) :=
    umodel N (n + j) * ∏ j' ∈ (Finset.Icc 1 g).erase j, umodel Q (n + j')
  refine ⟨fun r _ W hW => ?_, fun W r => ∑ j ∈ Finset.Icc 1 g,
    if W = q F ^ j then polynomialMap (twEval r (Φ j)) / polynomialMap (Kat j (n + j)) else 0,
    fun W _ => ⟨?_, fun r hr => ?_⟩⟩
  · rw [hcoeff]
    apply Finset.sum_eq_zero
    intro j hj
    have : q F ^ j ≤ q F ^ g := Nat.pow_le_pow_right (by omega) (Finset.mem_Icc.mp hj).2
    simp only [show ¬ (W = q F ^ j) by omega, ↓reduceIte]
  · rw [show g * ((g + N.natDegree + g * Q.natDegree) * q F ^ (n + g)) =
      (Finset.Icc 1 g).card * ((g + N.natDegree + g * Q.natDegree) * q F ^ (n + g)) by simp]
    apply TwFrac.sum
    intro j hj
    obtain ⟨hj1, hjg⟩ := Finset.mem_Icc.mp hj
    split_ifs
    · have hpow : q F ^ (n + j) ≤ q F ^ (n + g) := Nat.pow_le_pow_right (by omega) (by omega)
      have hcard : ((Finset.Icc 1 g).erase j).card ≤ g := by
        rw [Finset.card_erase_of_mem hj]; simp
      apply TwFrac.ofFrac (Kat_ne_zero (by omega))
      · refine (natDegree_Kat_le (by omega)).trans ?_
        calc j * q F ^ (n + j) ≤ g * q F ^ (n + g) := Nat.mul_le_mul hjg hpow
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · refine (natDegree_mul_le).trans ?_
        refine Nat.add_le_add (natDegree_umodel_le N _) ((natDegree_prod_le _ _).trans ?_)
        calc ∑ j' ∈ (Finset.Icc 1 g).erase j, (umodel Q (n + j')).natDegree
            ≤ ∑ _j' ∈ (Finset.Icc 1 g).erase j, coeffBound Q :=
              Finset.sum_le_sum fun j' _ => natDegree_umodel_le Q _
          _ ≤ g * coeffBound Q := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ hcard
      · have h1 := coeffDegLE_umodel (F := F) N (n + j)
        have h2 := CoeffDegLE.prod (F := F) ((Finset.Icc 1 g).erase j)
          (fun j' _ => coeffDegLE_umodel (F := F) Q (n + j'))
        refine (h1.mul h2).mono ?_
        have hsum : ∑ j' ∈ (Finset.Icc 1 g).erase j, Q.natDegree * q F ^ (n + j') ≤
            g * (Q.natDegree * q F ^ (n + g)) := by
          calc ∑ j' ∈ (Finset.Icc 1 g).erase j, Q.natDegree * q F ^ (n + j')
              ≤ ∑ _j' ∈ (Finset.Icc 1 g).erase j, Q.natDegree * q F ^ (n + g) := by
                apply Finset.sum_le_sum
                intro j' hj'
                have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj')).2
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
            _ ≤ g * (Q.natDegree * q F ^ (n + g)) := by
                rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ hcard
        have e1 : N.natDegree * q F ^ (n + j) ≤ N.natDegree * q F ^ (n + g) :=
          Nat.mul_le_mul_left _ hpow
        calc N.natDegree * q F ^ (n + j) +
              ∑ j' ∈ (Finset.Icc 1 g).erase j, Q.natDegree * q F ^ (n + j')
            ≤ N.natDegree * q F ^ (n + g) + g * (Q.natDegree * q F ^ (n + g)) :=
              Nat.add_le_add e1 hsum
          _ ≤ _ := by
              rw [show (g + N.natDegree + g * Q.natDegree) * q F ^ (n + g) =
                g * q F ^ (n + g) + (N.natDegree * q F ^ (n + g) +
                  g * (Q.natDegree * q F ^ (n + g))) by ring]
              exact Nat.le_add_left _ _
    · exact TwFrac.zero _ _
  · rw [hcoeff, pow_one, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with hW
    · rw [hW, Kcan_pow, Qtw_Qtot, ← Finset.mul_prod_erase _ _ hj]
      have hQj := (map_ne_zero_iff _ polynomialMap_injective).mpr (hQ0 r hr j hj)
      have hΦ : twEval r (Φ j) = (twist r N).eval (Tpow F (n + j)) *
          ∏ j' ∈ (Finset.Icc 1 g).erase j, (twist r Q).eval (Tpow F (n + j')) := by
        simp only [Φ, twEval_mul, twEval_prod, twEval_umodel]
      rw [hΦ, map_mul, map_prod, errCoef]
      exact clear_denominator_aux _ _ _ _ _ hQj
    · simp

/-! ### The expansion, [P, Lemma 3.2] with `α = 1` -/

theorem natDegree_Qtot_le (Q : Polynomial (A F)) (n g : ℕ) :
    (Qtot Q n g).natDegree ≤ g * coeffBound Q := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ Finset.Icc 1 g, (umodel Q (n + j)).natDegree
      ≤ ∑ _j ∈ Finset.Icc 1 g, coeffBound Q := Finset.sum_le_sum fun j _ => natDegree_umodel_le Q _
    _ = g * coeffBound Q := by simp

theorem coeffDegLE_Qtot (Q : Polynomial (A F)) (n g : ℕ) :
    CoeffDegLE (g * Q.natDegree * q F ^ g * q F ^ n) (Qtot Q n g) := by
  have hq : 1 ≤ q F := Fintype.card_pos
  refine (CoeffDegLE.prod (F := F) _ fun j _ => coeffDegLE_umodel (F := F) Q (n + j)).mono ?_
  calc ∑ j ∈ Finset.Icc 1 g, Q.natDegree * q F ^ (n + j)
      ≤ ∑ _j ∈ Finset.Icc 1 g, Q.natDegree * q F ^ (n + g) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by
          have := (Finset.mem_Icc.mp hj).2; omega))
    _ = g * Q.natDegree * q F ^ g * q F ^ n := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
        ring

/-- The early-error polynomials are kernel-twisted uniformly in the truncation index. -/
theorem ukt_errPoly (N Q : Polynomial (A F)) (h₀ g d : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) :
    UKT (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) (fun n => errPoly N Q n g) := by
  refine ⟨coeffBound N + g * coeffBound Q, g * ((g + N.natDegree + g * Q.natDegree) * q F ^ g),
    fun n hn => (isKT_errPoly N Q n g d ?_).mono le_rfl (le_of_eq ?_) le_rfl⟩
  · intro r hr j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have h := eval_twist (F := F) r (n + j - r) Q
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [h]
    exact pow_ne_zero _ (hQ _ (by omega))
  · rw [pow_add]; ring

/-- The coefficientwise `r`-th Frobenius twist of a coefficient `c ∈ A`, as a constant
polynomial in `S`: `c ↦ c^{q^r}`. -/
def twistCoeff (r : ℕ) : A F →+* Polynomial (KInf F) :=
  (Polynomial.C.comp (polynomialMap (F := F)).toRingHom).comp (polyFrobenius (F := F) r).toRingHom

theorem twistCoeff_apply (r : ℕ) (c : A F) :
    twistCoeff r c =
      Polynomial.C (polynomialMap (twEval r (c.map (algebraMap F (A F))))) := by
  simp only [twistCoeff, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [polyFrobenius_apply, pow_q_pow_eq_eval, twEval]

/-- **[P, Lemma 3.2], `α = 1`.** Let `P ∈ A[Y₁, …, Y_t]` have total degree `≤ D`, and let
`E_{i,r,n}(S)` be the early-error polynomials of the kernels `N_i/Q` (cutoff `g`). Then,
for all `n ≥ h₀ + d` and all Frobenius columns `r ≤ d`, every coefficient of `S^W` in the
twisted polynomial `P^{(r)}(E_{1,r,n}(S), …, E_{t,r,n}(S))`, multiplied by
`Q_r^D = ∏_{1 ≤ j ≤ g} Q^{(r)}(T_{n+j})^D`, equals `K_{W,r}(n) · Φ_W(θ^{q^r}) / b_W` with
`Φ_W ∈ A[U]`, `b_W ∈ A` independent of `r`, of `U`-degree bounded independently of `n`,
and of `θ`-degree `O(q^n)`. Coefficients with `W > D q^g` vanish. -/
theorem exists_expansion {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ g d D : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (P : MvPolynomial (Fin t) (A F))
    (hP : P.totalDegree ≤ D) :
    UKT (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (fun n r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (N i) Q n g r) P) := by
  classical
  have hE (i : Fin t) := ukt_errPoly (N i) Q h₀ g d hQ
  have hQd (n : ℕ) := natDegree_Qtot_le Q n g
  have hQc (n : ℕ) := coeffDegLE_Qtot (F := F) Q n g
  have hmon : ∀ s ∈ P.support, UKT (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (fun n r => twistCoeff r (P.coeff s) * ∏ i ∈ s.support, errPoly (N i) Q n g r ^ s i) := by
    intro s hs
    have hc : UKT (h₀ + d) d (fun n => Qtot Q n g) 0 0
        (fun _ r => twistCoeff r (P.coeff s)) := by
      have h := UKT.const (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g)
        (T₀ := (P.coeff s).natDegree) (H₀ := 0)
        (Φ₀ := (P.coeff s).map (algebraMap F (A F)))
        (by rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective])
        (fun i => by simp [coeff_map])
      simpa only [twistCoeff_apply] using h
    have hp := UKT.prod (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g) s.support
      (ℓ := fun i => s i * 1) (M := fun i => s i * q F ^ g)
      (f := fun i n r => errPoly (N i) Q n g r ^ s i) (fun i _ => (hE i).pow (s i))
    have hdeg : ∑ i ∈ s.support, s i ≤ D := (MvPolynomial.le_totalDegree hs).trans hP
    have h := (hc.mul hp).raise (ℓ' := D) (by simpa using hdeg) hQd hQc
    refine h.monoM ?_
    rw [zero_add, ← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ hdeg
  have h := UKT.sum P.support hmon
  have heq : (fun n r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (N i) Q n g r) P) =
      fun n r => ∑ s ∈ P.support,
        twistCoeff r (P.coeff s) * ∏ i ∈ s.support, errPoly (N i) Q n g r ^ s i := by
    funext n r
    rw [MvPolynomial.eval₂_eq]
  rw [heq]
  exact h

/-! ### The uniform layer with an explicit `U`-degree -/

/-- `UKT` with the `U`-degree `T` explicit. -/
def UKT' (n₀ d : ℕ) (Qt : ℕ → Polynomial (A F)) (ℓ M T : ℕ)
    (f : ℕ → ℕ → Polynomial (KInf F)) : Prop :=
  ∃ c, ∀ n ≥ n₀, IsKT n d ℓ T (c * q F ^ n) M (Qt n) (f n)

theorem UKT'.mono {ℓ M T M' T' : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)}
    (h : UKT' n₀ d Qs ℓ M T f) (hM : M ≤ M') (hT : T ≤ T') : UKT' n₀ d Qs ℓ M' T' f := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, fun n hn => (h n hn).mono hT le_rfl hM⟩

theorem UKT'.add {ℓ M T : ℕ} {f g : ℕ → ℕ → Polynomial (KInf F)} (hf : UKT' n₀ d Qs ℓ M T f)
    (hg : UKT' n₀ d Qs ℓ M T g) : UKT' n₀ d Qs ℓ M T (fun n r => f n r + g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨c₁ + c₂, fun n hn => ?_⟩
  have h := (hf n hn).add (hg n hn)
  simp only [max_self] at h
  exact h.mono le_rfl (by rw [add_mul]) le_rfl

theorem UKT'.mul {ℓ₁ ℓ₂ M₁ M₂ T₁ T₂ Mx : ℕ} {f g : ℕ → ℕ → Polynomial (KInf F)}
    (hf : UKT' n₀ d Qs ℓ₁ M₁ T₁ f) (hg : UKT' n₀ d Qs ℓ₂ M₂ T₂ g) (hMx : M₁ + M₂ ≤ Mx) :
    UKT' n₀ d Qs (ℓ₁ + ℓ₂) (M₁ + M₂) (T₁ + T₂ + carryDeg F Mx)
      (fun n r => f n r * g n r) := by
  obtain ⟨c₁, hf⟩ := hf
  obtain ⟨c₂, hg⟩ := hg
  refine ⟨(M₁ + M₂ + 1) * (c₁ + c₂ + (M₁ + M₂) * q F ^ (2 * (M₁ + M₂) + 1)), fun n hn => ?_⟩
  refine ((hf n hn).mul' (hg n hn) hMx).mono le_rfl (le_of_eq ?_) le_rfl
  unfold carryBound
  rw [show n + 2 * (M₁ + M₂) + 1 = (2 * (M₁ + M₂) + 1) + n by ring, pow_add]
  ring

theorem UKT'.sum {ι : Type*} (s : Finset ι) {ℓ M T : ℕ} {f : ι → ℕ → ℕ → Polynomial (KInf F)}
    (hf : ∀ i ∈ s, UKT' n₀ d Qs ℓ M T (f i)) :
    UKT' n₀ d Qs ℓ M T (fun n r => ∑ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n _ => ?_⟩
    simpa using IsKT.sum (n := n) (d := d) (Qt := Qs n) (ℓ := ℓ) (T := T) (H := 0) (M := M)
      (∅ : Finset ι) (f := fun _ _ => 0) (by simp)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha] at h ⊢
    exact h

theorem UKT'.raise {ℓ ℓ' M T TQ cQ : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)}
    (h : UKT' n₀ d Qs ℓ M T f) (hℓ : ℓ ≤ ℓ') (hQd : ∀ n, (Qs n).natDegree ≤ TQ)
    (hQc : ∀ n, CoeffDegLE (cQ * q F ^ n) (Qs n)) :
    UKT' n₀ d Qs ℓ' M (T + (ℓ' - ℓ) * TQ) f := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  refine ⟨c + k * cQ, fun n hn => ?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ((h n hn).add_ell (hQd n) (hQc n) k).mono le_rfl (le_of_eq ?_) le_rfl
  ring

theorem UKT'.const {H₀ T₀ : ℕ} {Φ₀ : Polynomial (A F)} (hT : Φ₀.natDegree ≤ T₀)
    (hH : CoeffDegLE H₀ Φ₀) :
    UKT' n₀ d Qs 0 0 T₀ (fun _ r => Polynomial.C (polynomialMap (twEval r Φ₀))) := by
  refine ⟨H₀, fun n _ => (IsKT.const hT hH).mono le_rfl ?_ le_rfl⟩
  have : 1 ≤ q F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  nlinarith

theorem UKT'.one : UKT' n₀ d Qs 0 0 0 (fun _ _ => (1 : Polynomial (KInf F))) := by
  have h := UKT'.const (n₀ := n₀) (d := d) (Qs := Qs) (T₀ := 0) (H₀ := 0) (Φ₀ := 1)
    (by simp) (CoeffDegLE.C (by simp))
  simpa [twEval] using h

theorem UKT'.pow {ℓ M T Mx : ℕ} {f : ℕ → ℕ → Polynomial (KInf F)} (h : UKT' n₀ d Qs ℓ M T f)
    (k : ℕ) (hMx : k * M ≤ Mx) :
    UKT' n₀ d Qs (k * ℓ) (k * M) (k * T + k * carryDeg F Mx) (fun n r => f n r ^ k) := by
  induction k with
  | zero => simpa using UKT'.one (n₀ := n₀) (d := d) (Qs := Qs)
  | succ k ih =>
    have ih' := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hMx)
    have hk : k * M + M ≤ Mx := by
      have e : k * M + M = (k + 1) * M := by ring
      rw [e]; exact hMx
    have := ih'.mul h (Mx := Mx) hk
    simp only [← pow_succ] at this
    rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, show (k + 1) * M = k * M + M by ring,
      show (k + 1) * T + (k + 1) * carryDeg F Mx = k * T + k * carryDeg F Mx + T +
        carryDeg F Mx by ring]
    exact this

theorem UKT'.prod {ι : Type*} (s : Finset ι) {ℓ M T : ι → ℕ} {Mx : ℕ}
    {f : ι → ℕ → ℕ → Polynomial (KInf F)} (hf : ∀ i ∈ s, UKT' n₀ d Qs (ℓ i) (M i) (T i) (f i))
    (hMx : ∑ i ∈ s, M i ≤ Mx) :
    UKT' n₀ d Qs (∑ i ∈ s, ℓ i) (∑ i ∈ s, M i) (∑ i ∈ s, T i + s.card * carryDeg F Mx)
      (fun n r => ∏ i ∈ s, f i n r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UKT'.one (n₀ := n₀) (d := d) (Qs := Qs)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hMx
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (by omega)
    have h := (hf a (Finset.mem_insert_self a s)).mul ih' (Mx := Mx) (by omega)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha] at h ⊢
    refine h.mono le_rfl (le_of_eq ?_)
    ring

/-- The early-error polynomials, with explicit `U`-degree. -/
theorem ukt'_errPoly (N Q : Polynomial (A F)) (h₀ g d : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) :
    UKT' (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) (coeffBound N + g * coeffBound Q)
      (fun n => errPoly N Q n g) := by
  obtain ⟨T, c, h⟩ := ukt_errPoly (F := F) N Q h₀ g d hQ
  refine ⟨g * ((g + N.natDegree + g * Q.natDegree) * q F ^ g), fun n hn => ?_⟩
  refine (isKT_errPoly N Q n g d ?_).mono le_rfl (le_of_eq ?_) le_rfl
  · intro r hr j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hh := eval_twist (F := F) r (n + j - r) Q
    rw [Nat.sub_add_cancel (by omega)] at hh
    rw [hh]
    exact pow_ne_zero _ (hQ _ (by omega))
  · rw [pow_add]; ring

/-- The explicit `U`-degree of the expansion: linear in the cutoff `g`. -/
def expDeg (F : Type*) [Fintype F] (D g cdeg cbN cbQ : ℕ) : ℕ :=
  cdeg + D * (cbN + g * cbQ) + (2 * D + 1) * carryDeg F (D * q F ^ g) + D * (g * cbQ)

/-- **[P, Lemma 3.2], `α = 1`, with explicit `U`-degree** `expDeg D g cdeg cbN cbQ`, where
`cdeg` bounds the coefficient degrees of `P` and `cbN`, `cbQ` the coefficient bounds of the
kernels. -/
theorem exists_expansion' {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F))
    (h₀ g d D : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (P : MvPolynomial (Fin t) (A F))
    (hP : P.totalDegree ≤ D) {cdeg cbN : ℕ} (hcdeg : ∀ m, (P.coeff m).natDegree ≤ cdeg)
    (hcbN : ∀ i, coeffBound (N i) ≤ cbN) :
    UKT' (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (expDeg F D g cdeg cbN (coeffBound Q))
      (fun n r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (N i) Q n g r) P) := by
  classical
  set K := carryDeg F (D * q F ^ g)
  set TE := cbN + g * coeffBound Q
  have hE (i : Fin t) : UKT' (h₀ + d) d (fun n => Qtot Q n g) 1 (q F ^ g) TE
      (fun n => errPoly (N i) Q n g) :=
    (ukt'_errPoly (N i) Q h₀ g d hQ).mono le_rfl (by
      have := hcbN i; simp only [TE]; omega)
  have hQd (n : ℕ) := natDegree_Qtot_le Q n g
  have hQc (n : ℕ) := coeffDegLE_Qtot (F := F) Q n g
  have hmon : ∀ s ∈ P.support, UKT' (h₀ + d) d (fun n => Qtot Q n g) D (D * q F ^ g)
      (expDeg F D g cdeg cbN (coeffBound Q))
      (fun n r => twistCoeff r (P.coeff s) * ∏ i ∈ s.support, errPoly (N i) Q n g r ^ s i) := by
    intro s hs
    have hdeg : ∑ i ∈ s.support, s i ≤ D := by
      have := (MvPolynomial.le_totalDegree hs).trans hP
      simpa [Finsupp.sum] using this
    have hc : UKT' (h₀ + d) d (fun n => Qtot Q n g) 0 0 cdeg
        (fun _ r => twistCoeff r (P.coeff s)) := by
      have h := UKT'.const (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g)
        (T₀ := cdeg) (H₀ := 0) (Φ₀ := (P.coeff s).map (algebraMap F (A F)))
        (by rw [natDegree_map_eq_of_injective (algebraMap F (A F)).injective]; exact hcdeg s)
        (fun i => by simp [coeff_map])
      simpa only [twistCoeff_apply] using h
    have hpow (i : Fin t) (hi : i ∈ s.support) :
        UKT' (h₀ + d) d (fun n => Qtot Q n g) (s i * 1) (s i * q F ^ g)
          (s i * TE + s i * K) (fun n r => errPoly (N i) Q n g r ^ s i) :=
      (hE i).pow (s i) (by
        have : s i ≤ D := (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) hi).trans hdeg
        exact Nat.mul_le_mul_right _ this)
    have hMsum : ∑ i ∈ s.support, s i * q F ^ g ≤ D * q F ^ g := by
      rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hdeg
    have hp := UKT'.prod (n₀ := h₀ + d) (d := d) (Qs := fun n => Qtot Q n g) s.support
      (ℓ := fun i => s i * 1) (M := fun i => s i * q F ^ g) (T := fun i => s i * TE + s i * K)
      (f := fun i n r => errPoly (N i) Q n g r ^ s i) hpow hMsum
    have hcard : s.support.card ≤ ∑ i ∈ s.support, s i := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hm := hc.mul hp (Mx := D * q F ^ g) (by rw [zero_add]; exact hMsum)
    have hr := hm.raise (ℓ' := D) (by simpa using hdeg) hQd hQc
    refine hr.mono (by rw [zero_add]; exact hMsum) ?_
    -- degree bookkeeping
    have hsumT : ∑ i ∈ s.support, (s i * TE + s i * K) = (∑ i ∈ s.support, s i) * (TE + K) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    have hk := hdeg
    set k := ∑ i ∈ s.support, s i
    have hTQ : (D - (0 + ∑ i ∈ s.support, s i * 1)) * (g * coeffBound Q) ≤ D * (g * coeffBound Q) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [hsumT]
    unfold expDeg
    have e1 : k * (TE + K) ≤ D * TE + D * K := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hk
    have e2 : s.support.card * K ≤ D * K := Nat.mul_le_mul_right _ (hcard.trans hk)
    simp only [TE, K] at e1 e2 ⊢
    linarith
  have h := UKT'.sum P.support hmon
  have heq : (fun n r => MvPolynomial.eval₂ (twistCoeff r) (fun i => errPoly (N i) Q n g r) P) =
      fun n r => ∑ s ∈ P.support,
        twistCoeff r (P.coeff s) * ∏ i ∈ s.support, errPoly (N i) Q n g r ^ s i := by
    funext n r
    rw [MvPolynomial.eval₂_eq]
  rw [heq]
  exact h

end

end Carlitz
