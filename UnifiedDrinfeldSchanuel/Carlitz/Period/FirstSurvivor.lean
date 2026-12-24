module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.StableCoefficient

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Degree cutoff for stable period coefficients

A product with `N` period factors contributes at most `b * N` to the degree
in the inner variable after raising it to the `b`th power. Coefficient
stability converts this finite degree bound into the lower bound on the
first coefficient that can survive the cancellation of degrees through `L`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem coeff_natDegree_mul_le {P Q : Polynomial (Polynomial F)}
    {m n : ℕ} (hP : ∀ l, (P.coeff l).natDegree ≤ m)
    (hQ : ∀ l, (Q.coeff l).natDegree ≤ n) (l : ℕ) :
    ((P * Q).coeff l).natDegree ≤ m + n := by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le_of_le (hP i.1) (hQ i.2)

private theorem coeff_natDegree_periodFactor_le (k l : ℕ) :
    (((1 - C X * X ^ (q F ^ k)) : Polynomial (Polynomial F)).coeff l).natDegree ≤ 1 := by
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
  have h₁ : (if l = 0 then (1 : Polynomial F) else 0).natDegree ≤ 1 := by split <;> simp
  have h₂ : (X * (if l = q F ^ k then 1 else 0) : Polynomial F).natDegree ≤ 1 := by
    split <;> simp
  simpa only [max_self] using natDegree_sub_le_of_le h₁ h₂

private theorem coeff_natDegree_prod_period_le (N l : ℕ) :
    ((∏ j ∈ Finset.range N, (1 - C X * X ^ (q F ^ j)) :
      Polynomial (Polynomial F)).coeff l).natDegree ≤ N := by
  induction N generalizing l with
  | zero => by_cases hl : l = 0 <;> simp [coeff_one, hl]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact coeff_natDegree_mul_le ih (coeff_natDegree_periodFactor_le N) l

/-- Finite period truncations have inner coefficient degree at most `b * N`. -/
theorem periodTrunc_coeff_natDegree_le (N b l : ℕ) :
    ((periodTrunc F N b).coeff l).natDegree ≤ b * N := by
  induction b generalizing l with
  | zero => by_cases hl : l = 0 <;> simp [periodTrunc, coeff_one, hl]
  | succ b ih =>
    rw [periodTrunc, pow_succ]
    simpa only [periodTrunc, Nat.succ_mul] using
      coeff_natDegree_mul_le (m := b * N) (n := N) ih (coeff_natDegree_prod_period_le N) l

/-- Stable `t^l` coefficient of the formal period product raised to `b`. -/
def periodCoeff (F : Type*) [Field F] [Fintype F] (b l : ℕ) : Polynomial F :=
  (periodTrunc F (l + 1) b).coeff l

theorem periodCoeff_eq_of_lt (N b l : ℕ) (hl : l < q F ^ N) :
    periodCoeff F b l = (periodTrunc F N b).coeff l := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hl' : l < q F ^ (l + 1) := (Nat.lt_succ_self l).trans (Nat.lt_pow_self hq)
  calc
    _ = (periodTrunc F (max (l + 1) N) b).coeff l :=
      (periodTrunc_coeff_stable (l + 1) _ b l (le_max_left _ _) hl').symm
    _ = _ := periodTrunc_coeff_stable N _ b l (le_max_right _ _) hl

/-- Note 15, (3): `deg_U f_{b,l} ≤ b (1 + ⌊log_q l⌋)`. Only the factors with
index at most `⌊log_q l⌋` reach `t^l`. The bound also holds at `l = 0`. -/
theorem periodCoeff_natDegree_le_log (b l : ℕ) :
    (periodCoeff F b l).natDegree ≤ b * (1 + Nat.log (q F) l) := by
  have hq : 1 < q F := Fintype.one_lt_card
  rw [periodCoeff_eq_of_lt (Nat.log (q F) l + 1) b l (Nat.lt_pow_succ_log_self hq l), add_comm]
  exact periodTrunc_coeff_natDegree_le _ b l

/-- If a stable coefficient has degree above `L`, its index is at least
`q ^ (L / B)` for every upper bound `B` on the period power. -/
theorem periodCoeff_first_survivor_lower (b B L l : ℕ) (hb : b ≤ B)
    (hl : L < (periodCoeff F b l).natDegree) : q F ^ (L / B) ≤ l := by
  by_contra! h
  have he := periodCoeff_eq_of_lt (F := F) (L / B) b l h
  have hdeg := periodTrunc_coeff_natDegree_le (F := F) (L / B) b l
  have hmul : b * (L / B) ≤ L :=
    (Nat.mul_le_mul_right _ hb).trans (Nat.mul_div_le L B)
  rw [he] at hl
  exact (not_lt_of_ge (hdeg.trans hmul)) hl

omit [Fintype F] in
private theorem coeff_natDegree_le_index_mul {P Q : Polynomial (Polynomial F)}
    (hP : ∀ l, (P.coeff l).natDegree ≤ l)
    (hQ : ∀ l, (Q.coeff l).natDegree ≤ l) (l : ℕ) :
    ((P * Q).coeff l).natDegree ≤ l := by
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi]
  exact natDegree_mul_le_of_le (hP i.1) (hQ i.2)

private theorem coeff_natDegree_periodFactor_le_index (k l : ℕ) :
    (((1 - C X * X ^ (q F ^ k)) : Polynomial (Polynomial F)).coeff l).natDegree ≤ l := by
  have hq : 1 < q F := Fintype.one_lt_card
  have hpos : 0 < q F ^ k := pow_pos (by omega) _
  by_cases h0 : l = 0
  · subst l
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    have hk : ¬ (0 : ℕ) = q F ^ k := by omega
    rw [ite_eq_left rfl, ite_eq_right hk, mul_zero, sub_zero, natDegree_one]
  · have hl : 1 ≤ l := by omega
    exact (coeff_natDegree_periodFactor_le (F := F) k l).trans hl

private theorem coeff_natDegree_prod_period_le_index (N l : ℕ) :
    ((∏ j ∈ Finset.range N, (1 - C X * X ^ (q F ^ j)) :
      Polynomial (Polynomial F)).coeff l).natDegree ≤ l := by
  induction N generalizing l with
  | zero => by_cases hl : l = 0 <;> simp [coeff_one, hl]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    exact coeff_natDegree_le_index_mul ih (coeff_natDegree_periodFactor_le_index N) l

/-- Each selection contributing to `t^l` uses at most `l` occurrences of
the inner variable. This degree bound holds at every truncation. -/
theorem periodTrunc_coeff_natDegree_le_index (N b l : ℕ) :
    ((periodTrunc F N b).coeff l).natDegree ≤ l := by
  induction b generalizing l with
  | zero => by_cases hl : l = 0 <;> simp [periodTrunc, coeff_one, hl]
  | succ b ih =>
    rw [periodTrunc, pow_succ]
    simpa only [periodTrunc] using
      coeff_natDegree_le_index_mul ih (coeff_natDegree_prod_period_le_index N) l

theorem periodCoeff_natDegree_le_index (b l : ℕ) :
    (periodCoeff F b l).natDegree ≤ l :=
  periodTrunc_coeff_natDegree_le_index (F := F) (l + 1) b l

private theorem sum_lt_of_separated {ι : Type*} [DecidableEq ι] {P S : Finset ι}
    (wt : ι → ℕ) (M : ℕ) (hcard : P.card = S.card) (hne : P ≠ S)
    (hP : ∀ i ∈ P \ S, wt i < M) (hS : ∀ i ∈ S \ P, M ≤ wt i) :
    (∑ i ∈ P, wt i) < ∑ i ∈ S, wt i := by
  have hnonempty : (P \ S).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge))
  have hcards := Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  have h₁ : (∑ i ∈ P \ S, wt i) < (∑ _i ∈ P \ S, M) := by
    obtain ⟨i, hi⟩ := hnonempty
    exact Finset.sum_lt_sum (fun j hj => (hP j hj).le) ⟨i, hi, hP i hi⟩
  have h₂ : (∑ _i ∈ S \ P, M) ≤ (∑ i ∈ S \ P, wt i) := Finset.sum_le_sum hS
  have h₃ : (∑ i ∈ P \ S, wt i) < ∑ i ∈ S \ P, wt i := by
    refine h₁.trans_le ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, hcards] using h₂
  have hsumP := Finset.sum_sdiff (s₁ := P ∩ S) (f := wt) Finset.inter_subset_left
  have hsumS := Finset.sum_sdiff (s₁ := P ∩ S) (f := wt) Finset.inter_subset_right
  rw [Finset.sdiff_inter_self_left] at hsumP
  rw [Finset.sdiff_inter_self_right] at hsumS
  rw [← hsumP, ← hsumS]
  exact Nat.add_lt_add_right h₃ _

private theorem periodTrunc_eq_sum_selections (N b : ℕ) :
    periodTrunc F N b =
      ∑ S ∈ ((Finset.range N).product (Finset.range b)).powerset,
        monomial (∑ i ∈ S, q F ^ i.1) ((-X : Polynomial F) ^ S.card) := by
  classical
  have hprod (S : Finset (ℕ × ℕ)) :
      (∏ i ∈ S, monomial (q F ^ i.1) (-X : Polynomial F)) =
        monomial (∑ i ∈ S, q F ^ i.1) ((-X : Polynomial F) ^ S.card) := by
    induction S using Finset.induction_on with
    | empty => simp [monomial_zero_left]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        ih, monomial_mul_monomial, pow_succ']
  have hreindex : periodTrunc F N b =
      ∏ i ∈ (Finset.range N).product (Finset.range b),
        (1 - C X * X ^ (q F ^ i.1) : Polynomial (Polynomial F)) := by
    calc
      _ = ∏ i ∈ Finset.range N, ∏ _j ∈ Finset.range b,
          (1 - C X * X ^ (q F ^ i) : Polynomial (Polynomial F)) := by
        simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow, periodTrunc]
      _ = _ := (Finset.prod_product (Finset.range N) (Finset.range b)
          (fun i : ℕ × ℕ => (1 - C X * X ^ (q F ^ i.1) : Polynomial (Polynomial F)))).symm
  rw [hreindex]
  have hfactor (i : ℕ × ℕ) :
      (1 - C X * X ^ (q F ^ i.1) : Polynomial (Polynomial F)) =
        monomial (q F ^ i.1) (-X : Polynomial F) + 1 := by
    rw [← C_mul_X_pow_eq_monomial, map_neg]
    ring
  simp_rw [hfactor, Finset.prod_add, Finset.prod_const_one, mul_one, hprod]

/-- At the index of the product of the first `N₀` factors, taking every
copy of those factors gives a surviving coefficient of inner degree
`b * N₀`, also after adjoining further factors. -/
theorem periodTrunc_coeff_ge_at_prefix_top (N₀ N b : ℕ) (hN : N₀ ≤ N) :
    b * N₀ ≤ ((periodTrunc F N b).coeff (b * ∑ i ∈ Finset.range N₀, q F ^ i)).natDegree := by
  classical
  let P := (Finset.range N₀).product (Finset.range b)
  let T := (Finset.range N).product (Finset.range b)
  let wt (i : ℕ × ℕ) := q F ^ i.1
  let l := b * ∑ i ∈ Finset.range N₀, q F ^ i
  let d := b * N₀
  have hcard : P.card = d := by simp [P, d, Nat.mul_comm]
  have hsum : ∑ i ∈ P, wt i = l := by
    simp [P, wt, l, Finset.sum_product, Finset.mul_sum]
  have hp : P ∈ T.powerset := Finset.mem_powerset.mpr
    (Finset.product_subset_product (Finset.range_mono hN) (fun _ hin => hin))
  have hneg (j : ℕ) : (-X : Polynomial F) ^ j = C ((-1 : F) ^ j) * X ^ j := by
    have hX : (-X : Polynomial F) = C (-1 : F) * X := by simp
    rw [hX, mul_pow, ← map_pow]
  have hcoeff : (((periodTrunc F N b).coeff l).coeff d) = (-1 : F) ^ d := by
    rw [periodTrunc_eq_sum_selections, finsetSum_coeff, finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem P hp]
    · simp only [coeff_monomial, Finsupp.single_apply]
      rw [ite_eq_left hsum, hcard, hneg, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro S hS hne
      by_cases hl : l = ∑ i ∈ S, wt i
      · have hd : d ≠ S.card := by
          intro h
          have hq : 1 < q F := Fintype.one_lt_card
          have hsP (i : ℕ × ℕ) (hi : i ∈ P \ S) : wt i < q F ^ N₀ :=
            pow_right_strictMono₀ hq (Finset.mem_range.mp
              (Finset.mem_product.mp (Finset.mem_sdiff.mp hi).1).1)
          have hsS (i : ℕ × ℕ) (hi : i ∈ S \ P) : q F ^ N₀ ≤ wt i := by
            have hit := Finset.mem_powerset.mp hS (Finset.mem_sdiff.mp hi).1
            have hi₂ := (Finset.mem_product.mp hit).2
            have hin : N₀ ≤ i.1 := by
              by_contra! hlt
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, hi₂⟩)
            exact Nat.pow_le_pow_right (by omega) hin
          have hlt := sum_lt_of_separated wt _ (hcard.trans h) hne.symm hsP hsS
          rw [hsum, ← hl] at hlt
          exact (lt_irrefl _) hlt
        simp only [coeff_monomial, Finsupp.single_apply]
        rw [ite_eq_left hl.symm, hneg, coeff_C_mul, coeff_X_pow, ite_eq_right hd, mul_zero]
      · simp only [coeff_monomial, Finsupp.single_apply]
        rw [ite_eq_right (fun he => hl he.symm), coeff_zero]
  exact le_natDegree_of_ne_zero (show ((periodTrunc F N b).coeff l).coeff d ≠ 0 by
    rw [hcoeff]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The lower cutoff has a witness by the weight of the first `L+1` factors. -/
theorem periodCoeff_exceeds_at_prefix_top (b L : ℕ) (hb : 0 < b) :
    L < (periodCoeff F b (b * ∑ i ∈ Finset.range (L + 1), q F ^ i)).natDegree := by
  let l := b * ∑ i ∈ Finset.range (L + 1), q F ^ i
  let N := max (L + 1) (l + 1)
  have hq : 1 < q F := Fintype.one_lt_card
  have hl : l < q F ^ N :=
    ((Nat.lt_succ_self l).trans (Nat.lt_pow_self hq)).trans_le
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [periodCoeff_eq_of_lt N b l hl]
  have h := periodTrunc_coeff_ge_at_prefix_top (F := F) (L + 1) N b (le_max_left _ _)
  exact ((Nat.lt_succ_self L).trans_le (by simpa using Nat.mul_le_mul_right (L + 1) hb)).trans_le h

/-- The first index exceeding `L` among the selected positive period powers
is between the two explicit bounds of Note 15, §5. -/
theorem exists_first_period_survivor (powers : Finset ℕ) (B L : ℕ)
    (hB : B ∈ powers) (hBpos : 0 < B) (hmax : ∀ b ∈ powers, b ≤ B) :
    ∃ ν : ℕ, q F ^ (L / B) ≤ ν ∧
      ν ≤ B * (∑ i ∈ Finset.range (L + 1), q F ^ i) ∧
      (∀ l < ν, ∀ b ∈ powers, (periodCoeff F b l).natDegree ≤ L) ∧
      ∃ b ∈ powers, L < (periodCoeff F b ν).natDegree := by
  classical
  have hex : ∃ l, ∃ b ∈ powers, L < (periodCoeff F b l).natDegree :=
    ⟨_, B, hB, periodCoeff_exceeds_at_prefix_top (F := F) B L hBpos⟩
  let ν := Nat.find hex
  have hν := Nat.find_spec hex
  obtain ⟨b, hb, hdeg⟩ := hν
  refine ⟨ν, periodCoeff_first_survivor_lower b B L ν (hmax b hb) hdeg,
    Nat.find_min' hex ⟨B, hB, periodCoeff_exceeds_at_prefix_top (F := F) B L hBpos⟩,
    ?_, b, hb, hdeg⟩
  intro l hl a ha
  exact le_of_not_gt fun h => (Nat.find_min hex hl) ⟨a, ha, h⟩

@[simp] theorem periodCoeff_zero (b : ℕ) : periodCoeff F b 0 = 1 := by
  rw [periodCoeff_eq_of_lt 0 b 0 (by simp)]
  simp [periodTrunc]

/-- Every positive-index coefficient has zero inner constant term. -/
theorem periodCoeff_const_eq_zero (b l : ℕ) (hl : l ≠ 0) :
    (periodCoeff F b l).coeff 0 = 0 := by
  have hp (N : ℕ) : (periodTrunc F N b).map (evalRingHom (0 : F)) = 1 := by
    simp [periodTrunc, Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_C]
  have h := congrArg (fun p : Polynomial F => p.coeff l) (hp (l + 1))
  change ((periodTrunc F (l + 1) b).map (evalRingHom (0 : F))).coeff l = (1 : Polynomial F).coeff l at h
  rw [coeff_map, coeff_one, ite_eq_right hl] at h
  exact (coeff_zero_eq_eval_zero _).trans h

end
end Carlitz
