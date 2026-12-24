module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCKummer

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Phase C wave 3: helpers for the Northcott half of `kummer_span`

Helpers for the leaves `exists_northcottFrame`, `kum_val_bound`, `kum_integral_of_iter`,
`drinfeld_division_finite` and `rowEval_eq_sum` of `Drinfeld/PhaseCKummerSpan.lean` (preprint
`main.tex`, §`sec:galois`, proof of Lemma `kum`, third paragraph). This file only depends on
`Drinfeld/PhaseCKummer.lean`; the leaves themselves are proved in `PhaseCKummerSpan.lean` from
the statements here.
-/

namespace DenisAxSchanuel

open Classical Polynomial

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Basic

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- `ψ_T(z)` on `K₀` as a finite sum. -/
theorem nc_evalAdd_eq (ψ : DrinfeldData Fq K₀) (z : K₀) :
    evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG z =
      ∑ i ∈ Finset.range (ψ.r + 1), ψ.phiCoeffsG i * z ^ (Fintype.card Fq ^ i) := by
  rw [kum_evalAdd_eq (Ω := K₀)]
  rfl

theorem nc_phiCoeffsG_top (ψ : DrinfeldData Fq K₀) : ψ.phiCoeffsG ψ.r ≠ 0 := by
  have : ψ.r ≠ 0 := ψ.r_pos.ne'
  simpa [DrinfeldData.phiCoeffsG, this] using ψ.κ_top

theorem nc_one_lt_card : 1 < Fintype.card Fq := Fintype.one_lt_card

end Basic

/-! ### Integrality descends along `ψ_T` -/

section Integral

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

theorem nc_integral_of_psi (ψ : DrinfeldData Fq K₀) (P : Subring K₀)
    (hcoef : ∀ j, IsIntegral P (ψ.phiCoeffsG j)) (hinv : IsIntegral P (ψ.phiCoeffsG ψ.r)⁻¹)
    (y : K₀) (hy : IsIntegral P (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG y)) :
    IsIntegral P y := by
  set q := Fintype.card Fq
  set c := ψ.phiCoeffsG
  have hcr : c ψ.r ≠ 0 := nc_phiCoeffsG_top ψ
  let R' := integralClosure P K₀
  have hq1 : 1 < q := nc_one_lt_card
  have hlt : ∀ j < ψ.r, q ^ j < q ^ ψ.r := fun j hj => Nat.pow_lt_pow_right hq1 hj
  let a : ℕ → R' := fun j => ⟨(c ψ.r)⁻¹ * c j, (hinv.mul (hcoef j))⟩
  let p : R'[X] := X ^ (q ^ ψ.r) + ∑ j ∈ Finset.range ψ.r, C (a j) * X ^ (q ^ j)
  have hdeg : (∑ j ∈ Finset.range ψ.r, C (a j) * X ^ (q ^ j)).degree < ((q ^ ψ.r : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast hlt j (Finset.mem_range.1 hj)
  have hmon : p.Monic := monic_X_pow_add hdeg
  have hnat : p.natDegree = q ^ ψ.r := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hev : aeval y p = (c ψ.r)⁻¹ * evalAdd (K₀ := K₀) (Ω := K₀) q c y := by
    rw [nc_evalAdd_eq, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [p, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
    rw [add_comm, ← mul_assoc, inv_mul_cancel₀ hcr, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    show ((c ψ.r)⁻¹ * c j) * y ^ (q ^ j) = _
    rw [mul_assoc]
  have h1 : IsIntegral R' y := by
    refine IsIntegral.of_aeval_monic hmon (by rw [hnat]; positivity) ?_
    rw [hev]
    exact (hinv.mul hy).tower_top
  exact isIntegral_trans y h1

/-- **`kum_integral_of_iter`** (same statement). -/
theorem nc_integral_of_iter (ψ : DrinfeldData Fq K₀) (P : Subring K₀)
    (hcoef : ∀ j, IsIntegral P (ψ.phiCoeffsG j)) (hinv : IsIntegral P (ψ.phiCoeffsG ψ.r)⁻¹)
    (m : ℕ) (y : K₀)
    (hy : IsIntegral P ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] y)) :
    IsIntegral P y := by
  induction m generalizing y with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hy
    exact nc_integral_of_psi ψ P hcoef hinv y (ih _ hy)

end Integral

/-! ### Growth of `ψ_T` at one valuation -/

section ValGroup

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem nc_canc {c x y : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul_right h c⁻¹
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this

theorem nc_canc_lt {c x y : Γ} (h : c * x < c * y) : x < y := by
  by_contra hxy
  exact absurd h (not_lt.2 (mul_le_mul_right (not_lt.1 hxy) c))

theorem nc_mul_lt {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  rw [not_lt, mul_comm b, mul_comm a] at h'
  exact absurd (nc_canc hc h') (not_le.2 h)

theorem nc_pow_lt {a b : Γ} (h : a < b) : ∀ n : ℕ, 0 < n → a ^ n < b ^ n
  | 0, h0 => absurd h0 (lt_irrefl 0)
  | 1, _ => by simpa using h
  | n + 2, _ => by
    have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    rw [pow_succ a, pow_succ b]
    calc a ^ (n + 1) * a ≤ a ^ (n + 1) * b := mul_le_mul_right h.le _
      _ < b ^ (n + 1) * b := nc_mul_lt (nc_pow_lt h (n + 1) (Nat.succ_pos n)) hb

theorem nc_le_inv_mul {M w X : Γ} (hM : M ≠ 0) (h : M * w ≤ X) : w ≤ M⁻¹ * X := by
  have := mul_le_mul_right h M⁻¹
  rwa [inv_mul_cancel_left₀ hM] at this

end ValGroup

section Val

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- Upper growth bound: `M v(z) ≤ M^a` gives `M v(ψ_T z) ≤ M^{D a}`. -/
theorem nc_upper (ψ : DrinfeldData Fq K₀) (V : ValuationSubring K₀) (M : V.ValueGroup)
    (hM1 : 1 ≤ M) (hc : ∀ j, V.valuation (ψ.phiCoeffsG j) ≤ M) (z : K₀) (a : ℕ) (ha : 1 ≤ a)
    (hz : M * V.valuation z ≤ M ^ a) :
    M * V.valuation (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG z) ≤
      M ^ (Fintype.card Fq ^ ψ.r * a) := by
  set q := Fintype.card Fq
  set D := q ^ ψ.r
  have hM0 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have hq1 : 1 < q := nc_one_lt_card
  have hD2 : 2 ≤ D := by
    have := Nat.pow_le_pow_right (by omega : 0 < q) ψ.r_pos
    simp only [pow_one] at this; omega
  suffices h : V.valuation (evalAdd (K₀ := K₀) (Ω := K₀) q ψ.phiCoeffsG z) ≤ M⁻¹ * M ^ (D * a) by
    calc _ ≤ M * (M⁻¹ * M ^ (D * a)) := mul_le_mul_right h M
      _ = _ := by rw [mul_inv_cancel_left₀ hM0]
  rw [nc_evalAdd_eq]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hi : i ≤ ψ.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  set Q := q ^ i
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hQD : Q ≤ D := Nat.pow_le_pow_right (by omega) hi
  rw [map_mul, map_pow]
  refine le_trans (mul_le_mul_left (hc i) _) ?_
  refine nc_le_inv_mul hM0 (nc_canc (pow_ne_zero Q hM0) ?_)
  have hexp : 2 + a * Q ≤ Q + D * a := by
    rcases Nat.lt_or_ge Q D with hlt | hge
    · nlinarith [Nat.mul_le_mul_right a (hlt : Q + 1 ≤ D)]
    · have : Q = D := le_antisymm hQD hge
      rw [this]; nlinarith
  calc
    M ^ Q * (M * (M * V.valuation z ^ Q)) = M ^ 2 * (M * V.valuation z) ^ Q := by
      rw [mul_pow, pow_two]; ac_rfl
    _ ≤ M ^ 2 * (M ^ a) ^ Q := mul_le_mul_right (pow_le_pow_left' hz Q) _
    _ = M ^ (2 + a * Q) := by rw [← pow_mul, ← pow_add]
    _ ≤ M ^ (Q + D * a) := pow_le_pow_right' hM1 hexp
    _ = M ^ Q * M ^ (D * a) := pow_add _ _ _

/-- Lower growth bound: if `M² < v(z)` then `v(z)^D ≤ M v(ψ_T z)`. -/
theorem nc_lower (ψ : DrinfeldData Fq K₀) (V : ValuationSubring K₀) (M : V.ValueGroup)
    (hM1 : 1 ≤ M) (hc : ∀ j, V.valuation (ψ.phiCoeffsG j) ≤ M)
    (hcr : 1 ≤ M * V.valuation (ψ.phiCoeffsG ψ.r)) (z : K₀) (hz : M ^ 2 < V.valuation z) :
    V.valuation z ^ (Fintype.card Fq ^ ψ.r) ≤
      M * V.valuation (evalAdd (K₀ := K₀) (Ω := K₀) (Fintype.card Fq) ψ.phiCoeffsG z) := by
  set q := Fintype.card Fq
  set D := q ^ ψ.r
  set v := V.valuation
  have hM0 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have hq1 : 1 < q := nc_one_lt_card
  have hz1 : 1 ≤ v z := le_trans (one_le_pow₀ hM1) hz.le
  have hz0 : v z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hz1)
  have hcr0 : ψ.phiCoeffsG ψ.r ≠ 0 := nc_phiCoeffsG_top ψ
  have htop0 : v (ψ.phiCoeffsG ψ.r * z ^ D) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 hcr0) (pow_ne_zero _ hz0)
  have hrest : v (∑ i ∈ Finset.range ψ.r, ψ.phiCoeffsG i * z ^ (q ^ i)) <
      v (ψ.phiCoeffsG ψ.r * z ^ D) := by
    refine Valuation.map_sum_lt _ htop0 fun i hi => ?_
    have hi : i < ψ.r := Finset.mem_range.1 hi
    have hQ : q ^ i + 1 ≤ D := Nat.pow_lt_pow_right hq1 hi
    refine nc_canc_lt (c := M) ?_
    rw [map_mul, map_pow, map_mul, map_pow]
    calc M * (v (ψ.phiCoeffsG i) * v z ^ q ^ i) ≤ M * (M * v z ^ q ^ i) :=
          mul_le_mul_right (mul_le_mul_left (hc i) _) _
      _ = M ^ 2 * v z ^ q ^ i := by rw [pow_two, mul_assoc]
      _ < v z * v z ^ q ^ i := nc_mul_lt hz (pow_ne_zero _ hz0)
      _ = v z ^ (q ^ i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ v z ^ D := pow_le_pow_right' hz1 hQ
      _ = 1 * v z ^ D := (one_mul _).symm
      _ ≤ (M * v (ψ.phiCoeffsG ψ.r)) * v z ^ D := mul_le_mul_left hcr _
      _ = M * (v (ψ.phiCoeffsG ψ.r) * v z ^ D) := mul_assoc _ _ _
  rw [nc_evalAdd_eq, Finset.sum_range_succ, add_comm,
    Valuation.map_add_eq_of_lt_left _ hrest, map_mul, map_pow]
  calc v z ^ D = 1 * v z ^ D := (one_mul _).symm
    _ ≤ (M * v (ψ.phiCoeffsG ψ.r)) * v z ^ D := mul_le_mul_left hcr _
    _ = M * (v (ψ.phiCoeffsG ψ.r) * v z ^ D) := mul_assoc _ _ _

/-- Iterated upper bound. -/
theorem nc_upper_iter (ψ : DrinfeldData Fq K₀) (V : ValuationSubring K₀) (M : V.ValueGroup)
    (hM1 : 1 ≤ M) (hc : ∀ j, V.valuation (ψ.phiCoeffsG j) ≤ M) (k : ℕ) :
    ∀ (z : K₀) (a : ℕ), 1 ≤ a → M * V.valuation z ≤ M ^ a →
    M * V.valuation ((fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[k] z) ≤
      M ^ ((Fintype.card Fq ^ ψ.r) ^ k * a) := by
  induction k with
  | zero => intro z a _ hz; simpa using hz
  | succ k ih =>
    intro z a ha hz
    have hq1 : 1 < Fintype.card Fq := nc_one_lt_card
    have hD1 : 1 ≤ Fintype.card Fq ^ ψ.r := Nat.one_le_pow _ _ (by omega)
    rw [Function.iterate_succ_apply]
    have := ih _ (Fintype.card Fq ^ ψ.r * a) (by nlinarith) (nc_upper ψ V M hM1 hc z a ha hz)
    convert this using 2
    ring

/-- **`kum_val_bound`** (same statement). -/
theorem nc_val_bound (ψ : DrinfeldData Fq K₀) (V : ValuationSubring K₀) (u : K₀) (hu : u ∈ V)
    (A : ℕ) (G : Finset K₀) (hcoef : ∀ j, u ^ A * ψ.phiCoeffsG j ∈ V)
    (hinv : u ^ A * (ψ.phiCoeffsG ψ.r)⁻¹ ∈ V) (hG : ∀ g ∈ G, u ^ A * g ∈ V) (b : ℕ)
    (y : K₀) (m : ℕ) (γ : ℕ → K₀) (hγ : ∀ j, γ j ∈ G)
    (hy : (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[m] y =
      (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[b]
        (∑ j ∈ Finset.range m, (fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (γ j))) :
    u ^ (3 * A * (Fintype.card Fq ^ ψ.r) ^ b + 2 * A) * y ∈ V := by
  set f := fun z : K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z with hf
  set q := Fintype.card Fq
  set D := q ^ ψ.r
  have hq1 : 1 < q := nc_one_lt_card
  have hD2 : 2 ≤ D := by
    have := Nat.pow_le_pow_right (by omega : 0 < q) ψ.r_pos
    simp only [pow_one] at this; omega
  set K := 3 * D ^ b + 2 with hKdef
  have hexpo : 3 * A * D ^ b + 2 * A = A * K := by ring
  rw [hexpo, pow_mul]
  set t := u ^ A
  have ht : t ∈ V := V.pow_mem hu A
  by_cases ht0 : t = 0
  · rw [ht0, zero_pow (by positivity : K ≠ 0), zero_mul]; exact V.zero_mem
  set v := V.valuation
  have hτ0 : v t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  have hτ1 : v t ≤ 1 := (V.valuation_le_one_iff t).2 ht
  set M := (v t)⁻¹ with hMdef
  have hM0 : M ≠ 0 := inv_ne_zero hτ0
  have hMt : M * v t = 1 := inv_mul_cancel₀ hτ0
  have hM1 : 1 ≤ M := by
    calc (1 : V.ValueGroup) = M * v t := hMt.symm
      _ ≤ M * 1 := mul_le_mul_right hτ1 _
      _ = M := mul_one _
  have hbd : ∀ a : K₀, t * a ∈ V → v a ≤ M := fun a ha => by
    have h1 : v t * v a ≤ 1 := by rw [← map_mul]; exact (V.valuation_le_one_iff _).2 ha
    simpa using nc_le_inv_mul hτ0 h1
  have hc : ∀ j, v (ψ.phiCoeffsG j) ≤ M := fun j => hbd _ (hcoef j)
  have hcr0 : v (ψ.phiCoeffsG ψ.r) ≠ 0 := (Valuation.ne_zero_iff _).2 (nc_phiCoeffsG_top ψ)
  have hcr : 1 ≤ M * v (ψ.phiCoeffsG ψ.r) := by
    have h1 : v t * (v (ψ.phiCoeffsG ψ.r))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← map_mul]; exact (V.valuation_le_one_iff _).2 hinv
    have h2 := mul_le_mul_left h1 (v (ψ.phiCoeffsG ψ.r))
    rw [inv_mul_cancel_right₀ hcr0, one_mul] at h2
    calc (1 : V.ValueGroup) = M * v t := hMt.symm
      _ ≤ _ := mul_le_mul_right h2 _
  by_contra hK
  set x := v y
  have hx : M ^ K < x := by
    have h1 : 1 < v (t ^ K * y) := by
      by_contra h; exact hK ((V.valuation_le_one_iff _).1 (not_lt.1 h))
    rw [map_mul, map_pow] at h1
    have h2 := nc_mul_lt h1 (pow_ne_zero K hM0)
    rwa [one_mul, mul_comm, ← mul_assoc, ← mul_pow, hMt, one_pow, one_mul] at h2
  -- strict lower consequence of the invariant
  have hstrict : ∀ j, M * x ^ (D ^ j) ≤ M ^ (D ^ j) * v (f^[j] y) →
      M ^ (1 + K * D ^ j) < M ^ (D ^ j) * v (f^[j] y) := by
    intro j hj
    have hDj : 0 < D ^ j := by positivity
    have h1 := nc_pow_lt hx (D ^ j) hDj
    have h2 := nc_mul_lt h1 hM0
    rw [mul_comm _ M, mul_comm _ M] at h2
    calc M ^ (1 + K * D ^ j) = M * (M ^ K) ^ (D ^ j) := by rw [pow_add, pow_one, pow_mul]
      _ < M * x ^ (D ^ j) := h2
      _ ≤ _ := hj
  have hbig : ∀ j, M * x ^ (D ^ j) ≤ M ^ (D ^ j) * v (f^[j] y) → M ^ 2 < v (f^[j] y) := by
    intro j hj
    have hDj : 1 ≤ D ^ j := Nat.one_le_pow _ _ (by omega)
    refine nc_canc_lt (c := M ^ (D ^ j)) ?_
    calc M ^ (D ^ j) * M ^ 2 = M ^ (D ^ j + 2) := (pow_add _ _ _).symm
      _ ≤ M ^ (1 + K * D ^ j) := pow_le_pow_right' hM1 (by
          have h2K : 2 ≤ K := by omega
          nlinarith [Nat.mul_le_mul_right (D ^ j) h2K])
      _ < _ := hstrict j hj
  have hinvt : ∀ j, M * x ^ (D ^ j) ≤ M ^ (D ^ j) * v (f^[j] y) := by
    intro j
    induction j with
    | zero => simp only [pow_zero, pow_one, Function.iterate_zero, id]; exact le_rfl
    | succ j ih =>
      have hL := nc_lower ψ V M hM1 hc hcr _ (hbig j ih)
      rw [Function.iterate_succ_apply']
      refine nc_canc hM0 ?_
      calc M * (M * x ^ D ^ (j + 1)) = M ^ 2 * x ^ D ^ (j + 1) := by rw [pow_two, mul_assoc]
        _ ≤ M ^ D * x ^ D ^ (j + 1) := mul_le_mul_left (pow_le_pow_right' hM1 hD2) _
        _ = (M * x ^ D ^ j) ^ D := by rw [mul_pow, ← pow_mul x (D ^ j) D, ← pow_succ D j]
        _ ≤ (M ^ D ^ j * v (f^[j] y)) ^ D := pow_le_pow_left' ih D
        _ = M ^ D ^ (j + 1) * v (f^[j] y) ^ D := by
          rw [mul_pow, ← pow_mul M (D ^ j) D, ← pow_succ D j]
        _ ≤ M ^ D ^ (j + 1) * (M * v (f (f^[j] y))) := mul_le_mul_right hL _
        _ = M * (M ^ D ^ (j + 1) * v (f (f^[j] y))) := mul_left_comm _ _ _
  -- upper bound on the right side
  have hγb : ∀ j, M * v (γ j) ≤ M ^ 1 * M := fun j => by
    rw [pow_one]; exact mul_le_mul_right (hbd _ (hG _ (hγ j))) _
  have hsum : M * v (∑ j ∈ Finset.range m, f^[j] (γ j)) ≤ M ^ (2 * D ^ m) := by
    have hle : ∀ j ∈ Finset.range m, v (f^[j] (γ j)) ≤ M⁻¹ * M ^ (2 * D ^ m) := by
      intro j hj
      refine nc_le_inv_mul hM0 ?_
      have h1 := nc_upper_iter ψ V M hM1 hc j (γ j) 2 (by norm_num)
        (by rw [← pow_succ] at hγb; exact hγb j)
      refine le_trans h1 (pow_le_pow_right' hM1 ?_)
      have := Nat.pow_le_pow_right (by omega : 0 < D) (Finset.mem_range.1 hj).le
      change D ^ j * 2 ≤ 2 * D ^ m
      omega
    calc _ ≤ M * (M⁻¹ * M ^ (2 * D ^ m)) := mul_le_mul_right (Valuation.map_sum_le _ hle) _
      _ = _ := mul_inv_cancel_left₀ hM0 _
  have hup := nc_upper_iter ψ V M hM1 hc b _ (2 * D ^ m)
    (by have := Nat.one_le_pow m D (by omega); omega) hsum
  rw [← hy] at hup
  have hlow := hstrict m (hinvt m)
  have h1 : M * M ^ (1 + K * D ^ m) < M * (M ^ (D ^ m) * v (f^[m] y)) := by
    rw [mul_comm M, mul_comm M]; exact nc_mul_lt hlow hM0
  have h2 : M * (M ^ (D ^ m) * v (f^[m] y)) ≤ M ^ (D ^ m + D ^ b * (2 * D ^ m)) := by
    rw [pow_add, mul_left_comm]; exact mul_le_mul_right hup _
  have h3 : M ^ (D ^ m + D ^ b * (2 * D ^ m)) ≤ M * M ^ (1 + K * D ^ m) := by
    rw [← pow_succ']
    refine pow_le_pow_right' hM1 ?_
    have e1 : D ^ b * (2 * D ^ m) = 2 * (D ^ b * D ^ m) := by ring
    have e2 : K * D ^ m = 3 * (D ^ b * D ^ m) + 2 * D ^ m := by rw [hKdef]; ring
    rw [e1, e2]; omega
  exact absurd (lt_of_lt_of_le h1 (le_trans h2 h3)) (lt_irrefl _)

end Val

end

end DenisAxSchanuel
