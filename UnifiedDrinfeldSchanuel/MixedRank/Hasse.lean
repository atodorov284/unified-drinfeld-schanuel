module

public import UnifiedDrinfeldSchanuel.MixedRank.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Hasse hyperderivative API (leaf statements P1a–P1e)

Frozen leaf statements for the Taylor/Hasse derivative layer. Do not change signatures without a
review entry in `goals/carlitz-ax-schanuel-phase-b/README.md` §8.
-/

namespace CarlitzAxSchanuelB

open Polynomial
open scoped PowerSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The constant term of `taylorPoly P` is `P(θ)` in `RatFunc Fq`. -/
private lemma constantCoeff_taylorPoly (P : Polynomial Fq) :
    PowerSeries.constantCoeff (taylorPoly (Fq := Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) P := by
  induction P using Polynomial.induction_on with
  | C a => simp [taylorPoly]
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
      simp [taylorPoly, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow,
        ← Polynomial.C_mul_X_pow_eq_monomial]

/-- **P1a.** `taylorHom` extends `taylorPoly` from polynomials. -/
theorem taylorHom_algebraMap (P : Polynomial Fq) :
    taylorHom (Fq := Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      taylorPoly (Fq := Fq) P := by
  unfold taylorHom
  exact IsLocalization.lift_eq _ P

/-- **P1a.** `taylorHom` sends the rational variable `X = θ` to `θ + Z`. -/
theorem taylorHom_RatFunc_X :
    taylorHom (Fq := Fq) RatFunc.X =
      PowerSeries.C (RatFunc.X : RatFunc Fq) + PowerSeries.X := by
  have hX : (RatFunc.X : RatFunc Fq) =
      algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X := rfl
  conv_lhs => rw [hX]
  rw [show taylorHom (Fq := Fq)
        (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) =
      taylorPoly (Fq := Fq) Polynomial.X from by
        unfold taylorHom; exact IsLocalization.lift_eq _ Polynomial.X]
  simp [taylorPoly]

/-- **P1a.** The `0`-th Hasse derivative is the identity. -/
theorem hasseDerivRat_zero (c : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) 0 c = c := by
  unfold hasseDerivRat
  have h : (PowerSeries.constantCoeff : (RatFunc Fq)⟦X⟧ →+* RatFunc Fq).comp
      (taylorHom (Fq := Fq)) = RingHom.id (RatFunc Fq) := by
    apply IsFractionRing.ringHom_ext (A := Polynomial Fq)
    intro P
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [show taylorHom (Fq := Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      taylorPoly (Fq := Fq) P from by unfold taylorHom; exact IsLocalization.lift_eq _ P]
    exact constantCoeff_taylorPoly P
  have := congrArg (fun f : RatFunc Fq →+* RatFunc Fq => f c) h
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using this

/-- **P1a.** Additivity of Hasse derivatives. -/
theorem hasseDerivRat_add (j : ℕ) (c d : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (c + d) =
      hasseDerivRat (Fq := Fq) j c + hasseDerivRat (Fq := Fq) j d := by
  unfold hasseDerivRat
  rw [map_add]
  rfl

/-- **P1a.** Negation and subtraction. -/
theorem hasseDerivRat_neg (j : ℕ) (c : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (-c) = -hasseDerivRat (Fq := Fq) j c := by
  unfold hasseDerivRat
  rw [map_neg]
  rfl

theorem hasseDerivRat_sub (j : ℕ) (c d : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (c - d) =
      hasseDerivRat (Fq := Fq) j c - hasseDerivRat (Fq := Fq) j d := by
  unfold hasseDerivRat
  rw [map_sub]
  rfl

/-- **P1a.** Hasse derivative of `1` in positive order is zero. -/
theorem hasseDerivRat_one_of_pos {j : ℕ} (hj : 0 < j) :
    hasseDerivRat (Fq := Fq) j 1 = 0 := by
  unfold hasseDerivRat
  rw [map_one, PowerSeries.coeff_one]
  simp [hj.ne']

/-- Reindex a sum over functions `Fin n → Fin (M+1)` with total `m` as a sum over
`Fin n → Fin (m+1)` via `Fin.castLE`. -/
private lemma sum_fun_castLE_filter {α : Type*} [AddCommMonoid α] [CommMonoid α] {n m M : ℕ} (hm : m ≤ M)
    (h : Fin (M + 1) → α) :
    (∑ f : Fin n → Fin (M + 1),
      (if (∑ i, (f i : ℕ)) = m then ∏ i, h (f i) else 0)) =
    (∑ e : Fin n → Fin (m + 1),
      (if (∑ i, (e i : ℕ)) = m then ∏ i, h (Fin.castLE (Nat.succ_le_succ hm) (e i)) else 0)) := by
  classical
  let P : (Fin n → Fin (M + 1)) → Prop := fun f => (∑ i, (f i : ℕ)) = m
  let Q : (Fin n → Fin (m + 1)) → Prop := fun e => (∑ i, (e i : ℕ)) = m
  have hL : (∑ f : Fin n → Fin (M + 1),
      (if P f then ∏ i, h (f i) else 0)) =
      ∑ f ∈ Finset.univ.filter P, ∏ i, h (f i) := by
    rw [Finset.sum_filter]
  have hR : (∑ e : Fin n → Fin (m + 1),
      (if Q e then ∏ i, h (Fin.castLE (Nat.succ_le_succ hm) (e i)) else 0)) =
      ∑ e ∈ Finset.univ.filter Q, ∏ i, h (Fin.castLE (Nat.succ_le_succ hm) (e i)) := by
    rw [Finset.sum_filter]
  rw [hL, hR]
  symm
  refine Finset.sum_bij
    (fun e _ => fun k => Fin.castLE (Nat.succ_le_succ hm) (e k)) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum : (∑ i, (((fun k => Fin.castLE (Nat.succ_le_succ hm) (e k)) i : Fin (M + 1)) : ℕ)) =
        ∑ i, (e i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Fin.val_castLE _ _
    dsimp only [P]
    rw [hsum]
    exact he.2
  · intro e1 _ e2 _ heq
    funext k
    apply Fin.ext
    have hk := congrFun heq k
    have hval : (e1 k).val = (e2 k).val := by
      simpa using congrArg Fin.val hk
    exact hval
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hsum := hf.2
    have hle_k : ∀ k, (f k : ℕ) ≤ m := by
      intro k
      have hbound : (f k : ℕ) ≤ ∑ i, (f i : ℕ) :=
        Finset.single_le_sum (f := fun i => (f i : ℕ)) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ k)
      omega
    let e : Fin n → Fin (m + 1) := fun k => ⟨(f k).val, by have := hle_k k; omega⟩
    refine ⟨e, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum_e : (∑ i, (e i : ℕ)) = ∑ i, (f i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl
      exact hsum_e.trans hsum
    · funext k
      apply Fin.ext
      rfl
  · intro e _
    rfl

/-- **P1b.** Hasse--Leibniz rule on `RatFunc Fq`. -/
theorem hasseDerivRat_mul (j : ℕ) (c d : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (c * d) =
      ∑ i ∈ Finset.range (j + 1),
        hasseDerivRat (Fq := Fq) i c * hasseDerivRat (Fq := Fq) (j - i) d := by
  unfold hasseDerivRat
  rw [map_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **P1b.** Power rule for a natural power, derived from the Leibniz rule. -/
theorem hasseDerivRat_pow (j : ℕ) (c : RatFunc Fq) (n : ℕ) :
    hasseDerivRat (Fq := Fq) j (c ^ n) =
      ∑ e : Fin n → Fin (j + 1),
        if (∑ i, (e i : ℕ)) = j then
          (Finset.univ : Finset (Fin n)).prod
            (fun i => hasseDerivRat (Fq := Fq) (e i : ℕ) c)
        else 0 := by

  classical
  have hmain : ∀ n j : ℕ,
      hasseDerivRat (Fq := Fq) j (c ^ n) =
        ∑ e : Fin n → Fin (j + 1),
          if (∑ i, (e i : ℕ)) = j then
            (Finset.univ : Finset (Fin n)).prod
              (fun i => hasseDerivRat (Fq := Fq) (e i : ℕ) c)
          else 0 := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [pow_zero]
      by_cases hj : j = 0
      · subst hj
        rw [hasseDerivRat_zero]
        -- RHS sum over unique function Fin 0 -> Fin 1
        rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
        · simp
        · intro e _ hne
          exfalso
          apply hne
          funext i
          exact i.elim0
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [hasseDerivRat_one_of_pos (Nat.pos_of_ne_zero hj)]
        symm
        apply Finset.sum_eq_zero
        intro e _
        have hsum0 : (∑ i : Fin 0, (e i : ℕ)) = 0 := by simp
        rw [hsum0]
        have hj0 : 0 ≠ j := by omega
        simp [hj0]
    | succ n ih =>
      intro j
      rw [pow_succ, hasseDerivRat_mul]
      -- LHS now Leibniz sum
      have hcast : ∀ i : ℕ, i ≤ j →
          (∑ e : Fin n → Fin (i + 1),
            if (∑ k, (e k : ℕ)) = i then
              (Finset.univ : Finset (Fin n)).prod
                (fun k => hasseDerivRat (Fq := Fq) (e k : ℕ) c)
            else 0) =
          ∑ f : Fin n → Fin (j + 1),
            if (∑ k, (f k : ℕ)) = i then
              (Finset.univ : Finset (Fin n)).prod
                (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
            else 0 := by
        intro i hij
        calc (∑ e : Fin n → Fin (i + 1),
              if (∑ k, (e k : ℕ)) = i then
                (Finset.univ : Finset (Fin n)).prod
                  (fun k => hasseDerivRat (Fq := Fq) (e k : ℕ) c)
              else 0)
            = (∑ e : Fin n → Fin (i + 1),
              if (∑ k, (e k : ℕ)) = i then
                (Finset.univ : Finset (Fin n)).prod
                  (fun k => hasseDerivRat (Fq := Fq)
                    (((Fin.castLE (Nat.succ_le_succ hij) (e k)) : Fin (j + 1)) : ℕ) c)
              else 0) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              simp only [Fin.val_castLE]
          _ = _ := (sum_fun_castLE_filter (n := n) (m := i) (M := j) hij
              (fun k : Fin (j + 1) => hasseDerivRat (Fq := Fq) (k : ℕ) c)).symm
      have hL : (∑ i ∈ Finset.range (j + 1),
          hasseDerivRat (Fq := Fq) i (c ^ n) * hasseDerivRat (Fq := Fq) (j - i) c) =
          ∑ i ∈ Finset.range (j + 1),
            hasseDerivRat (Fq := Fq) (j - i) c *
              (∑ f : Fin n → Fin (j + 1),
                if (∑ k, (f k : ℕ)) = i then
                  (Finset.univ : Finset (Fin n)).prod
                    (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
                else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i, hcast i hij]
        ring
      rw [hL]
      -- push scalar inside and swap sums
      have hpush : (∑ i ∈ Finset.range (j + 1),
            hasseDerivRat (Fq := Fq) (j - i) c *
              (∑ f : Fin n → Fin (j + 1),
                if (∑ k, (f k : ℕ)) = i then
                  (Finset.univ : Finset (Fin n)).prod
                    (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
                else 0)) =
          ∑ i ∈ Finset.range (j + 1),
            ∑ f : Fin n → Fin (j + 1),
              hasseDerivRat (Fq := Fq) (j - i) c *
                (if (∑ k, (f k : ℕ)) = i then
                  (Finset.univ : Finset (Fin n)).prod
                    (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
                else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hpush, Finset.sum_comm]
      -- simplify inner i sum for each f
      have hinner : ∀ f : Fin n → Fin (j + 1),
          (∑ i ∈ Finset.range (j + 1),
            hasseDerivRat (Fq := Fq) (j - i) c *
              (if (∑ k, (f k : ℕ)) = i then
                (Finset.univ : Finset (Fin n)).prod
                  (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
              else 0)) =
          if (∑ k, (f k : ℕ)) ≤ j then
            hasseDerivRat (Fq := Fq) (j - (∑ k, (f k : ℕ))) c *
              (Finset.univ : Finset (Fin n)).prod
                (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
          else 0 := by
        intro f
        set s := ∑ k, (f k : ℕ) with hsdef
        by_cases hs : s ≤ j
        · rw [if_pos hs]
          rw [Finset.sum_eq_single s]
          · simp
          · intro i hi hne
            have hne' : s ≠ i := Ne.symm hne
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hnot
        · rw [if_neg hs]
          apply Finset.sum_eq_zero
          intro i hi
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hne : s ≠ i := by omega
          simp [hne]
      simp_rw [hinner]
      -- RHS split by consEquiv
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (j + 1)))]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        Fin.sum_cons, Fin.prod_univ_succ]
      -- simplify inner a sum
      have hinner_a : ∀ f : Fin n → Fin (j + 1),
          (∑ a : Fin (j + 1),
            if (a : ℕ) + (∑ k, (f k : ℕ)) = j then
              hasseDerivRat (Fq := Fq) (a : ℕ) c *
                (Finset.univ : Finset (Fin n)).prod
                  (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
            else 0) =
          if (∑ k, (f k : ℕ)) ≤ j then
            hasseDerivRat (Fq := Fq) (j - (∑ k, (f k : ℕ))) c *
              (Finset.univ : Finset (Fin n)).prod
                (fun k => hasseDerivRat (Fq := Fq) (f k : ℕ) c)
          else 0 := by
        intro f
        set s := ∑ k, (f k : ℕ) with hsdef
        by_cases hs : s ≤ j
        · rw [if_pos hs]
          let a0 : Fin (j + 1) := ⟨j - s, by omega⟩
          rw [Finset.sum_eq_single a0]
          · have hval : (a0 : ℕ) = j - s := rfl
            have hsum : (a0 : ℕ) + s = j := by rw [hval]; exact Nat.sub_add_cancel hs
            simp only [hsum, if_true]
            rw [hval]
          · intro a _ hne
            have hnot : (a : ℕ) + s ≠ j := by
              intro h
              apply hne
              apply Fin.ext
              have : (a : ℕ) ≤ j := Nat.lt_succ_iff.mp a.2
              dsimp only [a0]
              omega
            simp [hnot]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · rw [if_neg hs]
          apply Finset.sum_eq_zero
          intro a _
          have hnot : (a : ℕ) + s ≠ j := by
            have : (a : ℕ) ≤ j := Nat.lt_succ_iff.mp a.2
            omega
          simp [hnot]
      have hsum_cons : ∀ (a : Fin (j + 1)) (f : Fin n → Fin (j + 1)),
          (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ : Fin (n + 1) => Fin (j + 1)) a f i) : ℕ)) =
            (a : ℕ) + ∑ i : Fin n, (f i : ℕ) := by
        intro a f
        rw [Fin.sum_univ_succ]
        simp [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hsum_cons, hinner_a]
  exact hmain n j

/-- Evaluation of a mapped polynomial at `θ = X` is its image in `RatFunc Fq`. -/
private lemma eval_map_taylor (Q : Polynomial Fq) :
    (Q.map (algebraMap Fq (RatFunc Fq))).eval (RatFunc.X : RatFunc Fq) =
      algebraMap (Polynomial Fq) (RatFunc Fq) Q := by
  induction Q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n a => simp [map_pow, map_mul]

/-- `taylorPoly` agrees with the coercion of the polynomial Taylor expansion at `θ`. -/
private lemma taylorPoly_eq_coe_taylor (P : Polynomial Fq) :
    taylorPoly (Fq := Fq) P =
      ((Polynomial.taylor (RatFunc.X : RatFunc Fq)
          (P.map (algebraMap Fq (RatFunc Fq)))) :
        PowerSeries (RatFunc Fq)) := by
  induction P using Polynomial.induction_on with
  | C a => simp [taylorPoly]
  | add p q hp hq =>
      rw [map_add, Polynomial.map_add,
        LinearMap.map_add (Polynomial.taylor (RatFunc.X : RatFunc Fq)),
        Polynomial.coe_add, hp, hq]
  | monomial n a =>
      simp [taylorPoly, Polynomial.taylor_apply, map_pow, map_mul, add_comm]

/-- **P1c.** Compatibility with polynomial Hasse derivatives:
`∂^{[j]}` of an embedded polynomial is the embedded `Polynomial.hasseDeriv j`. -/
theorem hasseDerivRat_algebraMap_poly (j : ℕ) (P : Polynomial Fq) :
    hasseDerivRat (Fq := Fq) j (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.hasseDeriv (R := Fq) j P) := by
  rw [hasseDerivRat, taylorHom_algebraMap, taylorPoly_eq_coe_taylor]
  rw [Polynomial.coeff_coe, Polynomial.taylor_coeff, Polynomial.hasseDeriv_map]
  exact eval_map_taylor _

/-- **P1c.** In particular `∂^{[0]}` and `∂^{[1]}` of an embedded polynomial. -/
theorem hasseDerivRat_algebraMap_poly_zero (P : Polynomial Fq) :
    hasseDerivRat (Fq := Fq) 0 (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) P := by
  simpa using hasseDerivRat_algebraMap_poly (Fq := Fq) 0 P

theorem hasseDerivRat_algebraMap_poly_one (P : Polynomial Fq) :
    hasseDerivRat (Fq := Fq) 1 (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.derivative P) := by
  simpa using hasseDerivRat_algebraMap_poly (Fq := Fq) 1 P

/-- **P1d.** Recurrence for the Hasse derivatives of the inverse of a polynomial:
from `Q · Q⁻¹ = 1`, for `j > 0`,
`∂^{[j]}(Q⁻¹) = −Q⁻¹ · Σ_{i<j} ∂^{[j−i]}Q · ∂^{[i]}(Q⁻¹)`. -/
theorem hasseDerivRat_inv_poly_recurrence (Q : Polynomial Fq) (hQ : Q ≠ 0) {j : ℕ} (hj : 0 < j) :
    hasseDerivRat (Fq := Fq) j (algebraMap (Polynomial Fq) (RatFunc Fq) Q)⁻¹ =
      -(algebraMap (Polynomial Fq) (RatFunc Fq) Q)⁻¹ *
        ∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) (algebraMap (Polynomial Fq) (RatFunc Fq) Q) *
            hasseDerivRat (Fq := Fq) i (algebraMap (Polynomial Fq) (RatFunc Fq) Q)⁻¹ := by
  set A : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) Q with hA
  have hA0 : A ≠ 0 := by
    rw [hA]
    exact (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
      (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ
  have hmul : ∑ i ∈ Finset.range (j + 1),
      hasseDerivRat (Fq := Fq) i A * hasseDerivRat (Fq := Fq) (j - i) A⁻¹ = 0 := by
    have h := hasseDerivRat_mul (Fq := Fq) j A A⁻¹
    rw [mul_inv_cancel₀ hA0, hasseDerivRat_one_of_pos hj] at h
    exact h.symm
  have hsplit :
      ∑ i ∈ Finset.range (j + 1),
          hasseDerivRat (Fq := Fq) i A * hasseDerivRat (Fq := Fq) (j - i) A⁻¹ =
        (∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (i + 1) A *
            hasseDerivRat (Fq := Fq) (j - (i + 1)) A⁻¹) +
        A * hasseDerivRat (Fq := Fq) j A⁻¹ := by
    rw [Finset.sum_range_succ'
      (fun i => hasseDerivRat (Fq := Fq) i A * hasseDerivRat (Fq := Fq) (j - i) A⁻¹) j]
    congr 1
    simp [hasseDerivRat_zero]
  have hre :
      ∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (i + 1) A *
            hasseDerivRat (Fq := Fq) (j - (i + 1)) A⁻¹ =
        ∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹ := by
    trans ∑ k ∈ Finset.range j,
        hasseDerivRat (Fq := Fq) (j - (j - 1 - k)) A *
          hasseDerivRat (Fq := Fq) (j - 1 - k) A⁻¹
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < j := Finset.mem_range.mp hk
      rw [show j - (j - 1 - k) = k + 1 by omega,
        show j - 1 - k = j - (k + 1) by omega]
    · exact Finset.sum_range_reflect
        (fun k => hasseDerivRat (Fq := Fq) (j - k) A *
          hasseDerivRat (Fq := Fq) k A⁻¹) j
  have hsum0 :
      (∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹) +
        A * hasseDerivRat (Fq := Fq) j A⁻¹ = 0 := by
    rw [← hre, ← hsplit]
    exact hmul
  have hprod : A * hasseDerivRat (Fq := Fq) j A⁻¹ =
      -(∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹) :=
    eq_neg_of_add_eq_zero_right hsum0
  calc hasseDerivRat (Fq := Fq) j A⁻¹
      = A⁻¹ * (A * hasseDerivRat (Fq := Fq) j A⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ hA0, one_mul]
    _ = A⁻¹ * (-(∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹)) := by
        rw [hprod]
    _ = -(A⁻¹ * ∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹) := by
        rw [mul_neg]
    _ = -A⁻¹ * ∑ i ∈ Finset.range j,
          hasseDerivRat (Fq := Fq) (j - i) A * hasseDerivRat (Fq := Fq) i A⁻¹ := by
        rw [neg_mul]

/-- **P1d.** Numerator of the `b`-th Hasse derivative of `D⁻¹`:
`N_b = D^{b+1} · ∂^{[b]}(D⁻¹)`. -/
noncomputable def hasseNumerator (b : ℕ) (D : RatFunc Fq) : RatFunc Fq :=
  D ^ (b + 1) * hasseDerivRat (Fq := Fq) b D⁻¹

/-- **P1d.** Denominator formula for `hasseNumerator`. -/
theorem hasseDerivRat_inv_eq_numerator_div (b : ℕ) (D : RatFunc Fq) (hD : D ≠ 0) :
    hasseDerivRat (Fq := Fq) b D⁻¹ =
      hasseNumerator (Fq := Fq) b D / D ^ (b + 1) := by
  unfold hasseNumerator
  exact (mul_div_cancel_left₀ _ (pow_ne_zero (b + 1) hD)).symm

/-- **P1d.** For an embedded polynomial `Q`, `hasseNumerator b (algebraMap Q)` is the image of a
polynomial of degree at most `b * natDegree Q`. -/
theorem exists_poly_hasseNumerator (b : ℕ) (Q : Polynomial Fq) :
    ∃ N : Polynomial Fq,
      hasseNumerator (Fq := Fq) b (algebraMap (Polynomial Fq) (RatFunc Fq) Q) =
        algebraMap (Polynomial Fq) (RatFunc Fq) N ∧
      N.natDegree ≤ b * Q.natDegree := by
  classical
  by_cases hQ : Q = 0
  · subst hQ
    refine ⟨0, ?_, ?_⟩
    · simp [hasseNumerator]
    · simp
  · set A : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) Q with hA
    have hA0 : A ≠ 0 := by
      rw [hA]
      exact (map_ne_zero_iff (algebraMap (Polynomial Fq) (RatFunc Fq))
        (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hQ
    have hmain : ∀ n : ℕ, ∃ N : Polynomial Fq,
        hasseNumerator (Fq := Fq) n A =
          algebraMap (Polynomial Fq) (RatFunc Fq) N ∧
        N.natDegree ≤ n * Q.natDegree := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | b
        · refine ⟨1, ?_, ?_⟩
          · rw [hasseNumerator, zero_add, pow_one, hasseDerivRat_zero, map_one]
            exact mul_inv_cancel₀ hA0
          · rw [Polynomial.natDegree_one]
            simp
        · let Ni : ℕ → Polynomial Fq := fun i =>
            if h : i < b + 1 then Classical.choose (ih i h) else 0
          have hNi : ∀ i (h : i < b + 1),
              hasseNumerator (Fq := Fq) i A =
                algebraMap (Polynomial Fq) (RatFunc Fq) (Ni i) := by
            intro i h
            simp only [Ni, dif_pos h]
            exact (Classical.choose_spec (ih i h)).1
          have hNi_deg : ∀ i (h : i < b + 1),
              (Ni i).natDegree ≤ i * Q.natDegree := by
            intro i h
            simp only [Ni, dif_pos h]
            exact (Classical.choose_spec (ih i h)).2
          let N : Polynomial Fq := -∑ i ∈ Finset.range (b + 1),
            Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q * Ni i
          have hrec' : hasseDerivRat (Fq := Fq) (b + 1) A⁻¹ =
              -A⁻¹ * ∑ i ∈ Finset.range (b + 1),
                hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                  hasseDerivRat (Fq := Fq) i A⁻¹ := by
            exact hasseDerivRat_inv_poly_recurrence Q hQ (j := b + 1) (Nat.succ_pos b)
          have hsummand : ∀ i ∈ Finset.range (b + 1),
              algebraMap (Polynomial Fq) (RatFunc Fq)
                  (Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q * Ni i) =
                A ^ (b + 1) *
                  (hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                    hasseDerivRat (Fq := Fq) i A⁻¹) := by
            intro i hi
            have hib : i < b + 1 := Finset.mem_range.mp hi
            rw [map_mul, map_mul, map_pow]
            rw [← hasseDerivRat_algebraMap_poly (Fq := Fq) (b + 1 - i) Q]
            rw [← hNi i hib]
            simp only [hasseNumerator]
            rw [← hA]
            have hp : A ^ (b - i) * A ^ (i + 1) = A ^ (b + 1) := by
              rw [← pow_add, show b - i + (i + 1) = b + 1 by omega]
            calc A ^ (b - i) * hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                  (A ^ (i + 1) * hasseDerivRat (Fq := Fq) i A⁻¹)
                = (A ^ (b - i) * A ^ (i + 1)) *
                    (hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                      hasseDerivRat (Fq := Fq) i A⁻¹) := by ring
              _ = A ^ (b + 1) *
                    (hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                      hasseDerivRat (Fq := Fq) i A⁻¹) := by rw [hp]
          have hN_eq : hasseNumerator (Fq := Fq) (b + 1) A =
              algebraMap (Polynomial Fq) (RatFunc Fq) N := by
            rw [hasseNumerator, hrec']
            have hL : A ^ (b + 1 + 1) *
                (-A⁻¹ * ∑ i ∈ Finset.range (b + 1),
                  hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                    hasseDerivRat (Fq := Fq) i A⁻¹) =
                -(A ^ (b + 1) * ∑ i ∈ Finset.range (b + 1),
                  hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                    hasseDerivRat (Fq := Fq) i A⁻¹) := by
              rw [neg_mul, mul_neg]
              congr 1
              calc A ^ (b + 1 + 1) *
                    (A⁻¹ * ∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹)
                  = (A ^ (b + 1) * A) *
                    (A⁻¹ * ∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹) := by rw [pow_succ]
                _ = A ^ (b + 1) *
                    (A * (A⁻¹ * ∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹)) := by rw [mul_assoc]
                _ = A ^ (b + 1) *
                    ((A * A⁻¹) * ∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹) := by
                    rw [← mul_assoc A A⁻¹ (∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹)]
                _ = A ^ (b + 1) * ∑ i ∈ Finset.range (b + 1),
                      hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                        hasseDerivRat (Fq := Fq) i A⁻¹ := by
                    rw [mul_inv_cancel₀ hA0, one_mul]
            have hR : algebraMap (Polynomial Fq) (RatFunc Fq) N =
                -(A ^ (b + 1) * ∑ i ∈ Finset.range (b + 1),
                  hasseDerivRat (Fq := Fq) (b + 1 - i) A *
                    hasseDerivRat (Fq := Fq) i A⁻¹) := by
              dsimp only [N]
              rw [map_neg, map_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hsummand i hi]
            rw [hL]
            exact hR.symm
          refine ⟨N, hN_eq, ?_⟩
          have hterm : ∀ i ∈ Finset.range (b + 1),
              (Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q * Ni i).natDegree ≤
                (b + 1) * Q.natDegree := by
            intro i hi
            have hib : i < b + 1 := Finset.mem_range.mp hi
            have hile : i ≤ b := by omega
            calc (Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q * Ni i).natDegree
                ≤ (Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q).natDegree +
                    (Ni i).natDegree := Polynomial.natDegree_mul_le
              _ ≤ ((Q ^ (b - i)).natDegree +
                    (Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q).natDegree) +
                    (Ni i).natDegree := by
                  have h2 := Polynomial.natDegree_mul_le (p := Q ^ (b - i))
                    (q := Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q)
                  exact add_le_add h2 le_rfl
              _ ≤ ((b - i) * Q.natDegree + Q.natDegree) + i * Q.natDegree := by
                  have h3 := Polynomial.natDegree_pow_le (p := Q) (n := b - i)
                  have h4 := (Polynomial.natDegree_hasseDeriv_le Q (b + 1 - i)).trans
                    (Nat.sub_le Q.natDegree (b + 1 - i))
                  have h5 := hNi_deg i hib
                  exact add_le_add (add_le_add h3 h4) h5
              _ = (b + 1) * Q.natDegree := by
                  have hbi : b - i + 1 + i = b + 1 := by omega
                  have halg : ((b - i) * Q.natDegree + Q.natDegree) + i * Q.natDegree =
                      ((b - i) + 1 + i) * Q.natDegree := by ring
                  rw [halg, hbi]
          dsimp only [N]
          rw [Polynomial.natDegree_neg]
          exact Polynomial.natDegree_sum_le_of_forall_le (Finset.range (b + 1))
            (fun i => Q ^ (b - i) * Polynomial.hasseDeriv (R := Fq) (b + 1 - i) Q * Ni i)
            hterm
    exact hmain b

/-- Coefficient of a `p^m`-th power of a power series in characteristic `p` (Freshman's dream):
only exponents divisible by `p^m` survive. -/
private lemma coeff_pow_prime_pow (p m : ℕ) [Fact p.Prime] [CharP Fq p]
    (j : ℕ) (g : (RatFunc Fq)⟦X⟧) :
    (g ^ (p ^ m)).coeff j =
      if p ^ m ∣ j then (g.coeff (j / p ^ m)) ^ (p ^ m) else 0 := by
  classical
  have hp : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
  have hcoeff := congrArg (fun h : (RatFunc Fq)⟦X⟧ => h.coeff j)
    (PowerSeries.map_iterateFrobenius_expand (R := RatFunc Fq) p hp g m)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, iterateFrobenius_def] at hcoeff
  rw [hcoeff.symm]
  split_ifs with h
  · rfl
  · exact zero_pow (pow_ne_zero m hp)

/-- **P1e.** Hasse derivatives of Frobenius powers: `∂^{[j]}(f^{p^m})` is zero unless `p^m ∣ j`,
in which case it is `(∂^{[j/p^m]} f)^{p^m}`. -/
theorem hasseDerivRat_frobenius_pow (p m : ℕ) [Fact p.Prime] [CharP Fq p]
    (j : ℕ) (f : RatFunc Fq) :
    hasseDerivRat (Fq := Fq) j (f ^ (p ^ m)) =
      if p ^ m ∣ j then (hasseDerivRat (Fq := Fq) (j / p ^ m) f) ^ (p ^ m) else 0 := by
  unfold hasseDerivRat
  rw [map_pow]
  exact coeff_pow_prime_pow (Fq := Fq) p m j (taylorHom (Fq := Fq) f)

end CarlitzAxSchanuelB
