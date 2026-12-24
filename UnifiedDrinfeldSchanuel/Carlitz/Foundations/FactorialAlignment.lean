module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! Factorial splitting and shared polynomial denominators for aligned Frobenius powers. -/

namespace Carlitz

open Polynomial BigOperators Finset

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Frobenius identity in a finite field: `(a - b)^(q^m) = a^(q^m) - b^(q^m)`. -/
lemma sub_pow_card_pow (a b : Polynomial Fq) (m : ℕ) :
    (a - b) ^ ((Fintype.card Fq) ^ m) = a ^ ((Fintype.card Fq) ^ m) - b ^ ((Fintype.card Fq) ^ m) := by
  classical
  let p := ringChar Fq
  have hp : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  rcases FiniteField.card Fq p with ⟨n, _hp', hn⟩
  have hncard : Fintype.card Fq = p ^ (n : ℕ) := by exact_mod_cast hn
  simp only [hncard]
  rw [← _root_.pow_mul]
  let _ : ExpChar (Polynomial Fq) p := ExpChar.prime hp.out
  simpa using (sub_pow_expChar_pow (R := Polynomial Fq) a b (p := p) (n := (n : ℕ) * m))

/-- Evaluation of `K_r` at `T_h = X^(q^h)` gives the product used in note_15 (4). -/
noncomputable def Kr_eval (Fq : Type*) [Field Fq] [Fintype Fq] (r h : ℕ) : Polynomial Fq :=
  ∏ i ∈ Finset.range r, (Tpow Fq h - Polynomial.X ^ (q Fq ^ i))

lemma Kr_eval_eq (r h : ℕ) :
    Kr_eval Fq r h = ∏ i ∈ Finset.range r, (Tpow Fq h - Polynomial.X ^ (q Fq ^ i)) := rfl

/-- The factor computed by the finite product is evaluation of the kernel. -/
theorem eval_K (r h : ℕ) : (K Fq r).eval (Tpow Fq h) = Kr_eval Fq r h := by
  simp [K, Kr_eval, Polynomial.eval_prod]

/-- Core factorial identity (note_15 eq. (factorial formula)):
`D_h = D_{h-r}^{q^r} * K_r(T_h)` for `r ≤ h`. -/
lemma bracket_frobenius (m r : ℕ) :
    (bracket Fq m) ^ ((q Fq) ^ r) = Tpow Fq (m + r) - Polynomial.X ^ ((q Fq) ^ r) := by
  -- [m]^(q^r) = (X^(q^m) - X)^(q^r) = X^(q^(m+r)) - X^(q^r)
  simp only [bracket, q, Tpow]
  -- use sub_pow_card_pow style? but we have q Fq = Fintype.card Fq
  have hsub := sub_pow_card_pow (Fq := Fq) (a := Polynomial.X ^ (Fintype.card Fq ^ m)) (b := Polynomial.X) r
  -- hsub : (X^(card^m) - X)^(card^r) = (X^(card^m))^(card^r) - X^(card^r)
  -- also (X^(card^m))^(card^r) = X^(card^m * card^r) = X^(card^(m+r))
  simpa [pow_mul, ← pow_add, ← pow_mul, Nat.add_comm] using hsub

theorem D_factorial_identity (h r : ℕ) (hr : r ≤ h) :
    D (Fq := Fq) h = (D (Fq := Fq) (h - r)) ^ ((q Fq) ^ r) * Kr_eval Fq r h := by
  induction r with
  | zero =>
      simp [Kr_eval, q]
  | succ r ih =>
      have hr' : r ≤ h := Nat.le_of_succ_le hr
      have ih' := ih hr'
      have hsub : h - r = (h - (r + 1)) + 1 := by omega
      -- rewrite D_{h-r}
      conv_lhs => rw [ih']
      -- D_{h-r} = bracket (h-r) * D_{h-r-1}^q
      have hDr : D (Fq := Fq) (h - r) = bracket Fq (h - r) * (D (Fq := Fq) (h - r - 1)) ^ (q Fq) := by
        -- use D_succ on m = h-r-1
        have hm : h - r - 1 + 1 = h - r := by omega
        -- D (m+1) = bracket (m+1) * D m ^ q
        simpa [hm] using (D_succ (Fq := Fq) (h - r - 1))
      rw [hDr]
      -- expand powers
      -- (bracket * D^(q))^(q^r) = bracket^(q^r) * (D^(q))^(q^r)
      simp_rw [mul_pow]
      -- (D^(q))^(q^r) = D^(q^(r+1))
      have hpow : ((D (Fq := Fq) (h - r - 1)) ^ (q Fq)) ^ ((q Fq) ^ r)
          = (D (Fq := Fq) (h - (r + 1))) ^ ((q Fq) ^ (r + 1)) := by
        have h1 : ((D (Fq := Fq) (h - r - 1)) ^ (q Fq)) ^ ((q Fq) ^ r)
            = (D (Fq := Fq) (h - r - 1)) ^ ((q Fq) * (q Fq) ^ r) := by
              rw [← pow_mul]
        have h2 : ((q Fq) * (q Fq) ^ r) = (q Fq) ^ (r + 1) := by
          simp [pow_succ, mul_comm]
        have h3 : h - r - 1 = h - (r + 1) := by omega
        rw [h1, h2, h3]
      rw [hpow]
      -- bracket (h-r)^(q^r) = Tpow h - X^(q^r)
      have hbr : (bracket Fq (h - r)) ^ ((q Fq) ^ r) = Tpow Fq h - Polynomial.X ^ ((q Fq) ^ r) := by
        have := bracket_frobenius (Fq := Fq) (m := h - r) (r := r)
        have hm : h - r + r = h := by omega
        simpa [hm] using this
      rw [hbr]
      -- Kr_eval (r+1)
      have hK : Kr_eval Fq (r + 1) h = Kr_eval Fq r h * (Tpow Fq h - Polynomial.X ^ (q Fq ^ r)) := by
        simp [Kr_eval, Finset.prod_range_succ, mul_comm]
      -- now reassociate
      rw [hK]
      ring

/-- Shared denominator property (note_15 eq. (2)):
`D_{n-r-j}^{q^(r+j)}` divides `D_n` in `Fq[X]` when indices are in range.
Stated as an existence of a polynomial multiplier. -/
theorem D_denom_divides (n r j : ℕ) (h : r + j ≤ n) :
    ∃ C : Polynomial Fq,
      D (Fq := Fq) n = C * (D (Fq := Fq) (n - r - j)) ^ ((q Fq) ^ (r + j)) := by
  -- follows from D_factorial_identity with r' = r+j
  refine ⟨Kr_eval Fq (r + j) n, ?_⟩
  have hr : r + j ≤ n := h
  have := D_factorial_identity (Fq := Fq) n (r + j) hr
  -- D_n = D_{n-(r+j)}^(q^(r+j)) * Kr_eval (r+j) n
  simpa [Nat.sub_sub, mul_comm] using this

end Carlitz
