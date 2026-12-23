module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Layer L0: skew power series `C⟦τ⟧` and skew Laurent series `C((τ))`

Goal document `goals/carlitz-ax-schanuel/README.md`, tasks L0.1–L0.3 (ms §1–2, "Use the ring
`R = C[τ]` …").

`SkewSeries C p` is `C⟦τ⟧` with `τ · c = c^p · τ`, so
`(Σ aᵢ τ^i)(Σ bⱼ τ^j) = Σ_n (Σ_{i+j=n} aᵢ · bⱼ^{p^i}) τ^n`.
`SkewLaurent C p` is its Ore fraction ring at the non-zero-divisors. It is a division ring by
Mathlib once `NoZeroDivisors` and `OreSet` are proved (L0.2).

**Design decisions (claude-formal, frozen):**
* The structure stores coefficients `coeff : ℕ → C`. The additive group is transferred from
  `ℕ → C`, which is why the additive axioms are already proved.
* Multiplication is the twisted convolution above. The multiplicative ring axioms are the leaf
  tasks L0.1a–L0.1e (all proved, euler).
* A "polynomial operator" (an element of `C[τ]`) is a skew series with `IsPoly`.
-/

namespace CarlitzAxSchanuel

/-- Skew power series `C⟦τ⟧` with `τ c = c^p τ`. -/
@[ext] structure SkewSeries (C : Type*) (p : ℕ) where
  /-- The coefficient of `τ^n`. -/
  coeff : ℕ → C

namespace SkewSeries

variable {C : Type*} {p : ℕ}

section Additive
variable [CommRing C]

instance : Zero (SkewSeries C p) := ⟨⟨0⟩⟩
instance : Add (SkewSeries C p) := ⟨fun a b => ⟨a.coeff + b.coeff⟩⟩
instance : Neg (SkewSeries C p) := ⟨fun a => ⟨-a.coeff⟩⟩
instance : Sub (SkewSeries C p) := ⟨fun a b => ⟨a.coeff - b.coeff⟩⟩
instance : SMul ℕ (SkewSeries C p) := ⟨fun n a => ⟨n • a.coeff⟩⟩
instance : SMul ℤ (SkewSeries C p) := ⟨fun n a => ⟨n • a.coeff⟩⟩

omit [CommRing C] in
theorem coeff_injective : Function.Injective (coeff : SkewSeries C p → ℕ → C) :=
  fun _ _ h => SkewSeries.ext h

instance : AddCommGroup (SkewSeries C p) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem coeff_zero (n : ℕ) : (0 : SkewSeries C p).coeff n = 0 := rfl
@[simp] theorem coeff_add (a b : SkewSeries C p) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n := rfl
@[simp] theorem coeff_neg (a : SkewSeries C p) (n : ℕ) : (-a).coeff n = -a.coeff n := rfl
@[simp] theorem coeff_sub (a b : SkewSeries C p) (n : ℕ) :
    (a - b).coeff n = a.coeff n - b.coeff n := rfl

end Additive

section Ring
variable [CommRing C]

/-- `1 = τ^0`. -/
instance : One (SkewSeries C p) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩

/-- Twisted convolution: `(ab)_n = Σ_{i+j=n} aᵢ bⱼ^{p^i}`. -/
instance : Mul (SkewSeries C p) :=
  ⟨fun a b => ⟨fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, a.coeff x.1 * b.coeff x.2 ^ (p ^ x.1)⟩⟩

theorem coeff_one (n : ℕ) : (1 : SkewSeries C p).coeff n = if n = 0 then 1 else 0 := rfl

theorem coeff_mul (a b : SkewSeries C p) (n : ℕ) :
    (a * b).coeff n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, a.coeff x.1 * b.coeff x.2 ^ (p ^ x.1) := rfl

variable [Fact p.Prime] [CharP C p]

omit [Fact p.Prime] [CharP C p] in
/-- Coefficient formula for the twisted convolution, written as a sum over `range (n+1)`. -/
lemma coeff_mul_range {a b : SkewSeries C p} {n : ℕ} :
    (a * b).coeff n = ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) ^ (p ^ i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j ^ (p ^ i)) n

/-- The Frobenius power of a finite sum is the sum of the Frobenius powers. -/
lemma sum_pow_prime_pow {ι : Type*} (s : Finset ι) (f : ι → C) (k : ℕ) :
    (∑ x ∈ s, f x) ^ (p ^ k) = ∑ x ∈ s, (f x) ^ (p ^ k) := by
  rw [← iterateFrobenius_def p k, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [iterateFrobenius_def]

omit [Fact p.Prime] [CharP C p] in
/-- Reindexing a triangular double sum: first summing over `x ≤ n` and `i ≤ x` is the same as
summing over the lower index `i ≤ n` and the gap `j ≤ n - i`. -/
lemma sum_range_sum_range_eq {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → M) :
    (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (x + 1), F x i) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have htarget : (∑ i ∈ Finset.range (n + 1 + 1), ∑ j ∈ Finset.range (n + 1 - i + 1), F (i + j) i)
          = (∑ i ∈ Finset.range (n + 1),
              ((∑ j ∈ Finset.range (n - i + 1), F (i + j) i) + F (n + 1) i))
            + F (n + 1) (n + 1) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          rw [show n + 1 - i + 1 = (n - i + 1) + 1 by omega]
          rw [Finset.sum_range_succ]
          congr 1
          rw [show i + (n - i + 1) = n + 1 by omega]
        · rw [show n + 1 - (n + 1) = 0 by omega]
          simp
      calc
        (∑ x ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range (x + 1), F x i)
            = (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (x + 1), F x i)
                + ∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i := by
              rw [Finset.sum_range_succ]
        _ = (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i)
                + ∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i := by rw [ih]
        _ = (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1), F (i + j) i)
                + ((∑ i ∈ Finset.range (n + 1), F (n + 1) i) + F (n + 1) (n + 1)) := by
              rw [show (∑ i ∈ Finset.range (n + 1 + 1), F (n + 1) i)
                    = (∑ i ∈ Finset.range (n + 1), F (n + 1) i) + F (n + 1) (n + 1) from
                  Finset.sum_range_succ (fun i => F (n + 1) i) (n + 1)]
        _ = _ := by
              rw [htarget, Finset.sum_add_distrib]
              abel

/-- Coefficientwise associativity of the twisted convolution. -/
lemma coeff_mul_assoc_coeff (a b c : SkewSeries C p) (n : ℕ) :
    ((a * b) * c).coeff n = (a * (b * c)).coeff n := by
  rw [coeff_mul_range (a := a * b) (b := c) (n := n),
      coeff_mul_range (a := a) (b := b * c) (n := n)]
  have hL : (∑ x ∈ Finset.range (n + 1), (a * b).coeff x * c.coeff (n - x) ^ (p ^ x)) =
      ∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (x + 1),
        a.coeff i * b.coeff (x - i) ^ (p ^ i) * c.coeff (n - x) ^ (p ^ x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [coeff_mul_range, Finset.sum_mul]
  have hR : (∑ i ∈ Finset.range (n + 1), a.coeff i * (b * c).coeff (n - i) ^ (p ^ i)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        a.coeff i * (b.coeff j ^ (p ^ i) * c.coeff (n - i - j) ^ (p ^ (i + j))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul_range, sum_pow_prime_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    congr 1
    rw [← pow_mul, show p ^ j * p ^ i = p ^ (i + j) by rw [mul_comm, ← Nat.pow_add]]
  rw [hL, hR, sum_range_sum_range_eq n
    (fun x i => a.coeff i * b.coeff (x - i) ^ (p ^ i) * c.coeff (n - x) ^ (p ^ x))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show i + j - i = j by omega, show n - (i + j) = n - i - j by omega]
  ring

omit [Fact p.Prime] [CharP C p] in
/-- `1` is a left identity for the twisted convolution. -/
lemma coeff_one_mul (a : SkewSeries C p) (n : ℕ) : (1 * a).coeff n = a.coeff n := by
  rw [coeff_mul_range]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
  · simp [coeff_one]
  · intro i _ hi0
    rw [coeff_one]
    simp [hi0]

omit [CharP C p] in
/-- `1` is a right identity for the twisted convolution. -/
lemma coeff_mul_one (a : SkewSeries C p) (n : ℕ) : (a * 1).coeff n = a.coeff n := by
  rw [coeff_mul_range]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp [coeff_one]
  · intro i hi hin
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hne : n - i ≠ 0 := by omega
    rw [coeff_one]
    simp [hne, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]

omit [Fact p.Prime] [CharP C p] in
/-- Left distributivity of the twisted convolution. -/
lemma coeff_add_mul (a b c : SkewSeries C p) (n : ℕ) :
    ((a + b) * c).coeff n = (a * c).coeff n + (b * c).coeff n := by
  rw [coeff_mul_range (a := a + b) (b := c) (n := n),
      coeff_mul_range (a := a) (b := c) (n := n),
      coeff_mul_range (a := b) (b := c) (n := n)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_add, add_mul]

/-- Right distributivity of the twisted convolution; uses that Frobenius is additive in
characteristic `p`. -/
lemma coeff_mul_add (a b c : SkewSeries C p) (n : ℕ) :
    (a * (b + c)).coeff n = (a * b).coeff n + (a * c).coeff n := by
  rw [coeff_mul_range (a := a) (b := b + c) (n := n),
      coeff_mul_range (a := a) (b := b) (n := n),
      coeff_mul_range (a := a) (b := c) (n := n)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_add, add_pow_char_pow, mul_add]

omit [Fact p.Prime] [CharP C p] in
/-- Zero is a left zero for the twisted convolution. -/
lemma coeff_zero_mul (c : SkewSeries C p) (n : ℕ) : (0 * c).coeff n = 0 := by
  rw [coeff_mul_range]
  simp

omit [CharP C p] in
/-- Zero is a right zero for the twisted convolution. -/
lemma coeff_mul_zero (a : SkewSeries C p) (n : ℕ) : (a * 0).coeff n = 0 := by
  rw [coeff_mul_range]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_zero, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero), mul_zero]

omit [Fact p.Prime] [CharP C p] in
/-- The natural number `0` embeds as the zero series. -/
lemma natCast_zero :
    (⟨fun m : ℕ => if m = 0 then ((0 : ℕ) : C) else 0⟩ : SkewSeries C p) = 0 := by
  ext m; simp

omit [Fact p.Prime] [CharP C p] in
/-- The embedding of `n+1` is the embedding of `n` plus the unit. -/
lemma natCast_succ (n : ℕ) :
    (⟨fun m : ℕ => if m = 0 then ((n + 1 : ℕ) : C) else 0⟩ : SkewSeries C p)
      = (⟨fun m : ℕ => if m = 0 then ((n : ℕ) : C) else 0⟩ + 1) := by
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [Nat.cast_succ, coeff_one]
  · simp [hm, coeff_one]

omit [Fact p.Prime] [CharP C p] in
/-- The integer embedding agrees with the natural number embedding on non-negative integers. -/
lemma intCast_ofNat (n : ℕ) :
    (⟨fun m : ℕ => if m = 0 then (((n : ℤ)) : C) else 0⟩ : SkewSeries C p)
      = ⟨fun m : ℕ => if m = 0 then ((n : ℕ) : C) else 0⟩ := by
  ext m; by_cases hm : m = 0 <;> simp [hm]

omit [Fact p.Prime] [CharP C p] in
/-- The integer embedding sends `negSucc n` to the negative of the embedding of `n+1`. -/
lemma intCast_negSucc (n : ℕ) :
    (⟨fun m : ℕ => if m = 0 then ((Int.negSucc n : ℤ) : C) else 0⟩ : SkewSeries C p)
      = -(⟨fun m : ℕ => if m = 0 then (((n + 1 : ℕ)) : C) else 0⟩ : SkewSeries C p) := by
  ext m
  by_cases hm : m = 0
  · subst hm
    simp [Int.cast_negSucc]
  · simp [hm]

/-- L0.1a–f. Ring axioms of the twisted convolution. Associativity reindexes the triple sum and
uses that `x ↦ x^{p^i}` is a ring homomorphism in characteristic `p`. -/
instance instRing : Ring (SkewSeries C p) :=
  { (inferInstance : AddCommGroup (SkewSeries C p)) with
    mul_assoc := fun a b c => by ext n; exact coeff_mul_assoc_coeff a b c n
    one_mul := fun a => by ext n; exact coeff_one_mul a n
    mul_one := fun a => by ext n; exact coeff_mul_one a n
    left_distrib := fun a b c => by
      ext n
      rw [coeff_add]
      exact coeff_mul_add a b c n
    right_distrib := fun a b c => by
      ext n
      rw [coeff_add]
      exact coeff_add_mul a b c n
    zero_mul := fun a => by ext n; exact coeff_zero_mul a n
    mul_zero := fun a => by ext n; exact coeff_mul_zero a n
    natCast := fun n => ⟨fun m => if m = 0 then (n : C) else 0⟩
    natCast_zero := natCast_zero
    natCast_succ := natCast_succ
    intCast := fun n => ⟨fun m => if m = 0 then (n : C) else 0⟩
    intCast_ofNat := intCast_ofNat
    intCast_negSucc := intCast_negSucc
  }

/-- The constant `c ∈ C` as a skew series. -/
def const (c : C) : SkewSeries C p := ⟨fun n => if n = 0 then c else 0⟩

/-- The variable `τ`. -/
def tau : SkewSeries C p := ⟨fun n => if n = 1 then 1 else 0⟩

/-- `C[τ]`: finitely many nonzero coefficients. -/
def IsPoly (a : SkewSeries C p) : Prop := ∃ N, ∀ n ≥ N, a.coeff n = 0

/-- Coefficientwise Frobenius twist `Σ aₙ τ^n ↦ Σ aₙ^{p^k} τ^n`. -/
def frobTwist (k : ℕ) (a : SkewSeries C p) : SkewSeries C p := ⟨fun n => a.coeff n ^ (p ^ k)⟩

/-- `a` has order exactly `k`: `a_k ≠ 0` and `aᵢ = 0` for `i < k`. -/
def HasOrder (a : SkewSeries C p) (k : ℕ) : Prop := a.coeff k ≠ 0 ∧ ∀ i < k, a.coeff i = 0

omit [Fact p.Prime] [CharP C p] in
/-- Coefficient of the variable `τ`. -/
lemma coeff_tau (n : ℕ) : (tau (C := C) (p := p)).coeff n = if n = 1 then 1 else 0 := rfl

/-- The coefficients of `τ^k` are concentrated at `k`. -/
lemma coeff_tau_pow (k n : ℕ) :
    (tau ^ k : SkewSeries C p).coeff n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero]
      simp [coeff_one]
  | succ k ih =>
      rw [pow_succ, coeff_mul_range]
      by_cases hnk : n = k + 1
      · subst hnk
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
        · rw [ih k, coeff_tau]
          simp
        · intro i hi hik
          rw [ih i]
          simp [hik]
      · rw [Finset.sum_eq_zero]
        · simp [hnk]
        · intro i hi
          by_cases hik : i = k
          · subst hik
            have hne : n - i ≠ 1 := by omega
            rw [ih i, coeff_tau]
            have hp0 : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
            simp [hne, zero_pow hp0]
          · rw [ih i]
            simp [hik]

omit [Fact p.Prime] [CharP C p] in
/-- Coefficient of the constant series `const c`. -/
lemma coeff_const (c : C) (n : ℕ) :
    (const (p := p) c).coeff n = if n = 0 then c else 0 := rfl

omit [Fact p.Prime] [CharP C p] in
/-- The product of two constant series is the constant series of the product. -/
lemma const_mul_const (c d : C) :
    const (p := p) c * const (p := p) d = const (p := p) (c * d) := by
  ext n
  rw [coeff_mul_range]
  by_cases hn : n = 0
  · subst hn
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr Nat.zero_lt_one)]
    · simp [coeff_const]
    · intro i hi hi0
      have hpos : 0 < i := Nat.pos_of_ne_zero hi0
      simp [coeff_const, hi0]
  · rw [Finset.sum_eq_zero]
    · simp [coeff_const, hn]
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp [coeff_const, hn]
      · simp [coeff_const, hi0]

omit [Fact p.Prime] [CharP C p] in
/-- Coefficient of a Frobenius twist. -/
lemma coeff_frobTwist (k : ℕ) (a : SkewSeries C p) (n : ℕ) :
    (frobTwist k a).coeff n = a.coeff n ^ (p ^ k) := rfl

/-- Coefficients of `τ^k · a`. -/
lemma coeff_tau_pow_mul (k : ℕ) (a : SkewSeries C p) (n : ℕ) :
    (tau ^ k * a).coeff n = if k ≤ n then a.coeff (n - k) ^ (p ^ k) else 0 := by
  rw [coeff_mul_range]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h => absurd hkn h)]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))]
    · rw [coeff_tau_pow]
      simp
    · intro i hi hik
      rw [coeff_tau_pow]
      simp [hik]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkn)]
    rw [Finset.sum_eq_zero]
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik : i ≠ k := by omega
    rw [coeff_tau_pow]
    simp [hik]

/-- Coefficients of `frobTwist k a · τ^k`. -/
lemma coeff_frobTwist_mul_tau_pow (k : ℕ) (a : SkewSeries C p) (n : ℕ) :
    (frobTwist k a * tau ^ k).coeff n = if k ≤ n then a.coeff (n - k) ^ (p ^ k) else 0 := by
  rw [coeff_mul_range]
  have hp0 : ∀ i, p ^ i ≠ 0 := fun i => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h => absurd hkn h)]
    have hmem : n - k ∈ Finset.range (n + 1) := by
      apply Finset.mem_range.mpr; omega
    rw [Finset.sum_eq_single_of_mem (n - k) hmem]
    · have hsub : n - (n - k) = k := by omega
      rw [coeff_frobTwist, coeff_tau_pow]
      simp [hsub]
    · intro i hi hine
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have htau : n - i ≠ k := by omega
      rw [coeff_tau_pow]
      simp [htau, zero_pow (hp0 i)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkn)]
    rw [Finset.sum_eq_zero]
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htau : n - i ≠ k := by omega
    rw [coeff_tau_pow]
    simp [htau, zero_pow (hp0 i)]

/-- `const` preserves `1`. -/
lemma constHom_map_one : const (C := C) (p := p) 1 = 1 := by
  ext n
  rw [coeff_const, coeff_one]

/-- `const` preserves multiplication. -/
lemma constHom_map_mul (c d : C) :
    const (p := p) (c * d) = const c * const d := by
  ext n
  rw [const_mul_const]

/-- `const` preserves `0`. -/
lemma constHom_map_zero : const (C := C) (p := p) 0 = 0 := by
  ext n
  rw [coeff_const, coeff_zero]
  split_ifs <;> rfl

/-- `const` preserves addition. -/
lemma constHom_map_add (c d : C) :
    const (p := p) (c + d) = const c + const d := by
  ext n
  change (const (p := p) (c + d)).coeff n = (const c).coeff n + (const d).coeff n
  rw [coeff_const, coeff_const, coeff_const]
  split_ifs <;> simp

/-- L0.1g. `const` is a ring homomorphism. -/
def constHom : C →+* SkewSeries C p where
  toFun := const
  map_one' := constHom_map_one
  map_mul' := constHom_map_mul
  map_zero' := constHom_map_zero
  map_add' := constHom_map_add

/-- L0.1h. Commutation rule `τ^k a = frobTwist k a · τ^k`. -/
theorem tau_pow_mul (k : ℕ) (a : SkewSeries C p) : tau ^ k * a = frobTwist k a * tau ^ k := by
  ext n
  rw [coeff_tau_pow_mul, coeff_frobTwist_mul_tau_pow]

/-- L0.1i. Coefficients of `a · τ^k` are those of `a` shifted by `k`. -/
theorem coeff_mul_tau_pow (a : SkewSeries C p) (k n : ℕ) :
    (a * tau ^ k).coeff (n + k) = a.coeff n ∧ ∀ m < k, (a * tau ^ k).coeff m = 0 := by
  constructor
  · rw [coeff_mul_range]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
    · rw [show n + k - n = k by omega, coeff_tau_pow]
      simp
    · intro i hi hin
      have hin' : i < n + k + 1 := Finset.mem_range.mp hi
      have hne : n + k - i ≠ k := by omega
      rw [coeff_tau_pow]
      simp [hne, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]
  · intro m hm
    rw [coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have hne : m - i ≠ k := by omega
    rw [coeff_tau_pow]
    simp [hne, zero_pow (pow_ne_zero i (Fact.out : p.Prime).ne_zero)]

/-- Coefficients of a right inverse, defined recursively from `a₀ bₙ = -Σ_{j<n+1} a_{j+1}
b_{n-j}^{p^{j+1}}`. -/
noncomputable def invRight {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) : ℕ → K
  | 0 => (a.coeff 0)⁻¹
  | n + 1 => -(a.coeff 0)⁻¹ * ∑ j ∈ Finset.range (n + 1),
      a.coeff (j + 1) * (invRight a ha (n - j)) ^ (p ^ (j + 1))
termination_by n => n
decreasing_by omega

omit [Fact p.Prime] [CharP C p] in
lemma invRight_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) : invRight a ha 0 = (a.coeff 0)⁻¹ := by
  rw [invRight]

omit [Fact p.Prime] [CharP C p] in
lemma invRight_succ {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) (n : ℕ) :
    invRight a ha (n + 1) = -(a.coeff 0)⁻¹ * ∑ j ∈ Finset.range (n + 1),
      a.coeff (j + 1) * (invRight a ha (n - j)) ^ (p ^ (j + 1)) := by
  rw [invRight]

omit [Fact p.Prime] [CharP C p] in
lemma coeff_mul_invRight_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) :
    (a * (⟨invRight a ha⟩ : SkewSeries K p)).coeff 0 = 1 := by
  rw [coeff_mul_range]
  simp [invRight_zero, ha]

omit [Fact p.Prime] [CharP C p] in
lemma coeff_mul_invRight_succ {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) (n : ℕ) :
    (a * (⟨invRight a ha⟩ : SkewSeries K p)).coeff (n + 1) = 0 := by
  rw [coeff_mul_range]
  have hsplit : (∑ i ∈ Finset.range (n + 1 + 1),
      a.coeff i * (⟨invRight a ha⟩ : SkewSeries K p).coeff (n + 1 - i) ^ (p ^ i))
      = a.coeff 0 * invRight a ha (n + 1)
        + ∑ j ∈ Finset.range (n + 1),
            a.coeff (j + 1) * invRight a ha (n - j) ^ (p ^ (j + 1)) := by
    rw [Finset.sum_range_succ' (f := fun i => a.coeff i * (⟨invRight a ha⟩ : SkewSeries K p).coeff (n + 1 - i) ^ (p ^ i)) (n + 1)]
    have hf0 : a.coeff 0 * (⟨invRight a ha⟩ : SkewSeries K p).coeff (n + 1 - 0) ^ (p ^ 0)
        = a.coeff 0 * invRight a ha (n + 1) := by simp
    have hfj : ∀ j ∈ Finset.range (n + 1),
        a.coeff (j + 1) * (⟨invRight a ha⟩ : SkewSeries K p).coeff (n + 1 - (j + 1)) ^ (p ^ (j + 1))
        = a.coeff (j + 1) * invRight a ha (n - j) ^ (p ^ (j + 1)) := by
      intro j _
      rw [show n + 1 - (j + 1) = n - j by omega]
    rw [hf0, Finset.sum_congr rfl hfj, add_comm]
  rw [hsplit, invRight_succ]
  field_simp
  ring

omit [Fact p.Prime] [CharP C p] in
lemma mul_invRight {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) :
    a * (⟨invRight a ha⟩ : SkewSeries K p) = 1 := by
  ext N
  cases N with
  | zero => rw [coeff_mul_invRight_zero, coeff_one]; simp
  | succ n =>
      rw [coeff_mul_invRight_succ, coeff_one]
      simp

/-- Coefficients of a left inverse, defined recursively from
`a₀^{p^{n+1}} c_{n+1} = -Σ_{i<n+1} c_i a_{n+1-i}^{p^i}` (with the index reflected so that the
recursive call is visibly on a smaller argument). -/
noncomputable def invLeft {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) : ℕ → K
  | 0 => (a.coeff 0)⁻¹
  | n + 1 => -(∑ j ∈ Finset.range (n + 1),
      invLeft a ha (n - j) * a.coeff (j + 1) ^ (p ^ (n - j)))
      * (a.coeff 0 ^ (p ^ (n + 1)))⁻¹
termination_by n => n
decreasing_by omega

omit [Fact p.Prime] [CharP C p] in
lemma invLeft_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) : invLeft a ha 0 = (a.coeff 0)⁻¹ := by
  rw [invLeft]

omit [Fact p.Prime] [CharP C p] in
lemma invLeft_succ {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) (n : ℕ) :
    invLeft a ha (n + 1) = -(∑ j ∈ Finset.range (n + 1),
      invLeft a ha (n - j) * a.coeff (j + 1) ^ (p ^ (n - j)))
      * (a.coeff 0 ^ (p ^ (n + 1)))⁻¹ := by
  rw [invLeft]

omit [Fact p.Prime] [CharP C p] in
lemma coeff_invLeft_mul_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) :
    ((⟨invLeft a ha⟩ : SkewSeries K p) * a).coeff 0 = 1 := by
  rw [coeff_mul_range]
  simp [invLeft_zero]
  field_simp

omit [Fact p.Prime] [CharP C p] in
lemma coeff_invLeft_mul_succ {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) (n : ℕ) :
    ((⟨invLeft a ha⟩ : SkewSeries K p) * a).coeff (n + 1) = 0 := by
  rw [coeff_mul_range]
  rw [Finset.sum_range_succ]
  have hterm : invLeft a ha (n + 1) * a.coeff (n + 1 - (n + 1)) ^ (p ^ (n + 1))
      = invLeft a ha (n + 1) * a.coeff 0 ^ (p ^ (n + 1)) := by
    rw [Nat.sub_self]
  have hrefl : (∑ i ∈ Finset.range (n + 1),
      invLeft a ha i * a.coeff (n + 1 - i) ^ (p ^ i))
      = ∑ j ∈ Finset.range (n + 1),
          invLeft a ha (n - j) * a.coeff (j + 1) ^ (p ^ (n - j)) := by
    have h := Finset.sum_range_reflect
      (fun i => invLeft a ha i * a.coeff (n + 1 - i) ^ (p ^ i)) (n + 1)
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rw [show n + 1 - 1 - j = n - j by omega, show n + 1 - (n - j) = j + 1 by omega]
  rw [hterm, invLeft_succ, hrefl]
  have hpow : a.coeff 0 ^ (p ^ (n + 1)) ≠ 0 := pow_ne_zero (p ^ (n + 1)) ha
  field_simp
  ring

omit [Fact p.Prime] [CharP C p] in
lemma invLeft_mul {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) :
    (⟨invLeft a ha⟩ : SkewSeries K p) * a = 1 := by
  ext N
  cases N with
  | zero => rw [coeff_invLeft_mul_zero, coeff_one]; simp
  | succ n =>
      rw [coeff_invLeft_mul_succ, coeff_one]
      simp

omit [Fact p.Prime] [CharP C p] in
/-- A right inverse and a left inverse of the same element coincide in any monoid. -/
lemma eq_of_mul_eq_one_left {M : Type*} [Monoid M] {a b c : M}
    (h1 : a * b = 1) (h2 : c * a = 1) : b = c := by
  calc b = (c * a) * b := by rw [h2, one_mul]
    _ = c * (a * b) := by rw [mul_assoc]
    _ = c := by rw [h1, mul_one]

/-- L0.2a. Over a field, a series with nonzero constant coefficient is a unit (coefficients of the
inverse are found recursively). -/
theorem isUnit_of_coeff_zero_ne_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a.coeff 0 ≠ 0) : IsUnit a := by
  refine isUnit_iff_exists.mpr ⟨⟨invRight a ha⟩, mul_invRight a ha, ?_⟩
  have hleft : (⟨invLeft a ha⟩ : SkewSeries K p) * a = 1 := invLeft_mul a ha
  have heq : (⟨invRight a ha⟩ : SkewSeries K p) = ⟨invLeft a ha⟩ :=
    eq_of_mul_eq_one_left (mul_invRight a ha) hleft
  rw [heq]
  exact hleft

omit [Fact p.Prime] [CharP C p] in
/-- A nonzero series has some nonzero coefficient. -/
lemma exists_coeff_ne_zero {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a ≠ 0) : ∃ n, a.coeff n ≠ 0 := by
  by_contra h
  push_neg at h
  apply ha
  ext n
  exact h n

/-- A series of order `k` equals its `k`-shift times `τ^k`. -/
lemma eq_shift_mul_tau_pow {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p) (k : ℕ)
    (hk : HasOrder a k) :
    a = (⟨fun n => a.coeff (n + k)⟩ : SkewSeries K p) * tau ^ k := by
  ext m
  by_cases hm : m < k
  · rw [(coeff_mul_tau_pow (⟨fun n => a.coeff (n + k)⟩ : SkewSeries K p) k m).2 m hm]
    exact hk.2 m hm
  · have hkm : k ≤ m := by omega
    have h := (coeff_mul_tau_pow (⟨fun n => a.coeff (n + k)⟩ : SkewSeries K p) k (m - k)).1
    rw [show m - k + k = m by omega] at h
    rw [h]
    change a.coeff m = a.coeff ((m - k) + k)
    rw [show (m - k) + k = m by omega]

/-- L0.2b. Over a field, every nonzero series is a unit times a power of `τ`. -/
theorem exists_isUnit_mul_tau_pow {K : Type*} [Field K] [CharP K p] (a : SkewSeries K p)
    (ha : a ≠ 0) : ∃ (u : SkewSeries K p) (k : ℕ), IsUnit u ∧ HasOrder a k ∧ a = u * tau ^ k := by
  classical
  have hex : ∃ n, a.coeff n ≠ 0 := exists_coeff_ne_zero a ha
  let k := Nat.find hex
  have hk_ne : a.coeff k ≠ 0 := Nat.find_spec hex
  have hk_zero : ∀ i < k, a.coeff i = 0 := by
    intro i hi
    by_contra h
    exact Nat.find_min hex hi h
  have horder : HasOrder a k := ⟨hk_ne, hk_zero⟩
  let u : SkewSeries K p := ⟨fun n => a.coeff (n + k)⟩
  have hu0 : u.coeff 0 ≠ 0 := by
    change a.coeff (0 + k) ≠ 0
    simpa using hk_ne
  have hu : IsUnit u := isUnit_of_coeff_zero_ne_zero u hu0
  exact ⟨u, k, hu, horder, eq_shift_mul_tau_pow a k horder⟩

end Ring

section Laurent
variable {K : Type*} [Field K] [Fact p.Prime] [CharP K p]

/-- The variable `τ` is nonzero. -/
lemma tau_ne_zero : (tau : SkewSeries K p) ≠ 0 := by
  intro h
  have h1 : (tau : SkewSeries K p).coeff 1 = 1 := by rw [coeff_tau]; simp
  rw [h, coeff_zero] at h1
  exact one_ne_zero h1.symm

/-- Every power of `τ` is nonzero. -/
lemma tau_pow_ne_zero (k : ℕ) : (tau ^ k : SkewSeries K p) ≠ 0 := by
  intro h
  have h1 : (tau ^ k : SkewSeries K p).coeff k = 1 := by rw [coeff_tau_pow]; simp
  rw [h, coeff_zero] at h1
  exact one_ne_zero h1.symm

/-- The product of two nonzero skew series over a field is nonzero: compare the orders of the
factors and look at the coefficient of their sum. -/
lemma mul_ne_zero_series (a b : SkewSeries K p) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  classical
  obtain ⟨u, i, hu, hord_a, _⟩ := exists_isUnit_mul_tau_pow a ha
  obtain ⟨v, j, hv, hord_b, _⟩ := exists_isUnit_mul_tau_pow b hb
  have hcoeff : (a * b).coeff (i + j) = a.coeff i * b.coeff j ^ (p ^ i) := by
    rw [coeff_mul_range]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · rw [show i + j - i = j by omega]
    · intro x hx hxi
      have hx' : x < i + j + 1 := Finset.mem_range.mp hx
      by_cases hxi_lt : x < i
      · rw [hord_a.2 x hxi_lt, zero_mul]
      · have hx_gt : i < x := by omega
        have hy : i + j - x < j := by omega
        rw [hord_b.2 (i + j - x) hy]
        have hp0 : p ^ x ≠ 0 := pow_ne_zero x (Fact.out : p.Prime).ne_zero
        rw [zero_pow hp0, mul_zero]
  intro hab
  have hval : (a * b).coeff (i + j) = 0 := by rw [hab]; rfl
  rw [hcoeff] at hval
  exact mul_ne_zero hord_a.1 (pow_ne_zero (p ^ i) hord_b.1) hval

instance : Nontrivial (SkewSeries K p) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h0 : (1 : K) = 0 := by
    simpa [coeff_one] using congrArg (fun a : SkewSeries K p => a.coeff 0) h
  exact one_ne_zero h0

/-- L0.2d. No zero divisors over a field (compare orders). -/
instance : NoZeroDivisors (SkewSeries K p) :=
  ⟨fun {a b} h => by
    by_contra hc
    obtain ⟨ha, hb⟩ := not_or.mp hc
    exact mul_ne_zero_series a b ha hb h⟩

open nonZeroDivisors in
/-- L0.2e. The left Ore condition at the non-zero-divisors. For `s = u τ^k`, take denominator
`τ^k` and numerator `frobTwist k r · u⁻¹` (by L0.1h and L0.2b). -/
noncomputable instance instOreSet : OreLocalization.OreSet (SkewSeries K p)⁰ := by
  classical
  have hfactor : ∀ s : (SkewSeries K p)⁰,
      ∃ (u : SkewSeries K p) (k : ℕ), IsUnit u ∧ (s : SkewSeries K p) = u * tau ^ k := by
    intro s
    have hs_ne : (s : SkewSeries K p) ≠ 0 :=
      (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    obtain ⟨u, k, hu, _, hseq⟩ := exists_isUnit_mul_tau_pow (s : SkewSeries K p) hs_ne
    exact ⟨u, k, hu, hseq⟩
  choose uf kf huf hseqf using hfactor
  refine OreLocalization.OreSet.mk ?_ ?_ ?_ ?_
  · intro r1 r2 s h
    have hcancel : ∀ x : SkewSeries K p, x * (s : SkewSeries K p) = 0 → x = 0 :=
      (mem_nonZeroDivisors_iff.mp s.2).2
    have hsub : (r1 - r2) * (s : SkewSeries K p) = 0 := by
      rw [sub_mul, h, sub_self]
    have hEq : r1 = r2 := sub_eq_zero.mp (hcancel (r1 - r2) hsub)
    exact ⟨⟨1, Submonoid.one_mem ((SkewSeries K p)⁰)⟩, by rw [hEq]⟩
  · intro r s
    exact frobTwist (kf s) r * (((huf s).unit)⁻¹).val
  · intro _ s
    exact ⟨tau ^ kf s, mem_nonZeroDivisors_iff_ne_zero.mpr (tau_pow_ne_zero (kf s))⟩
  · intro r s
    dsimp only
    change tau ^ kf s * r
      = (frobTwist (kf s) r * (((huf s).unit)⁻¹).val) * (s : SkewSeries K p)
    rw [tau_pow_mul, hseqf s]
    have hunit : (((huf s).unit)⁻¹).val * uf s = 1 := by
      have h := Units.inv_mul ((huf s).unit)
      rw [IsUnit.unit_spec (huf s)] at h
      exact h
    rw [← mul_assoc (frobTwist (kf s) r * (((huf s).unit)⁻¹).val) (uf s) (tau ^ kf s),
        mul_assoc (frobTwist (kf s) r) (((huf s).unit)⁻¹).val (uf s), hunit, mul_one]

/-- `C((τ))`: the skew Laurent series, as the Ore fraction ring. It is a `DivisionRing` by Mathlib. -/
abbrev SkewLaurent (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :=
  OreLocalization (nonZeroDivisors (SkewSeries K p)) (SkewSeries K p)

noncomputable example : DivisionRing (SkewLaurent K p) := inferInstance

/-- The embedding `C⟦τ⟧ → C((τ))`. -/
noncomputable abbrev toLaurent : SkewSeries K p →+* SkewLaurent K p :=
  OreLocalization.numeratorRingHom

end Laurent

end SkewSeries

end CarlitzAxSchanuel
