module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.T11Coef
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.FrobDecomp

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The high-weight coefficient survives (R5c, [P, §4.2])

Under condition (2) (no eventual `A`-linear relation among the kernel sequences
`K_ℓ(T_h) R_i^{(ℓ)}(T_h)`), a nontrivial combination of their `p^b`-th powers with coefficients
in `A` does not vanish eventually (`frequently_sum_pow_ne_zero`). Proof: write each coefficient
as `∑_{s < p^b} θ^s d_s^{p^b}` (`exists_frob_decomp`), regroup as
`∑_s θ^s (∑_x d_{x,s} Y_x)^{p^b}`, and use the independence of `θ^s` over `p^b`-th powers
(`eq_zero_of_sum_theta_mul_pow`). This replaces the `p^b`-th roots of [P, (4.3)].

Combined with the kernel form of (4.3) (`t11G_eq_kernel`), the coefficient
`[S^{p^b q^g}] F_a(E_{0,n}(S))` is nonzero for infinitely many `n` (`frequently_t11G_ne_zero`),
which is the hypothesis `hsurv` of `false_of_engine_T11`.
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **Condition (2) survives Frobenius powers.** -/
theorem frequently_sum_pow_ne_zero (p b : ℕ) [hp : Fact p.Prime] [CharP F p] {ι : Type*}
    [Fintype ι] (Y : ι → ℕ → KInf F) (c : ι → A F) (hc : ∃ x, c x ≠ 0)
    (hcond : ∀ d : ι → A F, (∀ᶠ h in atTop, ∑ x, polynomialMap (d x) * Y x h = 0) →
      ∀ x, d x = 0) :
    ∃ᶠ h in atTop, ∑ x, polynomialMap (c x) * Y x h ^ (p ^ b) ≠ 0 := by
  classical
  have := charP_KInf (F := F) p
  intro hev
  simp only [not_not] at hev
  choose d hd using fun x => exists_frob_decomp (F := F) p b (c x)
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  -- regroup by `θ^s`
  have hreg : ∀ h, ∑ x, polynomialMap (c x) * Y x h ^ (p ^ b) =
      ∑ s : Fin (p ^ b), (theta : KInf F) ^ (s : ℕ) *
        (∑ x, polynomialMap (d x s) * Y x h) ^ (p ^ b) := by
    intro h
    simp_rw [sum_pow_char_pow, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    conv_lhs => rw [hd x]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_mul, map_pow, map_pow, hX]
    ring
  have hs : ∀ s : Fin (p ^ b), ∀ᶠ h in atTop, ∑ x, polynomialMap (d x s) * Y x h = 0 := by
    intro s
    filter_upwards [hev] with h hh
    rw [hreg] at hh
    exact eq_zero_of_sum_theta_mul_pow (fun s => ∑ x, polynomialMap (d x s) * Y x h) hh s
  obtain ⟨x₀, hx₀⟩ := hc
  apply hx₀
  rw [hd x₀]
  apply Finset.sum_eq_zero
  intro s _
  rw [hcond (fun x => d x s) (hs s) x₀]
  simp [hp.out.ne_zero]

namespace KernelRel

variable (R : KernelRel F) {D : ℕ}

/-- **R5c: the high-weight coefficient (4.3) is nonzero infinitely often** under condition (2)
(`hcond`, in its `A`-coefficient form for the kernel sequences with `ℓ < g`), provided some
coefficient `F_a[Y_i^{p^b q^ℓ}]`, `ℓ < g`, is nonzero (`hc`, the choice of `b` and `g`). -/
theorem frequently_t11G_ne_zero (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (P₀ : MvPolynomial (Fin R.t) (A F)) (g b : ℕ) (a : R.LowMono D)
    (hshape : ∀ m ∈ (R.transCoeff P₀ fun i => (a.1 i : ℕ)).support,
      ∃ i k, m = Finsupp.single i (p ^ k))
    (hc : ∃ x : Fin R.t × Fin g, (R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single x.1 (p ^ b * q F ^ (x.2 : ℕ))) ≠ 0)
    (hcond : ∀ d : Fin R.t × Fin g → A F, (∀ᶠ h in atTop, ∑ x, polynomialMap (d x) *
      kernelSequence (R.N x.1) R.Q x.2 h = 0) → ∀ x, d x = 0) :
    ∃ᶠ n in atTop, R.t11G P₀ n g 0 a (p ^ b * q F ^ g) ≠ 0 := by
  classical
  have hfreq := frequently_sum_pow_ne_zero (F := F) p b
    (fun (x : Fin R.t × Fin g) h => kernelSequence (R.N x.1) R.Q x.2 h)
    (fun x => (R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
      (Finsupp.single x.1 (p ^ b * q F ^ (x.2 : ℕ)))) hc hcond
  intro hev
  apply hfreq
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + g, fun h hh => ?_⟩
  have hz := hN (h - g) (by omega)
  rw [not_not, t11G_eq_kernel R p P₀ (h - g) g b a hshape, Nat.sub_add_cancel (by omega)] at hz
  have hDn : polynomialMap (Carlitz.D (Fq := F) (h - g)) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero one_lt_card_field _)
  have hDg : polynomialMap (Carlitz.D (Fq := F) h) ≠ 0 :=
    (map_ne_zero_iff _ polynomialMap_injective).mpr (D_ne_zero one_lt_card_field _)
  have hlam : (polynomialMap (Carlitz.D (Fq := F) (h - g)) ^ (q F ^ g) /
      polynomialMap (Carlitz.D (Fq := F) h)) ^ (p ^ b) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hDn) hDg)
  rw [not_not]
  have hsum := (mul_eq_zero.mp hz).resolve_left hlam
  rw [← hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => polynomialMap ((R.transCoeff P₀ fun i => (a.1 i : ℕ)).coeff
    (Finsupp.single i (p ^ b * q F ^ ℓ))) * kernelSequence (R.N i) R.Q ℓ h ^ (p ^ b)) g]

end KernelRel

end

end Carlitz
