module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Final

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Carlitz exponential values and the period ([P, Corollaries 1.3–1.4], `α ∈ k`)

For `α = a/b ∈ k^×` the Carlitz exponential value `e_C(α) = ∑_h α^{q^h}/D_h` is the
factorial series value with kernel `a(T)/b(T)` (`kernelValue_eq_exp`, using
`α^{q^h} = a(T_h)/b(T_h)`). Condition (2) holds for this kernel (`cond2_exp`): the kernel
sequences are values at `T_h` of `K_r(T) a(T)/b(T)`, and the monic `K_r` have distinct degrees.
Hence `e_C(α)` and `H` (equivalently `π̃`) are algebraically independent over `A`
(`eq_zero_of_relation_exp_period`), which is [P, Corollary 1.3] for one `α ∈ k^×` and
contains [P, Corollary 1.4] (`α = 1`).
-/

namespace Carlitz

open Polynomial Filter

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `a(T)`: the element `a ∈ A = F[θ]` as a polynomial in `T` with constant coefficients. -/
def aT (a : A F) : Polynomial (A F) := a.map (algebraMap F (A F))

theorem eval_aT_Tpow (a : A F) (h : ℕ) : (aT a).eval (Tpow F h) = a ^ (q F ^ h) :=
  (pow_q_pow_eq_eval h a).symm

theorem twist_aT (r : ℕ) (a : A F) : twist (F := F) r (aT a) = aT a := by
  rw [twist, aT, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [polyFrobenius_apply, ← map_pow]
  exact congrArg _ (FiniteField.pow_card_pow r c)

theorem K_monic_natDegree' (j : ℕ) : (K F j).Monic ∧ (K F j).natDegree = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [K_succ]
    have hm := monic_X_sub_C (X ^ (q F ^ j) : A F)
    exact ⟨ih.1.mul hm, by rw [natDegree_mul ih.1.ne_zero hm.ne_zero, ih.2, natDegree_X_sub_C]⟩

theorem Tpow_injective : Function.Injective (Tpow F) := by
  intro h h' hh
  have hq : 2 ≤ q F := Fintype.one_lt_card
  have := congrArg natDegree hh
  simp only [Tpow, natDegree_X_pow] at this
  exact Nat.pow_right_injective hq this

/-- A polynomial over `A` vanishing at `T_h` for all large `h` is zero. -/
theorem eq_zero_of_eventually_eval_Tpow {Φ : Polynomial (A F)}
    (h : ∀ᶠ n in atTop, Φ.eval (Tpow F n) = 0) : Φ = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ ((Set.Ici_infinite N).image (Tpow_injective.injOn))
  rintro _ ⟨n, hn, rfl⟩
  exact hN n hn

/-- The `K_r` are linearly independent over `A`. -/
theorem eq_zero_of_sum_K (s : Finset ℕ) (c : ℕ → A F)
    (h : ∑ r ∈ s, Polynomial.C (c r) * K F r = 0) : ∀ r ∈ s, c r = 0 := by
  classical
  by_contra hne
  push Not at hne
  set S := s.filter (fun r => c r ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨r, hr, hc⟩ := hne
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hc⟩⟩
  set m := S.max' hS
  have hmS := Finset.mem_filter.mp (S.max'_mem hS)
  have hco := congrArg (fun p : Polynomial (A F) => p.coeff m) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hco
  rw [Finset.sum_eq_single m] at hco
  · have hK1 : (K F m).coeff m = 1 := by
      have hk := K_monic_natDegree' (F := F) m
      simpa [hk.2] using hk.1.coeff_natDegree
    rw [hK1, mul_one] at hco
    exact hmS.2 hco
  · intro r hr hrm
    by_cases hc : c r = 0
    · rw [hc, zero_mul]
    · have hle : r ≤ m := S.le_max' r (Finset.mem_filter.mpr ⟨hr, hc⟩)
      have hlt : r < m := lt_of_le_of_ne hle hrm
      rw [coeff_eq_zero_of_natDegree_lt (by rw [(K_monic_natDegree' r).2]; exact hlt), mul_zero]
  · intro h; exact absurd hmS.1 h

/-- **Condition (2) for the exponential kernel** `a(T)/b(T)`, `a, b ≠ 0`. -/
theorem cond2_exp (a b : A F) (ha : a ≠ 0) (hb : b ≠ 0) :
    Cond2 F (fun _ : Fin 1 => aT a) (aT b) := by
  classical
  intro s d hd
  have hpm : ∀ x : A F, x ≠ 0 → polynomialMap (F := F) x ≠ 0 := fun x hx =>
    (map_ne_zero_iff _ polynomialMap_injective).mpr hx
  -- the combination is `a^{q^h}/b^{q^h}` times the value of `Φ = ∑ d_x K_{r_x}` at `T_h`
  set Φ : Polynomial (A F) := ∑ x ∈ s, Polynomial.C (d x) * K F x.2
  have hΦ : ∀ᶠ h in atTop, Φ.eval (Tpow F h) = 0 := by
    filter_upwards [hd] with h hh
    have hfac : ∑ x ∈ s, polynomialMap (d x) * kernelSequence (aT a) (aT b) x.2 h =
        polynomialMap (a ^ (q F ^ h)) / polynomialMap (b ^ (q F ^ h)) *
          polynomialMap (Φ.eval (Tpow F h)) := by
      simp only [Φ, eval_finsetSum, eval_mul, eval_C, map_sum, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [kernelSequence, twist_aT, twist_aT, eval_aT_Tpow, eval_aT_Tpow, eval_K]
      ring
    rw [hfac] at hh
    have h1 : polynomialMap (a ^ (q F ^ h)) / polynomialMap (b ^ (q F ^ h)) ≠ 0 :=
      div_ne_zero (hpm _ (pow_ne_zero _ ha)) (hpm _ (pow_ne_zero _ hb))
    exact polynomialMap_injective ((mul_eq_zero.mp hh).resolve_left h1 |>.trans (map_zero _).symm)
  have hΦ0 := eq_zero_of_eventually_eval_Tpow hΦ
  -- regroup by `r`; the index `i ∈ Fin 1` is unique
  have hinj : Set.InjOn (fun x : Fin 1 × ℕ => x.2) s := by
    intro x _ y _ hxy
    exact Prod.ext (Subsingleton.elim _ _) hxy
  have hΦ' : ∑ r ∈ s.image (fun x => x.2), Polynomial.C (d (0, r)) * K F r = 0 := by
    rw [Finset.sum_image hinj, ← hΦ0]
    apply Finset.sum_congr rfl
    intro x _
    rw [show ((0 : Fin 1), x.2) = x from Prod.ext (Subsingleton.elim _ _) rfl]
  intro x hx
  have := eq_zero_of_sum_K _ _ hΦ' x.2 (Finset.mem_image_of_mem _ hx)
  rwa [show ((0 : Fin 1), x.2) = x from Prod.ext (Subsingleton.elim _ _) rfl] at this

/-- The kernel value is the Carlitz exponential value `e_C(a/b) = ∑_h (a/b)^{q^h}/D_h`. -/
theorem kernelValue_eq_exp (a b : A F) :
    kernelValue (aT a) (aT b) 0 =
      ∑' h, (polynomialMap a / polynomialMap b) ^ (q F ^ h) / polynomialMap (D (Fq := F) h) := by
  rw [kernelValue]
  congr 1
  funext h
  rw [zero_add, kernelTerm, eval_aT_Tpow, eval_aT_Tpow, map_pow, map_pow, div_pow, div_div]

/-- **[P, Corollaries 1.3–1.4], `α = a/b ∈ k^×`.** The Carlitz exponential value `e_C(α)` and
the normalized reciprocal period `H` satisfy no nonzero polynomial relation over `A`. -/
theorem eq_zero_of_relation_exp_period (a b : A F) (ha : a ≠ 0) (hb : b ≠ 0)
    (P : Polynomial (MvPolynomial (Fin 1) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun _ => kernelValue (aT a) (aT b) 0)) H = 0) : P = 0 :=
  algebraicIndependent_kernelValues_period (fun _ => aT a) (aT b) 0
    (fun h _ => by rw [eval_aT_Tpow]; exact pow_ne_zero _ hb) (cond2_exp a b ha hb) P hP

end

end Carlitz
