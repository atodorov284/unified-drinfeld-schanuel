module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodExp
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Denominator

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Denominators of the auxiliary value ([P, §5.4], `α = 1`)

Every matrix entry and every `C_r P^{(r)}(X_r, b_r)` has the common denominator
`B_n = G_n^D θ^{BM + Λ_n}` ([P, §5.4]). This file proves the generic `HasDenom` algebra and the
denominators of the building blocks.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem HasDenom.mul {δ₁ δ₂ : A F} {x y : KInf F} (hx : HasDenom δ₁ x) (hy : HasDenom δ₂ y) :
    HasDenom (δ₁ * δ₂) (x * y) := by
  obtain ⟨P, rfl⟩ := hx
  obtain ⟨Q, rfl⟩ := hy
  exact ⟨P * Q, by rw [map_mul, map_mul, div_mul_div_comm]⟩

omit [Fintype F] in
theorem HasDenom.mul_denom {δ e : A F} {x : KInf F} (hx : HasDenom δ x) (he : e ≠ 0) :
    HasDenom (δ * e) x := by
  obtain ⟨P, rfl⟩ := hx
  exact ⟨P * e, by rw [map_mul, map_mul, mul_div_mul_right _ _ (polynomialMap_ne_zero he)]⟩

omit [Fintype F] in
theorem HasDenom.of_dvd {δ δ' : A F} {x : KInf F} (hx : HasDenom δ x) (h : δ ∣ δ') (hδ' : δ' ≠ 0) :
    HasDenom δ' x := by
  obtain ⟨e, rfl⟩ := h
  exact hx.mul_denom (right_ne_zero_of_mul hδ')

omit [Fintype F] in
theorem HasDenom.poly (P : A F) : HasDenom 1 (polynomialMap P) := ⟨P, by simp⟩

omit [Fintype F] in
theorem HasDenom.pow {δ : A F} {x : KInf F} (hx : HasDenom δ x) (k : ℕ) :
    HasDenom (δ ^ k) (x ^ k) := by
  induction k with
  | zero => simpa using HasDenom.poly (F := F) 1
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hx

omit [Fintype F] in
theorem HasDenom.prod {ι : Type*} (s : Finset ι) {δ : ι → A F} {x : ι → KInf F}
    (hx : ∀ i ∈ s, HasDenom (δ i) (x i)) : HasDenom (∏ i ∈ s, δ i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDenom.poly (F := F) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

/-- Cofactor vectors of the toolkit matrix: if every non-target entry has denominator `δ`,
the cofactor vector has denominator `θ^{q^n normExp} δ^d`. -/
theorem BlockSystem.hasDenom_coeffVec {ρ : Type*} [Fintype ρ] (blockOf : ρ → ℕ) {d : ℕ}
    (hd : Fintype.card ρ = d + 1) (wt : ℕ → ℕ) (a : ℕ → ρ → ℕ → KInf F) (x₀ : ρ) (n : ℕ)
    {δ : A F}
    (hent : ∀ x, x ≠ x₀ → ∀ r : Fin (d + 1), HasDenom δ (BlockSystem.entry blockOf wt a n x r.val))
    (r : Fin (d + 1)) :
    HasDenom (X ^ (q F ^ n * BlockSystem.normExp blockOf hd wt) * δ ^ d)
      (BlockSystem.coeffVec blockOf hd wt a x₀ n r) := by
  classical
  set e := BlockSystem.enum blockOf hd
  let i₀ := e.symm x₀
  let M' : Matrix (Fin d) (Fin d) (KInf F) :=
    (BlockSystem.mat blockOf hd wt a n).submatrix i₀.succAbove r.succAbove
  have hentM (a' c : Fin d) : HasDenom δ (M' a' c) := by
    have hne : e (i₀.succAbove a') ≠ x₀ := by
      intro h
      apply Fin.succAbove_ne i₀ a'
      calc i₀.succAbove a' = e.symm (e (i₀.succAbove a')) := (e.symm_apply_apply _).symm
        _ = i₀ := by rw [h]
    have h := BlockSystem.mat_enum_symm blockOf hd wt a n (e (i₀.succAbove a')) (r.succAbove c)
    rw [Equiv.symm_apply_apply] at h
    change HasDenom δ (BlockSystem.mat blockOf hd wt a n _ _)
    rw [h]
    exact hent _ hne _
  choose P hP using hentM
  have hdet := det_eq_div_rowDenominators M' (Matrix.of P) (fun _ => δ) (fun a' c => hP a' c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet
  refine ⟨(-1) ^ ((i₀ : ℕ) + r) * (Matrix.of P).det, ?_⟩
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  have ht : (theta : KInf F) ≠ 0 := hX ▸ polynomialMap_ne_zero X_ne_zero
  have hu : (u : KInf F) ≠ 0 := fun h => ht (by rw [theta, h, inv_zero])
  change (u : KInf F) ^ (q F ^ n * BlockSystem.normExp blockOf hd wt) *
    ((-1) ^ ((i₀ : ℕ) + r) * M'.det) = _
  rw [hdet]
  simp only [map_mul, map_pow, map_neg, map_one, hX, theta, inv_pow]
  field_simp

namespace KernelRel

variable (R : KernelRel F)

/-- Twisted polynomial evaluation at values with denominator `δ` has denominator `δ^N`. -/
theorem hasDenom_evalTw (r : ℕ) {δ : A F} (hδ : δ ≠ 0) {y : Fin R.t → KInf F}
    (hy : ∀ i, HasDenom δ (y i)) (p : MvPolynomial (Fin R.t) (A F)) {N : ℕ}
    (hN : p.totalDegree ≤ N) : HasDenom (δ ^ N) (R.evalTw r y p) := by
  classical
  rw [evalTw, MvPolynomial.eval₂_eq]
  apply HasDenom.sum
  intro m hm
  have h1 : (m.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  have hdeg : ∑ i ∈ m.support, m i ≤ N := by simpa [Finsupp.sum] using h1.trans hN
  have hprod := HasDenom.prod m.support (fun i _ => (hy i).pow (m i))
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hc : twHom r (p.coeff m) = polynomialMap (p.coeff m ^ (q F ^ r)) := by
    rw [twHom_apply, map_pow]
  rw [hc]
  exact ((HasDenom.poly (F := F) (p.coeff m ^ (q F ^ r))).mul hprod).of_dvd (δ' := δ ^ N)
    (by rw [one_mul]; exact pow_dvd_pow δ hdeg) (pow_ne_zero _ hδ)

/-- `P_b^{(r)}(X_r)` has denominator `G_n^D`. -/
theorem hasDenom_pval {d n r b D : ℕ} (hr : r ≤ d) (hrn : r ≤ n)
    (hD : (R.P.coeff b).totalDegree ≤ D) :
    HasDenom (Gden R.Q R.h₀ d n ^ D) (R.pval r n b) :=
  R.hasDenom_evalTw r (Gden_ne_zero R.hQ d n)
    (fun i => hasDenom_approx (R.N i) R.Q R.hQ hr hrn) _ hD

/-- The column multiplier has denominator `θ^{Λ_n}`. -/
theorem hasDenom_colMul (D g n r : ℕ) :
    HasDenom (X ^ (D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)))
      (R.colMul D g n r) := by
  refine ⟨twEval r (Qtot R.Q n g) ^ D, ?_⟩
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  rw [colMul, Qtw, map_pow, map_pow, hX, theta, inv_pow, div_eq_mul_inv, inv_inv, mul_comm]

/-- The common row denominator `B_n = G_n^D θ^{BM + Λ_n}` ([P, §5.4]). -/
def rowDen (D g B n d : ℕ) : A F :=
  Gden R.Q R.h₀ d n ^ D * X ^ (B * scale F n + D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j))

theorem rowDen_ne_zero (D g B n d : ℕ) : R.rowDen D g B n d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Gden_ne_zero R.hQ d n)) (pow_ne_zero _ X_ne_zero)

theorem hasDenom_prefixPow_pow {n r : ℕ} (hr : r ≤ scaleIndex F n) (b : ℕ) :
    HasDenom (X ^ (scale F n * b)) (prefixPow (F := F) n r ^ b) := by
  obtain ⟨P, hP⟩ := exists_prefixPow_eq_div (F := F) n r hr
  rw [pow_mul]
  exact (show HasDenom (X ^ scale F n) (prefixPow (F := F) n r) from ⟨P, hP⟩).pow b

/-- `C_r P_b^{(r)}(X_r) b_r^b` has denominator `B_n` for `b ≤ B`. -/
theorem hasDenom_appr_prefix {D g B n d r b : ℕ} (hr : r ≤ d) (hdn : d ≤ n) (hb : b ≤ B)
    (hD : (R.P.coeff b).totalDegree ≤ D) :
    HasDenom (R.rowDen D g B n d) (R.colMul D g n r * R.pval r n b * prefixPow n r ^ b) := by
  have hrs : r ≤ scaleIndex F n := by simp only [scaleIndex]; omega
  have h := ((R.hasDenom_colMul D g n r).mul (R.hasDenom_pval hr (hr.trans hdn) hD)).mul
    (hasDenom_prefixPow_pow hrs b)
  refine h.of_dvd ?_ (R.rowDen_ne_zero D g B n d)
  rw [rowDen]
  have hsplit : B * scale F n + D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) =
      D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) + scale F n * b +
        scale F n * (B - b) := by
    have : B = b + (B - b) := by omega
    conv_lhs => rw [this]
    ring
  rw [hsplit, pow_add, pow_add]
  exact ⟨X ^ (scale F n * (B - b)), by ring⟩

/-- The monomial `X_r^a` has denominator `G_n^D`. -/
theorem hasDenom_mono {D d n r : ℕ} (hr : r ≤ d) (hrn : r ≤ n) (a : R.LowMono D) :
    HasDenom (Gden R.Q R.h₀ d n ^ D) (R.mono a (R.approx r n)) := by
  have h := HasDenom.prod (Finset.univ : Finset (Fin R.t))
    (fun i _ => (hasDenom_approx (R.N i) R.Q R.hQ hr hrn).pow ((a.1 i : ℕ)))
  rw [Finset.prod_pow_eq_pow_sum] at h
  refine h.of_dvd (pow_dvd_pow _ (le_of_lt a.2)) (pow_ne_zero _ (Gden_ne_zero R.hQ d n))

variable (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- Every non-target matrix entry has denominator `B_n`. -/
theorem hasDenom_matEntry {n : ℕ} (hdn : R.dim L D Γ B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (x : R.Row L Γ D B T)
    (hx : x ≠ Sum.inl none) (r : Fin (R.dim L D Γ B T + 1)) :
    HasDenom (R.rowDen D g B n (R.dim L D Γ B T)) (R.matEntry L ν D g Γ B T n x r.val) := by
  have hr : r.val ≤ R.dim L D Γ B T := Nat.lt_succ_iff.mp r.isLt
  have hrs : r.val ≤ scaleIndex F n := by simp only [scaleIndex]; omega
  rcases x with (_ | ⟨b, i⟩) | ⟨W, a, b, μ⟩
  · exact absurd rfl hx
  · have hbB : b.1 ≤ B := (le_natDegree_of_mem_supp b.1
      (Finset.mem_filter.mp b.2).1).trans hB
    have h := (R.hasDenom_appr_prefix (g := g) hr hdn hbB (hPdeg b.1)).mul
      (HasDenom.poly (F := F) ((X ^ (i.val + 1)) ^ (q F ^ r.val)))
    rw [mul_one] at h
    convert h using 1
    simp only [matEntry, BlockSystem.entry, rowBlock, id, zero_mul, mul_zero, pow_zero, one_mul,
      normEntry, periodCoeffMap_eq_pow, map_pow]
    ring
  · rw [matEntry_exp]
    have h := (((HasDenom.poly (F := F) (Kcan r.val n W.1)).mul
      (R.hasDenom_mono hr (hr.trans hdn) a)).mul (hasDenom_prefixPow_pow hrs (b : ℕ))).mul
      (HasDenom.poly (F := F) ((X ^ (μ : ℕ)) ^ (q F ^ r.val)))
    rw [periodCoeffMap_eq_pow, ← map_pow]
    refine h.of_dvd ?_ (R.rowDen_ne_zero D g B n _)
    rw [rowDen, one_mul, mul_one]
    refine mul_dvd_mul dvd_rfl (pow_dvd_pow _ ?_)
    have hbB : (b : ℕ) ≤ B := Nat.lt_succ_iff.mp b.isLt
    exact (Nat.mul_le_mul_left (scale F n) hbB).trans
      (by rw [mul_comm]; exact Nat.le_add_right _ _)

/-- `C_r P^{(r)}(X_r, b_r)` has denominator `B_n`. -/
theorem hasDenom_alignedSum {n : ℕ} (hdn : R.dim L D Γ B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) (r : Fin (R.dim L D Γ B T + 1)) :
    HasDenom (R.rowDen D g B n (R.dim L D Γ B T)) (R.alignedSum D g n r.val) := by
  apply HasDenom.sum
  intro b hb
  exact R.hasDenom_appr_prefix (Nat.lt_succ_iff.mp r.isLt) hdn
    ((le_natDegree_of_mem_supp b hb).trans hB) (hPdeg b)

/-- The auxiliary value has denominator `θ^{q^n normExp} B_n^{d+1}` ([P, §5.4]). -/
theorem hasDenom_aux {n : ℕ} (hdn : R.dim L D Γ B T ≤ n) (hB : R.P.natDegree ≤ B)
    (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D) :
    HasDenom (X ^ (q F ^ n * BlockSystem.normExp rowBlock (R.card_row L D Γ B T) id) *
      R.rowDen D g B n (R.dim L D Γ B T) ^ (R.dim L D Γ B T + 1)) (R.aux L ν D g Γ B T n) := by
  have hneg : ∀ {δ : A F} {y : KInf F}, HasDenom δ y → HasDenom δ (-y) := by
    rintro δ y ⟨P, rfl⟩
    exact ⟨-P, by rw [map_neg, neg_div]⟩
  apply hneg
  apply HasDenom.sum
  intro r _
  have hcof := BlockSystem.hasDenom_coeffVec rowBlock (R.card_row L D Γ B T) id
    (fun n x r => R.normEntry L ν D g n x r) (Sum.inl none) n
    (fun x hx r => R.hasDenom_matEntry L ν D g Γ B T hdn hB hPdeg x hx r) r
  have h := hcof.mul (R.hasDenom_alignedSum L D g Γ B T hdn hB hPdeg r)
  rw [pow_succ, ← mul_assoc]
  exact h

theorem natDegree_rowDen_le (D g B n d : ℕ) (hdn : d ≤ n) :
    (R.rowDen D g B n d).natDegree ≤
      D * (n * q F ^ n + (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree) * q F ^ n) +
        (B * scale F n + D * R.Q.natDegree * (g * q F ^ g) * q F ^ n) := by
  rw [rowDen, natDegree_mul (pow_ne_zero _ (Gden_ne_zero R.hQ d n)) (pow_ne_zero _ X_ne_zero),
    natDegree_pow, natDegree_X_pow]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (natDegree_Gden_le R.Q R.h₀ d n hdn))
    (Nat.add_le_add_left ?_ _)
  have hsum : ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ g * q F ^ g * q F ^ n := by
    calc ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j) ≤ ∑ _j ∈ Finset.Icc 1 g, q F ^ (n + g) :=
          Finset.sum_le_sum fun j hj => Nat.pow_le_pow_right Fintype.card_pos
            (by have := (Finset.mem_Icc.mp hj).2; omega)
      _ = g * q F ^ g * q F ^ n := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, pow_add, Nat.add_sub_cancel]
          ring
  calc D * R.Q.natDegree * ∑ j ∈ Finset.Icc 1 g, q F ^ (n + j)
      ≤ D * R.Q.natDegree * (g * q F ^ g * q F ^ n) := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

/-- **[P, §5.4]:** the arithmetic contradiction. If the first surviving index `ν` exceeds
`(d + 1)(D + B)`, the auxiliary value cannot have valuation `|c| θ^{-νM}` for all large `n`. -/
theorem false_of_aux (hB : R.P.natDegree ≤ B) (hPdeg : ∀ b, (R.P.coeff b).totalDegree ≤ D)
    (hbig : (R.dim L D Γ B T + 1) * (D + B) < ν) (cl : ℤ)
    (hval : ∀ᶠ n in atTop, w (R.aux L ν D g Γ B T n) = exp (cl - (scale F n * ν : ℕ))) :
    False := by
  set d := R.dim L D Γ B T
  set NE := BlockSystem.normExp rowBlock (R.card_row L D Γ B T) id
  set K : ℕ := NE + (d + 1) * (D * (d + 1) * (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree) +
    D * R.Q.natDegree * (g * q F ^ g))
  obtain ⟨n, hn, hnd, hnbig⟩ := (hval.and ((eventually_ge_atTop d).and
    (eventually_ge_atTop (K + cl.natAbs + 1)))).exists
  obtain ⟨P, hP⟩ := R.hasDenom_aux L ν D g Γ B T hnd hB hPdeg
  have hQ : (X ^ (q F ^ n * NE) * R.rowDen D g B n d ^ (d + 1) : A F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (R.rowDen_ne_zero D g B n d))
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hP
    rw [hP, map_zero] at hn
    exact exp_ne_zero hn.symm
  have hge := w_div_polynomial_ge P _ hP0 hQ
  rw [← hP, hn, exp_le_exp] at hge
  have hdeg : (X ^ (q F ^ n * NE) * R.rowDen D g B n d ^ (d + 1) : A F).natDegree ≤
      q F ^ n * NE + (d + 1) * (D * (n * q F ^ n + (d + 1) *
        (coeffBound R.Q * q F ^ d + 2 * R.Q.natDegree) * q F ^ n) +
        (B * scale F n + D * R.Q.natDegree * (g * q F ^ g) * q F ^ n)) := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (R.rowDen_ne_zero D g B n d)),
      natDegree_X_pow, natDegree_pow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (R.natDegree_rowDen_le D g B n d hnd)) _
  have hscale := (scale_bounds' (F := F) (n := n) (by omega)).1
  have hq : 1 ≤ q F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  -- integer bookkeeping
  have hdeg' := (Nat.cast_le (α := ℤ)).mpr hdeg
  have hscale' : ((n * q F ^ n : ℕ) : ℤ) < (scale F n : ℤ) := by exact_mod_cast hscale
  have hbig' : (((d + 1) * (D + B) : ℕ) : ℤ) + 1 ≤ (ν : ℤ) := by exact_mod_cast hbig
  have hnbig' : ((K + cl.natAbs + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hnbig
  have hq' : (1 : ℤ) ≤ (q F ^ n : ℕ) := by exact_mod_cast hq
  push_cast at hdeg' hscale' hbig' hnbig' hq' hge
  set Qn : ℤ := (q F : ℤ) ^ n
  set Mi : ℤ := (scale F n : ℤ)
  have hcl : cl ≤ |cl| := le_abs_self cl
  have hMi : 0 ≤ Mi := by positivity
  have hd1 : (0 : ℤ) ≤ (d : ℤ) + 1 := by positivity
  have hDB : (0 : ℤ) ≤ (D : ℤ) + B := by positivity
  have h1 : ((d : ℤ) + 1) * (D * (n * Qn)) ≤ ((d : ℤ) + 1) * (D * Mi) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale'.le (by positivity)) hd1
  have h2 : 0 ≤ ((ν : ℤ) - (((d : ℤ) + 1) * ((D : ℤ) + B) + 1)) * Mi :=
    mul_nonneg (by linarith) hMi
  have h3 : 0 ≤ ((n : ℤ) - ((K : ℤ) + |cl| + 1)) * Qn :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (|cl| + 1) * (Qn - 1) := mul_nonneg (by positivity) (by linarith)
  have hK : (K : ℤ) = (NE : ℤ) + ((d : ℤ) + 1) * (D * ((d : ℤ) + 1) *
      ((coeffBound R.Q : ℤ) * (q F : ℤ) ^ d + 2 * (R.Q.natDegree : ℤ)) +
      D * (R.Q.natDegree : ℤ) * (g * (q F : ℤ) ^ g)) := by simp [K]
  nlinarith

end KernelRel

end

end Carlitz
