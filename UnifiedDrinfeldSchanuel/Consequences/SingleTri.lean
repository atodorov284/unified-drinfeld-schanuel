module

public import UnifiedDrinfeldSchanuel.Consequences.IsogRel
public import UnifiedDrinfeldSchanuel.Consequences.HyperDerivExistence

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Lemma `tri` in rank `r` for separable coefficients (helpers for PE-S7a/b)

Preprint §`sec:series`, Lemma `tri`. Used by `obsAt_tri_sep_{arith,rel}` (`Consequences/Single.lean`).

Everything is reduced to an identity of coefficient sequences of additive series
`∑_m s_m Z^{q^m}` (`s : ℕ → C`). Write `c_n` for the coefficients of `e_φ`, `δ_m = θ^{q^m} - θ`,
`D_b(y)` for the coefficient of `w^b` in `D y`, and
* `Wseq b i k = (m ↦ D_b(c_{m-k})^{q^k} δ_m^{-i})` (zero for `m < k`); `Wseq b 0 k` is the `k`-fold
  Frobenius shift of `e_φ^{[b]}` and `Wseq 0 (a+1) (j+1) = colCoeff a j`;
* `hyperColSeq D a j` the coefficients of `F_{j+1}^{[a]}` (same as `hyperColCoeff` in `Single.lean`).

`triSpan G` is the `k̄`-span (`k̄ = algebraicClosure k C`) of all Frobenius shifts of the sequences
in `G`. Main sequence statement `colCoeff_mem_triSpan`: `colCoeff a j ∈ triSpan (gens ≤ a)`.
Route (all identities are sequence identities up to finitely supported sequences with algebraic
entries, which lie in the span since `inputCoeff` is a generator):
* `hyperDeriv_tel`: `D` applied to eq. `tel`, which gives `F_r^{[a]}` (`κ_r ≠ 0`);
* `hyperDeriv_crec_twist`: the `k`-fold twist of `D` applied to (crec), divided by `δ_m^{i+1}`;
  for `k ≥ 1` it solves for `Wseq b (i+1) k` (`b ≥ 1`, `δ_k ≠ 0`) and for `Wseq 0 (i+1) (k+r)`;
* `hyperCol_step`: `D(δ_m) · D(colCoeff 0 j m) = D(c_{m-j-1})^{q^{j+1}}` at order `w^a`, giving
  `F_{j+1}^{[a]} = colCoeff a j + ∑_{b ≥ 1, b q^{j+1} + t = a} Wseq b (t+1) (j+1)` (mod finite).
Then induction on the order `a` (`colCoeff_mem_triSpan`).
Evaluation (`valAt_isAlgebraic_of_mem_triSpan_{rel,arith}`) uses `TotR`/`Tot` linearity and
`frobSh` (`Drinfeld/PhaseC.lean`, `Consequences/IsogRel.lean`); setting (N) needs that the
generators are entire (`EntG_hyperExpCoeff`, `EntG_hyperColSeq`).
-/

namespace DenisAxSchanuel

open Classical

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Seq

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The Frobenius shifts of the sequences in `G`. -/
def triTw (G : Set (ℕ → C)) : Set (ℕ → C) := {s | ∃ k : ℕ, ∃ g ∈ G, s = frobSh Fq k g}

/-- The `k̄`-span of all Frobenius shifts of the sequences in `G`. -/
def triSpan (G : Set (ℕ → C)) : Submodule (algebraicClosure (RatFunc Fq) C) (ℕ → C) :=
  Submodule.span (algebraicClosure (RatFunc Fq) C) (triTw (Fq := Fq) G)

/-- Coefficients of `F_{j+1}^{[a]}` (equal to `DrinfeldData.hyperColCoeff` of `Single.lean`). -/
def hyperColSeq (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (a j : ℕ) : ℕ → C :=
  fun m => if h : φ.colCoeff 0 j m ∈ φ.coeffField then
    PowerSeries.coeff a (D.toHom ⟨φ.colCoeff 0 j m, h⟩) else 0

/-- The generators of Lemma `tri` up to order `a`, as coefficient sequences. -/
def triGenSeq (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (a : ℕ) :
    Set (ℕ → C) :=
  {DrinfeldData.inputCoeff} ∪ {s | ∃ b, b ≤ a ∧ s = φ.hyperExpCoeff D b} ∪
    {s | ∃ b j, b ≤ a ∧ j + 1 < φ.r ∧ s = hyperColSeq φ D b j}

/-- `δ_m = θ^{q^m} - θ`. -/
def triDelta (Fq : Type*) [Field Fq] [Fintype Fq] (C : Type*) [Field C] [Algebra (RatFunc Fq) C]
    (m : ℕ) : C :=
  theta Fq C ^ (Fintype.card Fq ^ m) - theta Fq C

/-- `D_b(κ_J)`. -/
def kapD (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b J : ℕ) : C :=
  PowerSeries.coeff b (D.toHom ⟨φ.κ J, IntermediateField.subset_adjoin _ _ ⟨J, rfl⟩⟩)

/-- `Wseq b i k = (m ↦ D_b(c_{m-k})^{q^k} δ_m^{-i})`, zero for `m < k`. -/
def Wseq (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b i k : ℕ) :
    ℕ → C :=
  fun m => if k ≤ m then
    φ.hyperExpCoeff D b (m - k) ^ (Fintype.card Fq ^ k) * (triDelta Fq C m)⁻¹ ^ i else 0

/-- `F_{j+1}^{[a]}` divided by `δ_m^i`. -/
def HWseq (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (j a i : ℕ) :
    ℕ → C :=
  fun m => hyperColSeq φ D a j m * (triDelta Fq C m)⁻¹ ^ i

/-- Finitely supported sequences with entries algebraic over `k`. -/
def FinAlg (E : ℕ → C) : Prop :=
  (∀ m, IsAlgebraic (RatFunc Fq) (E m)) ∧ ∃ N, ∀ m, N < m → E m = 0

/-! ### Basic facts -/

theorem triDelta_ne_zero {m : ℕ} (hm : 1 ≤ m) : triDelta Fq C m ≠ 0 := by
  have hm' : 1 < Fintype.card Fq ^ m :=
    Nat.one_lt_pow (by omega) (by have := two_le_card_G (Fq := Fq); omega)
  intro h
  have hinj : Function.Injective (algebraMap (RatFunc Fq) C) :=
    RingHom.injective (algebraMap (RatFunc Fq) C)
  have hzero : algebraMap (RatFunc Fq) C (RatFunc.X ^ (Fintype.card Fq ^ m) - RatFunc.X) = 0 := by
    rw [map_sub, map_pow]
    exact h
  have hpoly : (Polynomial.X ^ (Fintype.card Fq ^ m) - Polynomial.X : Polynomial Fq) = 0 := by
    refine RatFunc.algebraMap_injective Fq ?_
    apply hinj
    rw [map_zero]
    simpa [map_sub, map_pow, RatFunc.algebraMap_X] using hzero
  exact Polynomial.X_pow_sub_X_ne_zero hm' hpoly

theorem isAlgebraic_triDelta (m : ℕ) : IsAlgebraic (RatFunc Fq) (triDelta Fq C m) := by
  have : triDelta Fq C m =
      algebraMap (RatFunc Fq) C (RatFunc.X ^ (Fintype.card Fq ^ m) - RatFunc.X) := by
    rw [map_sub, map_pow]; rfl
  rw [this]
  exact isAlgebraic_algebraMap _

theorem expCoeff_mem_coeffField (φ : DrinfeldData Fq C) (n : ℕ) :
    φ.expCoeff n ∈ φ.coeffField := by
  have hθ : theta Fq C ∈ φ.coeffField := IntermediateField.algebraMap_mem _ RatFunc.X
  have hκ : ∀ j, φ.κ j ∈ φ.coeffField := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [DrinfeldData.expCoeff]; exact one_mem _
    | succ n =>
      rw [DrinfeldData.expCoeff]
      refine mul_mem (inv_mem (sub_mem (pow_mem hθ _) hθ)) (sum_mem fun j hj => ?_)
      exact mul_mem (hκ _) (pow_mem (ih _ (by omega)) _)

theorem colCoeff_mem_coeffField (φ : DrinfeldData Fq C) (a j m : ℕ) :
    φ.colCoeff a j m ∈ φ.coeffField := by
  have hθ : theta Fq C ∈ φ.coeffField := IntermediateField.algebraMap_mem _ RatFunc.X
  unfold DrinfeldData.colCoeff
  split_ifs
  · exact div_mem (pow_mem (expCoeff_mem_coeffField φ _) _)
      (pow_mem (sub_mem (pow_mem hθ _) hθ) _)
  · exact zero_mem _

/-- `D θ = θ + w`. -/
theorem hyperDeriv_theta (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) :
    D.toHom (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra RatFunc.X) =
      PowerSeries.C (theta Fq C) + PowerSeries.X := by
  ext j
  have h := D.coeff_algebraMap RatFunc.X j
  rw [h, CarlitzAxSchanuelB.hasseDerivRat, CarlitzAxSchanuelB.taylorHom_RatFunc_X]
  rcases j with _ | _ | j
  · simp [theta]
  · simp
  · simp [PowerSeries.coeff_X]

theorem triDelta_mem (φ : DrinfeldData Fq C) (m : ℕ) : triDelta Fq C m ∈ φ.coeffField := by
  have hθ : theta Fq C ∈ φ.coeffField := IntermediateField.algebraMap_mem _ RatFunc.X
  exact sub_mem (pow_mem hθ _) hθ

theorem coeff_pow_card_pow' (f : PowerSeries C) (J β : ℕ) :
    PowerSeries.coeff β (f ^ (Fintype.card Fq ^ J)) =
      if Fintype.card Fq ^ J ∣ β then
        PowerSeries.coeff (β / Fintype.card Fq ^ J) f ^ (Fintype.card Fq ^ J) else 0 := by
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have hp0 : ringChar Fq ≠ 0 := hp.ne_zero
  rw [hq, ← pow_mul]
  have hcoeff := congrArg (PowerSeries.coeff β)
    (PowerSeries.map_iterateFrobenius_expand (R := C) (ringChar Fq) hp0 f ((n' : ℕ) * J))
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, iterateFrobenius_def] at hcoeff
  rw [← hcoeff]
  split_ifs
  · rfl
  · exact zero_pow (pow_ne_zero _ hp0)

theorem add_pow_card_pow_PS (f g : PowerSeries C) (m : ℕ) :
    (f + g) ^ (Fintype.card Fq ^ m) = f ^ (Fintype.card Fq ^ m) + g ^ (Fintype.card Fq ^ m) := by
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hq⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP (PowerSeries C) (ringChar Fq) :=
    charP_of_injective_ringHom (f := PowerSeries.C (R := C))
      (fun a b h => by simpa using congrArg PowerSeries.constantCoeff h) _
  rw [hq, ← pow_mul]
  exact add_pow_char_pow _ _ _ _

/-- `D δ_m = δ_m + w^{q^m} - w`. -/
theorem hyperDeriv_delta (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (m : ℕ) :
    D.toHom ⟨triDelta Fq C m, triDelta_mem φ m⟩ =
      PowerSeries.C (triDelta Fq C m) + PowerSeries.X ^ (Fintype.card Fq ^ m) - PowerSeries.X := by
  have e : (⟨triDelta Fq C m, triDelta_mem φ m⟩ : φ.coeffField.toSubalgebra) =
      (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra RatFunc.X) ^ (Fintype.card Fq ^ m) -
        algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra RatFunc.X := by
    apply Subtype.ext
    simp [triDelta, theta]
  rw [e, map_sub, map_pow, hyperDeriv_theta, add_pow_card_pow_PS, ← map_pow, triDelta, map_sub]
  ring

/-- Power series with all coefficients algebraic over `k`. -/
def algCoeffSubring (Fq : Type*) [Field Fq] [Fintype Fq] (C : Type*) [Field C]
    [Algebra (RatFunc Fq) C] : Subring (PowerSeries C) where
  carrier := {g | ∀ n, PowerSeries.coeff n g ∈ algebraicClosure (RatFunc Fq) C}
  mul_mem' {g h} hg hh n := by
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (hg _) (hh _)
  one_mem' n := by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {g h} hg hh n := by rw [map_add]; exact add_mem (hg n) (hh n)
  zero_mem' n := by rw [map_zero]; exact zero_mem _
  neg_mem' {g} hg n := by rw [map_neg]; exact neg_mem (hg n)

theorem mem_algCoeffSubring_of_mul_eq_one {g h : PowerSeries C}
    (hg : g ∈ algCoeffSubring Fq C) (hgh : g * h = 1) : h ∈ algCoeffSubring Fq C := by
  have h0 : PowerSeries.constantCoeff g ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hc := congrArg (PowerSeries.coeff n) hgh
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at hc
  simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  have hrest : ∑ i ∈ Finset.range n, PowerSeries.coeff (i + 1) g * PowerSeries.coeff (n - (i + 1)) h
      ∈ algebraicClosure (RatFunc Fq) C :=
    sum_mem fun i hi => mul_mem (hg _) (ih _ (by rw [Finset.mem_range] at hi; omega))
  have e : PowerSeries.coeff n h = (PowerSeries.constantCoeff g)⁻¹ *
      (PowerSeries.coeff n 1 - ∑ i ∈ Finset.range n,
        PowerSeries.coeff (i + 1) g * PowerSeries.coeff (n - (i + 1)) h) := by
    rw [← hc]; field_simp; ring
  rw [e]
  refine mul_mem (inv_mem ?_) (sub_mem ?_ hrest)
  · have := hg 0; rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  · exact (algCoeffSubring Fq C).one_mem n

/-- **Algebraicity of hyperderivatives** (separable coefficients): every coefficient of `D y`,
`y ∈ k(κ)`, is algebraic over `k`. Route: the set of `y` with `D y` in the range of
`PowerSeries.map (algebraicClosure k C).val` is a subfield (`PowerSeries.map_inv`) containing `k`
(Taylor coefficients lie in `k`); for `κ_j` with separable minimal polynomial `μ`, compare the
coefficient of `w^b` in `μ^{D}(D κ_j) = 0` (`Polynomial.binomExpansion`): it is
`μ'(κ_j) D_b(κ_j)` plus a polynomial in the lower coefficients. -/
theorem isAlgebraic_coeff_hyperDeriv (φ : DrinfeldData Fq C)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (y : φ.coeffField.toSubalgebra) (b : ℕ) :
    IsAlgebraic (RatFunc Fq) (PowerSeries.coeff b (D.toHom y)) := by
  set Kb := algebraicClosure (RatFunc Fq) C
  set Sg := algCoeffSubring Fq C
  have hκmem : ∀ j, φ.κ j ∈ φ.coeffField := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have htay : ∀ c : RatFunc Fq,
      D.toHom (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra c) ∈ Sg := fun c n => by
    rw [D.coeff_algebraMap]
    exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap _)
  -- Hensel step for the generators
  have hgen : ∀ j, D.toHom ⟨φ.κ j, hκmem j⟩ ∈ Sg := by
    intro j
    set y : φ.coeffField.toSubalgebra := ⟨φ.κ j, hκmem j⟩
    set z := D.toHom y
    set P := minpoly (RatFunc Fq) (φ.κ j)
    have hsepP : P.Separable := hsep j
    set τ : RatFunc Fq →+* PowerSeries C :=
      D.toHom.comp (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra)
    have hPz : (P.map τ).eval z = 0 := by
      have e : (P.map τ).eval z = D.toHom (Polynomial.aeval y P) := by
        rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have h0 : Polynomial.aeval y P = 0 := by
        apply Subtype.ext
        rw [Polynomial.aeval_subalgebra_coe]
        exact minpoly.aeval _ _
      rw [e, h0, map_zero]
    have hτ0 : (PowerSeries.constantCoeff (R := C)).comp τ = algebraMap (RatFunc Fq) C := by
      ext c
      simp [τ, D.constantCoeff_toHom]
    have hcc : ∀ (Q : Polynomial (RatFunc Fq)) (a : PowerSeries C),
        PowerSeries.constantCoeff ((Q.map τ).eval a) =
          Polynomial.aeval (PowerSeries.constantCoeff a) Q := by
      intro Q a
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, hτ0, Polynomial.aeval_def]
    have hz0 : PowerSeries.constantCoeff z = φ.κ j := D.constantCoeff_toHom y
    have hP' : Polynomial.aeval (φ.κ j) (Polynomial.derivative P) ≠ 0 :=
      hsepP.aeval_derivative_ne_zero (minpoly.aeval _ _)
    have hκKb : φ.κ j ∈ Kb := mem_algebraicClosure_iff.2 (φ.κ_alg j)
    have hP'Kb : Polynomial.aeval (φ.κ j) (Polynomial.derivative P) ∈ Kb := by
      have := Polynomial.aeval_algHom_apply Kb.val (⟨φ.κ j, hκKb⟩ : Kb) (Polynomial.derivative P)
      rw [IntermediateField.coe_val] at this
      erw [this]
      exact (Polynomial.aeval (⟨φ.κ j, hκKb⟩ : Kb) (Polynomial.derivative P)).2
    have hevalmem : ∀ (Q : Polynomial (RatFunc Fq)) (a : PowerSeries C), a ∈ Sg →
        (Q.map τ).eval a ∈ Sg := by
      intro Q a ha
      rw [Polynomial.eval_eq_sum_range]
      refine sum_mem fun i _ => mul_mem ?_ (pow_mem ha _)
      rw [Polynomial.coeff_map]
      exact htay _
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz0]; exact hκKb
    set a : PowerSeries C := (z.trunc n : PowerSeries C)
    set z' : PowerSeries C := PowerSeries.mk fun i => PowerSeries.coeff (i + n) z
    have ha : a ∈ Sg := fun i => by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with h
      · exact ih i h
      · exact zero_mem _
    have hz : z = a + PowerSeries.X ^ n * z' := by
      rw [add_comm]; exact PowerSeries.eq_X_pow_mul_shift_add_trunc n z
    obtain ⟨c, hc⟩ := Polynomial.binomExpansion (P.map τ) a (PowerSeries.X ^ n * z')
    rw [← hz, hPz] at hc
    have hc' := congrArg (PowerSeries.coeff n) hc
    rw [map_zero, map_add, map_add, Polynomial.derivative_map] at hc'
    have e2 : PowerSeries.coeff n ((P.derivative.map τ).eval a * (PowerSeries.X ^ n * z')) =
        Polynomial.aeval (φ.κ j) (Polynomial.derivative P) * PowerSeries.coeff n z := by
      rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hcc]
      congr 1
      · congr 1
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
          PowerSeries.coeff_trunc, if_pos hn, PowerSeries.coeff_zero_eq_constantCoeff_apply, hz0]
      · simp [z']
    have e3 : PowerSeries.coeff n (c * (PowerSeries.X ^ n * z') ^ 2) = 0 := by
      rw [mul_pow, ← pow_mul, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [e2, e3, add_zero] at hc'
    have e4 : PowerSeries.coeff n z = -(PowerSeries.coeff n ((P.map τ).eval a)) *
        (Polynomial.aeval (φ.κ j) (Polynomial.derivative P))⁻¹ := by
      field_simp
      linear_combination -hc'
    rw [e4]
    exact mul_mem (neg_mem (hevalmem P a ha n)) (inv_mem hP'Kb)
  -- all of `k(κ)`
  have hall : ∀ x (hx : x ∈ IntermediateField.adjoin (RatFunc Fq) (Set.range φ.κ)),
      D.toHom ⟨x, hx⟩ ∈ Sg := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hgen j
    | algebraMap c => exact htay c
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, add_mem hx hy⟩ : φ.coeffField.toSubalgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, mul_mem hx hy⟩ : φ.coeffField.toSubalgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e, map_mul]; exact mul_mem ihx ihy
    | inv x hx ih =>
      by_cases h0 : x = 0
      · have e : (⟨x⁻¹, show x⁻¹ ∈ φ.coeffField from inv_mem hx⟩ : φ.coeffField.toSubalgebra) = 0 :=
          Subtype.ext (by simp [h0])
        rw [e, map_zero]; exact zero_mem _
      · refine mem_algCoeffSubring_of_mul_eq_one ih ?_
        rw [← map_mul]
        have e : (⟨x, hx⟩ * ⟨x⁻¹, show x⁻¹ ∈ φ.coeffField from inv_mem hx⟩ : φ.coeffField.toSubalgebra) = 1 :=
          Subtype.ext (mul_inv_cancel₀ h0)
        rw [e, map_one]
  exact mem_algebraicClosure_iff.1 (hall y.1 y.2 b)

theorem hyperExpCoeff_zero (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) :
    φ.hyperExpCoeff D 0 = φ.expCoeff := by
  funext m
  unfold DrinfeldData.hyperExpCoeff
  rw [dif_pos (expCoeff_mem_coeffField φ m), PowerSeries.coeff_zero_eq_constantCoeff_apply,
    D.constantCoeff_toHom]

theorem Wseq_zero_right (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (b k : ℕ) : Wseq φ D b 0 k = frobSh Fq k (φ.hyperExpCoeff D b) := by
  funext m
  simp [Wseq, frobSh_apply]

theorem Wseq_colCoeff (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (a j : ℕ) :
    Wseq φ D 0 (a + 1) (j + 1) = φ.colCoeff a j := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  funext m
  simp only [Wseq, DrinfeldData.colCoeff, hyperExpCoeff_zero, hQ, triDelta]
  split_ifs <;> simp [div_eq_mul_inv, inv_pow]

theorem HWseq_zero (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (j a : ℕ) : HWseq φ D j a 0 = hyperColSeq φ D a j := by
  funext m
  simp [HWseq]

/-! ### Algebraic entries -/

theorem isAlgebraic_Wseq (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b i k m : ℕ) :
    IsAlgebraic (RatFunc Fq) (Wseq φ D b i k m) := by
  apply mem_algebraicClosure_iff.1
  unfold Wseq
  split_ifs
  · refine mul_mem (pow_mem ?_ _)
      (pow_mem (inv_mem (mem_algebraicClosure_iff.2 (isAlgebraic_triDelta m))) _)
    unfold DrinfeldData.hyperExpCoeff
    rw [dif_pos (expCoeff_mem_coeffField φ _)]
    exact mem_algebraicClosure_iff.2 (isAlgebraic_coeff_hyperDeriv φ hsep D _ b)
  · exact zero_mem _

theorem isAlgebraic_HWseq (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (j a i m : ℕ) :
    IsAlgebraic (RatFunc Fq) (HWseq φ D j a i m) := by
  apply mem_algebraicClosure_iff.1
  unfold HWseq
  refine mul_mem ?_ (pow_mem (inv_mem (mem_algebraicClosure_iff.2 (isAlgebraic_triDelta m))) _)
  unfold hyperColSeq
  split_ifs
  · exact mem_algebraicClosure_iff.2 (isAlgebraic_coeff_hyperDeriv φ hsep D _ a)
  · exact zero_mem _

theorem isAlgebraic_kapD (φ : DrinfeldData Fq C) (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b J : ℕ) :
    IsAlgebraic (RatFunc Fq) (kapD φ D b J) :=
  isAlgebraic_coeff_hyperDeriv φ hsep D _ b

/-! ### The sequence identities -/

/-- Eq. `tel` coefficientwise (copy of `colCoeff_tel_coeff` of `Single.lean`). -/
theorem triTel_coeff (φ : DrinfeldData Fq C) (m : ℕ) :
    ∑ J ∈ Finset.range φ.r, φ.κ (J + 1) * φ.colCoeff 0 J m =
      φ.expCoeff m - (DrinfeldData.inputCoeff m : C) := by
  classical
  cases m with
  | zero =>
    simp [DrinfeldData.colCoeff, DrinfeldData.expCoeff, DrinfeldData.inputCoeff]
  | succ n =>
    have hin : (DrinfeldData.inputCoeff (n + 1) : C) = 0 := by
      simp [DrinfeldData.inputCoeff]
    have hfilt : (Finset.range φ.r).filter (fun j => j + 1 ≤ n + 1) =
        Finset.range (min (n + 1) φ.r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hin, sub_zero, DrinfeldData.expCoeff, ← hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [DrinfeldData.colCoeff, zero_add, pow_one]
    split_ifs with h
    · rw [show n + 1 - (j + 1) = n - j by omega, div_eq_mul_inv]
      ring
    · simp

theorem inputCoeff_mem_coeffField (φ : DrinfeldData Fq C) (m : ℕ) :
    (DrinfeldData.inputCoeff m : C) ∈ φ.coeffField := by
  unfold DrinfeldData.inputCoeff
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- `D` applied to eq. `tel` (coefficient of `w^a`, exact). -/
theorem hyperDeriv_tel (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (a m : ℕ) :
    φ.hyperExpCoeff D a m = (if a = 0 then DrinfeldData.inputCoeff m else 0) +
      ∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (a + 1),
        kapD φ D β (J + 1) * hyperColSeq φ D (a - β) J m := by
  have hc := expCoeff_mem_coeffField φ m
  have hcol : ∀ J, φ.colCoeff 0 J m ∈ φ.coeffField := fun J => colCoeff_mem_coeffField φ 0 J m
  have hκ : ∀ J, φ.κ J ∈ φ.coeffField := fun J => IntermediateField.subset_adjoin _ _ ⟨J, rfl⟩
  have hin := inputCoeff_mem_coeffField φ m
  have heq : (⟨φ.expCoeff m, hc⟩ : φ.coeffField.toSubalgebra) = ⟨_, hin⟩ +
      ∑ J ∈ Finset.range φ.r, (⟨φ.κ (J + 1), hκ _⟩ : φ.coeffField.toSubalgebra) * ⟨φ.colCoeff 0 J m, hcol J⟩ := by
    apply Subtype.ext
    rw [Subalgebra.coe_add]
    push_cast
    rw [triTel_coeff]; ring
  have hD := congrArg (fun y => PowerSeries.coeff a (D.toHom y)) heq
  simp only [map_add, map_sum, map_mul, PowerSeries.coeff_mul] at hD
  unfold DrinfeldData.hyperExpCoeff
  rw [dif_pos hc, hD]
  congr 1
  · unfold DrinfeldData.inputCoeff
    by_cases hm : m = 0
    · have : (⟨(if m = 0 then 1 else 0 : C), hin⟩ : φ.coeffField.toSubalgebra) = 1 := Subtype.ext (by simp [hm])
      rw [this, map_one]
      simp [hm, PowerSeries.coeff_one]
    · have : (⟨(if m = 0 then 1 else 0 : C), hin⟩ : φ.coeffField.toSubalgebra) = 0 := Subtype.ext (by simp [hm])
      rw [this, map_zero]
      simp [hm]
  · refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [kapD, hyperColSeq, dif_pos (hcol J)]

theorem crec_ite (φ : DrinfeldData Fq C) (hs : φ.s = 1) {n : ℕ} (hn : 1 ≤ n) :
    triDelta Fq C n * φ.expCoeff n = ∑ J ∈ Finset.range φ.r, φ.κ (J + 1) *
      (if J + 1 ≤ n then φ.expCoeff (n - (J + 1)) ^ (Fintype.card Fq ^ (J + 1)) else 0) := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hfilt : (Finset.range φ.r).filter (fun j => j + 1 ≤ n + 1) =
      Finset.range (min (n + 1) φ.r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [DrinfeldData.expCoeff, triDelta, ← hQ, mul_inv_cancel_left₀ ?_, ← hfilt, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [show n + 1 - (j + 1) = n - j by omega]
    · simp
  · have := triDelta_ne_zero (Fq := Fq) (C := C) (m := n + 1) (by omega)
    rwa [triDelta, ← hQ] at this

/-- (crec) after `D`, coefficient of `w^b`. -/
theorem crec_coeff (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) :
    triDelta Fq C n * φ.hyperExpCoeff D b n +
        (if Fintype.card Fq ^ n ≤ b then φ.hyperExpCoeff D (b - Fintype.card Fq ^ n) n else 0) -
        (if 1 ≤ b then φ.hyperExpCoeff D (b - 1) n else 0) =
      ∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (b + 1),
        (if Fintype.card Fq ^ (J + 1) ∣ β then kapD φ D (b - β) (J + 1) *
          (if J + 1 ≤ n then
            φ.hyperExpCoeff D (β / Fintype.card Fq ^ (J + 1)) (n - (J + 1)) ^
              (Fintype.card Fq ^ (J + 1)) else 0) else 0) := by
  have hc : ∀ n, φ.expCoeff n ∈ φ.coeffField := expCoeff_mem_coeffField φ
  have hκ : ∀ J, φ.κ J ∈ φ.coeffField := fun J => IntermediateField.subset_adjoin _ _ ⟨J, rfl⟩
  have heq : (⟨triDelta Fq C n, triDelta_mem φ n⟩ : φ.coeffField.toSubalgebra) * ⟨_, hc n⟩ =
      ∑ J ∈ Finset.range φ.r,
        (if J + 1 ≤ n then (⟨_, hc (n - (J + 1))⟩ : φ.coeffField.toSubalgebra) ^
          (Fintype.card Fq ^ (J + 1)) else 0) * ⟨φ.κ (J + 1), hκ _⟩ := by
    apply Subtype.ext
    push_cast
    rw [crec_ite φ hs hn]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp [mul_comm]
  have hD := congrArg (fun y => PowerSeries.coeff b (D.toHom y)) heq
  simp only [map_mul, map_sum, hyperDeriv_delta, add_mul, sub_mul, map_add, map_sub,
    PowerSeries.coeff_C_mul] at hD
  have hX : ∀ f : PowerSeries C, PowerSeries.coeff b (PowerSeries.X * f) =
      if 1 ≤ b then PowerSeries.coeff (b - 1) f else 0 := fun f => by
    simpa using PowerSeries.coeff_X_pow_mul' f 1 b
  rw [PowerSeries.coeff_X_pow_mul', hX] at hD
  have hDc : ∀ γ n, PowerSeries.coeff γ (D.toHom ⟨φ.expCoeff n, hc n⟩) = φ.hyperExpCoeff D γ n :=
    fun γ n => by unfold DrinfeldData.hyperExpCoeff; rw [dif_pos (hc n)]
  simp only [hDc] at hD
  rw [hD]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [apply_ite D.toHom, map_pow, map_zero]
  by_cases h2 : J + 1 ≤ n
  · simp only [h2, if_true, coeff_pow_card_pow', hDc]
    split_ifs <;> simp [kapD, mul_comm]
  · simp only [h2, if_false, map_zero, mul_zero, zero_mul]
    split_ifs <;> rfl

theorem sub_pow_card_pow_G' (x y : C) (k : ℕ) :
    (x - y) ^ (Fintype.card Fq ^ k) = x ^ (Fintype.card Fq ^ k) - y ^ (Fintype.card Fq ^ k) := by
  have h := add_pow_card_pow_G Fq (x - y) y k
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem triDelta_pow (n k : ℕ) :
    triDelta Fq C n ^ (Fintype.card Fq ^ k) = triDelta Fq C (n + k) - triDelta Fq C k := by
  rw [triDelta, sub_pow_card_pow_G', ← pow_mul, ← pow_add, triDelta, triDelta]
  ring

theorem ite_pow_card_pow (p : Prop) [Decidable p] (x : C) (k : ℕ) :
    (if p then x else 0) ^ (Fintype.card Fq ^ k) = if p then x ^ (Fintype.card Fq ^ k) else 0 := by
  split_ifs
  · rfl
  · exact zero_pow (pow_ne_zero _ Fintype.card_ne_zero)

theorem crec_twist_eq (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b i k m : ℕ) (hm : k + b < m) :
    Wseq φ D b i k m - triDelta Fq C k * Wseq φ D b (i + 1) k m -
          (if b = 0 then 0 else Wseq φ D (b - 1) (i + 1) k m) =
        ∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (b + 1),
          (if Fintype.card Fq ^ (J + 1) ∣ β then
            kapD φ D (b - β) (J + 1) ^ (Fintype.card Fq ^ k) *
              Wseq φ D (β / Fintype.card Fq ^ (J + 1)) (i + 1) (k + (J + 1)) m else 0) := by
  have hQ1 : 1 < Fintype.card Fq := by have := two_le_card_G (Fq := Fq); omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
  have hn : 1 ≤ n := by omega
  have hbn : ¬ Fintype.card Fq ^ n ≤ b := by have := Nat.lt_pow_self (n := n) hQ1; omega
  have key := crec_coeff φ hs D hn b
  rw [if_neg hbn, add_zero] at key
  have key2 := congrArg (fun y => y ^ (Fintype.card Fq ^ k)) key
  simp only [sub_pow_card_pow_G', sum_pow_card_pow_G Fq, mul_pow, ite_pow_card_pow,
    triDelta_pow] at key2
  have hδm : triDelta Fq C (n + k) ≠ 0 := triDelta_ne_zero (by omega)
  set I := (triDelta Fq C (n + k))⁻¹ ^ (i + 1) with hI
  have hIi : (triDelta Fq C (n + k))⁻¹ ^ i = triDelta Fq C (n + k) * I := by
    rw [hI, pow_succ, ← mul_assoc, mul_comm (triDelta Fq C (n + k)), mul_assoc,
      mul_inv_cancel₀ hδm, mul_one]
  have hL : Wseq φ D b i k (n + k) - triDelta Fq C k * Wseq φ D b (i + 1) k (n + k) -
      (if b = 0 then 0 else Wseq φ D (b - 1) (i + 1) k (n + k)) =
      ((triDelta Fq C (n + k) - triDelta Fq C k) * φ.hyperExpCoeff D b n ^ Fintype.card Fq ^ k -
        (if 1 ≤ b then φ.hyperExpCoeff D (b - 1) n ^ Fintype.card Fq ^ k else 0)) * I := by
    simp only [Wseq, if_pos (show k ≤ n + k by omega), Nat.add_sub_cancel, hIi]
    by_cases hb : b = 0
    · simp only [hb, if_true, show ¬ 1 ≤ 0 by omega, if_false]; ring
    · simp only [hb, if_false, show 1 ≤ b by omega, if_true]; ring
  have hR : ∀ J ∈ Finset.range φ.r, ∀ β ∈ Finset.range (b + 1),
      (if Fintype.card Fq ^ (J + 1) ∣ β then kapD φ D (b - β) (J + 1) ^ Fintype.card Fq ^ k *
        Wseq φ D (β / Fintype.card Fq ^ (J + 1)) (i + 1) (k + (J + 1)) (n + k) else 0) =
      (if Fintype.card Fq ^ (J + 1) ∣ β then kapD φ D (b - β) (J + 1) ^ Fintype.card Fq ^ k *
        (if J + 1 ≤ n then (φ.hyperExpCoeff D (β / Fintype.card Fq ^ (J + 1)) (n - (J + 1)) ^ Fintype.card Fq ^ (J + 1)) ^
          Fintype.card Fq ^ k else 0) else 0) * I := by
    intro J _ β _
    simp only [Wseq]
    by_cases h1 : Fintype.card Fq ^ (J + 1) ∣ β
    · by_cases h2 : J + 1 ≤ n
      · simp only [h1, h2, if_true, if_pos (show k + (J + 1) ≤ n + k by omega)]
        rw [show n + k - (k + (J + 1)) = n - (J + 1) by omega, ← pow_mul, ← pow_add,
          add_comm (J + 1) k]
        ring
      · simp only [h1, h2, if_true, if_false, if_neg (show ¬ k + (J + 1) ≤ n + k by omega)]
        ring
    · simp only [h1, if_false, zero_mul]
  rw [hL, Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun β hβ => hR J hJ β hβ]
  simp only [← Finset.sum_mul]
  rw [key2]

/-- The `k`-fold twist of `D` applied to (crec), coefficient of `w^b`, divided by `δ_m^{i+1}`
(up to a finitely supported error with algebraic entries). -/
theorem hyperDeriv_crec_twist (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (b i k : ℕ) :
    ∃ E : ℕ → C, FinAlg (Fq := Fq) E ∧ ∀ m,
      Wseq φ D b i k m - triDelta Fq C k * Wseq φ D b (i + 1) k m -
          (if b = 0 then 0 else Wseq φ D (b - 1) (i + 1) k m) =
        ∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (b + 1),
          (if Fintype.card Fq ^ (J + 1) ∣ β then
            kapD φ D (b - β) (J + 1) ^ (Fintype.card Fq ^ k) *
              Wseq φ D (β / Fintype.card Fq ^ (J + 1)) (i + 1) (k + (J + 1)) m else 0) + E m := by
  refine ⟨fun m => (Wseq φ D b i k m - triDelta Fq C k * Wseq φ D b (i + 1) k m -
          (if b = 0 then 0 else Wseq φ D (b - 1) (i + 1) k m)) -
        ∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (b + 1),
          (if Fintype.card Fq ^ (J + 1) ∣ β then
            kapD φ D (b - β) (J + 1) ^ (Fintype.card Fq ^ k) *
              Wseq φ D (β / Fintype.card Fq ^ (J + 1)) (i + 1) (k + (J + 1)) m else 0),
    ⟨fun m => ?_, k + b, fun m hm => ?_⟩, fun m => by ring⟩
  · have hW := fun b i k m => mem_algebraicClosure_iff.2 (isAlgebraic_Wseq φ hsep D b i k m)
    apply mem_algebraicClosure_iff.1
    refine sub_mem (sub_mem (sub_mem (hW _ _ _ _) (mul_mem
      (mem_algebraicClosure_iff.2 (isAlgebraic_triDelta k)) (hW _ _ _ _))) ?_)
      (sum_mem fun J _ => sum_mem fun β _ => ?_)
    · split_ifs
      · exact zero_mem _
      · exact hW _ _ _ _
    · split_ifs
      · exact mul_mem (pow_mem (mem_algebraicClosure_iff.2 (isAlgebraic_kapD φ hsep D _ _)) _)
          (hW _ _ _ _)
      · exact zero_mem _
  · simp only
    rw [crec_twist_eq φ hs D b i k m hm, sub_self]

theorem col_coeff (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (j a m : ℕ) (hm : j + 1 ≤ m) :
    triDelta Fq C m * hyperColSeq φ D a j m +
        (if Fintype.card Fq ^ m ≤ a then hyperColSeq φ D (a - Fintype.card Fq ^ m) j m else 0) -
        (if 1 ≤ a then hyperColSeq φ D (a - 1) j m else 0) =
      if Fintype.card Fq ^ (j + 1) ∣ a then
        φ.hyperExpCoeff D (a / Fintype.card Fq ^ (j + 1)) (m - (j + 1)) ^ (Fintype.card Fq ^ (j + 1))
      else 0 := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  have hc : ∀ n, φ.expCoeff n ∈ φ.coeffField := expCoeff_mem_coeffField φ
  have hcol := colCoeff_mem_coeffField φ 0 j m
  have hδ : triDelta Fq C m ≠ 0 := triDelta_ne_zero (by omega)
  have heq : (⟨triDelta Fq C m, triDelta_mem φ m⟩ : φ.coeffField.toSubalgebra) *
      ⟨_, hcol⟩ = (⟨_, hc (m - (j + 1))⟩ : φ.coeffField.toSubalgebra) ^ (Fintype.card Fq ^ (j + 1)) := by
    apply Subtype.ext
    push_cast
    simp only [DrinfeldData.colCoeff, if_pos hm, hQ, zero_add, pow_one]
    rw [← triDelta, mul_div_cancel₀ _ hδ]
  have hD := congrArg (fun y => PowerSeries.coeff a (D.toHom y)) heq
  simp only [map_mul, map_pow, hyperDeriv_delta, add_mul, sub_mul, map_add, map_sub,
    PowerSeries.coeff_C_mul] at hD
  have hX : ∀ f : PowerSeries C, PowerSeries.coeff a (PowerSeries.X * f) =
      if 1 ≤ a then PowerSeries.coeff (a - 1) f else 0 := fun f => by
    simpa using PowerSeries.coeff_X_pow_mul' f 1 a
  rw [PowerSeries.coeff_X_pow_mul', hX, coeff_pow_card_pow'] at hD
  have hH : ∀ x, PowerSeries.coeff x (D.toHom ⟨φ.colCoeff 0 j m, hcol⟩) = hyperColSeq φ D x j m :=
    fun x => by unfold hyperColSeq; rw [dif_pos hcol]
  have hDc : ∀ γ n, PowerSeries.coeff γ (D.toHom ⟨φ.expCoeff n, hc n⟩) = φ.hyperExpCoeff D γ n :=
    fun γ n => by unfold DrinfeldData.hyperExpCoeff; rw [dif_pos (hc n)]
  simp only [hH, hDc] at hD
  exact hD

theorem hyperColSeq_of_lt (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (a j m : ℕ) (hm : m < j + 1) : hyperColSeq φ D a j m = 0 := by
  have h0 : φ.colCoeff 0 j m = 0 := by
    simp [DrinfeldData.colCoeff, show ¬ j + 1 ≤ m by omega]
  unfold hyperColSeq
  rw [dif_pos (colCoeff_mem_coeffField φ 0 j m)]
  have : (⟨φ.colCoeff 0 j m, colCoeff_mem_coeffField φ 0 j m⟩ : φ.coeffField.toSubalgebra) = 0 :=
    Subtype.ext h0
  rw [this, map_zero, map_zero]

/-- One step of the expansion of `F_{j+1}^{[a]}` (up to a finitely supported error). -/
theorem hyperCol_step (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (j a i : ℕ) :
    ∃ E : ℕ → C, FinAlg (Fq := Fq) E ∧ ∀ m,
      HWseq φ D j a i m = (if a = 0 then 0 else HWseq φ D j (a - 1) (i + 1) m) +
        (if Fintype.card Fq ^ (j + 1) ∣ a then
          Wseq φ D (a / Fintype.card Fq ^ (j + 1)) (i + 1) (j + 1) m else 0) + E m := by
  refine ⟨fun m => HWseq φ D j a i m - (if a = 0 then 0 else HWseq φ D j (a - 1) (i + 1) m) -
      (if Fintype.card Fq ^ (j + 1) ∣ a then
          Wseq φ D (a / Fintype.card Fq ^ (j + 1)) (i + 1) (j + 1) m else 0),
    ⟨fun m => ?_, a, fun m hm => ?_⟩, fun m => by ring⟩
  · have hW := fun b i k m => mem_algebraicClosure_iff.2 (isAlgebraic_Wseq φ hsep D b i k m)
    have hH := fun j a i m => mem_algebraicClosure_iff.2 (isAlgebraic_HWseq φ hsep D j a i m)
    apply mem_algebraicClosure_iff.1
    refine sub_mem (sub_mem (hH _ _ _ _) ?_) ?_
    · split_ifs
      · exact zero_mem _
      · exact hH _ _ _ _
    · split_ifs
      · exact hW _ _ _ _
      · exact zero_mem _
  · simp only
    by_cases hjm : j + 1 ≤ m
    · have hQ1 : 1 < Fintype.card Fq := by have := two_le_card_G (Fq := Fq); omega
      have ham : ¬ Fintype.card Fq ^ m ≤ a := by have := Nat.lt_pow_self (n := m) hQ1; omega
      have key := col_coeff φ hs D j a m hjm
      rw [if_neg ham, add_zero] at key
      have hδm : triDelta Fq C m ≠ 0 := triDelta_ne_zero (by omega)
      have hIi : (triDelta Fq C m)⁻¹ ^ i =
          triDelta Fq C m * (triDelta Fq C m)⁻¹ ^ (i + 1) := by
        rw [pow_succ, ← mul_assoc, mul_comm (triDelta Fq C m), mul_assoc,
          mul_inv_cancel₀ hδm, mul_one]
      have e : HWseq φ D j a i m - (if a = 0 then 0 else HWseq φ D j (a - 1) (i + 1) m) -
          (if Fintype.card Fq ^ (j + 1) ∣ a then
            Wseq φ D (a / Fintype.card Fq ^ (j + 1)) (i + 1) (j + 1) m else 0) =
          ((triDelta Fq C m * hyperColSeq φ D a j m -
            if 1 ≤ a then hyperColSeq φ D (a - 1) j m else 0) -
            (if Fintype.card Fq ^ (j + 1) ∣ a then
              φ.hyperExpCoeff D (a / Fintype.card Fq ^ (j + 1)) (m - (j + 1)) ^
                (Fintype.card Fq ^ (j + 1)) else 0)) * (triDelta Fq C m)⁻¹ ^ (i + 1) := by
        simp only [HWseq, Wseq, if_pos hjm, hIi]
        by_cases ha : a = 0
        · simp only [ha, if_true, show ¬ 1 ≤ 0 by omega, if_false]
          split_ifs <;> ring
        · simp only [ha, if_false, show 1 ≤ a by omega, if_true]
          split_ifs <;> ring
      rw [e, key, sub_self, zero_mul]
    · simp only [HWseq, Wseq, hyperColSeq_of_lt φ D _ j m (by omega), if_neg hjm, zero_mul]
      split_ifs <;> simp

/-! ### Span lemmas -/

theorem frobSh_frobSh (k k' : ℕ) (g : ℕ → C) :
    frobSh Fq k (frobSh Fq k' g) = frobSh Fq (k' + k) g := by
  funext m
  have hq : Fintype.card Fq ^ k ≠ 0 := pow_ne_zero _ Fintype.card_ne_zero
  simp only [frobSh_apply]
  split_ifs with h1 h2 h3 h3 <;> try omega
  · rw [← pow_mul, ← pow_add, show m - k - k' = m - (k' + k) by omega]
  · exact zero_pow hq
  · rfl

theorem frobSh_zero_left (g : ℕ → C) : frobSh Fq 0 g = g := by
  funext m; simp [frobSh_apply]

theorem frobSh_add' (k : ℕ) (s t : ℕ → C) :
    frobSh Fq k (s + t) = frobSh Fq k s + frobSh Fq k t := by
  funext m
  simp only [frobSh_apply, Pi.add_apply]
  split_ifs
  · exact add_pow_card_pow_G Fq _ _ _
  · simp

theorem frobSh_zero_right (k : ℕ) : frobSh Fq k (0 : ℕ → C) = 0 := by
  funext m
  simp only [frobSh_apply, Pi.zero_apply]
  split_ifs
  · exact zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  · rfl

theorem frobSh_smul (k : ℕ) (c : algebraicClosure (RatFunc Fq) C) (s : ℕ → C) :
    frobSh Fq k (c • s) = (c ^ (Fintype.card Fq ^ k)) • frobSh Fq k s := by
  funext m
  simp only [frobSh_apply, Pi.smul_apply]
  split_ifs
  · simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_pow,
      IntermediateField.coe_pow]
  · simp

theorem mem_triSpan_of_mem {G : Set (ℕ → C)} {g : ℕ → C} (hg : g ∈ G) (k : ℕ) :
    frobSh Fq k g ∈ triSpan (Fq := Fq) G :=
  Submodule.subset_span ⟨k, g, hg, rfl⟩

theorem mem_triSpan_of_mem' {G : Set (ℕ → C)} {g : ℕ → C} (hg : g ∈ G) :
    g ∈ triSpan (Fq := Fq) G := by
  simpa [frobSh_zero_left] using mem_triSpan_of_mem (Fq := Fq) hg 0

theorem triSpan_mono {G G' : Set (ℕ → C)} (h : G ⊆ G') :
    triSpan (Fq := Fq) G ≤ triSpan (Fq := Fq) G' :=
  Submodule.span_mono fun _ ⟨k, g, hg, hs⟩ => ⟨k, g, h hg, hs⟩

theorem smul_mem_triSpan {G : Set (ℕ → C)} {s : ℕ → C} (hs : s ∈ triSpan (Fq := Fq) G)
    {c : C} (hc : IsAlgebraic (RatFunc Fq) c) :
    (fun m => c * s m) ∈ triSpan (Fq := Fq) G := by
  have h := Submodule.smul_mem _ (⟨c, mem_algebraicClosure_iff.2 hc⟩ :
    algebraicClosure (RatFunc Fq) C) hs
  convert h using 1

theorem frobSh_mem_triSpan {G : Set (ℕ → C)} {s : ℕ → C} (hs : s ∈ triSpan (Fq := Fq) G)
    (k : ℕ) : frobSh Fq k s ∈ triSpan (Fq := Fq) G := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k', g, hg, rfl⟩ := hx
    rw [frobSh_frobSh]
    exact mem_triSpan_of_mem hg _
  | zero => rw [frobSh_zero_right]; exact zero_mem _
  | add x y _ _ hx hy => rw [frobSh_add']; exact add_mem hx hy
  | smul c x _ hx => rw [frobSh_smul]; exact Submodule.smul_mem _ _ hx

theorem mem_triSpan_of_finAlg {G : Set (ℕ → C)} (hG : DrinfeldData.inputCoeff ∈ G)
    {E : ℕ → C} (hE : FinAlg (Fq := Fq) E) : E ∈ triSpan (Fq := Fq) G := by
  obtain ⟨halg, N, hN⟩ := hE
  have hEq : E = ∑ m ∈ Finset.range (N + 1),
      (fun m' => E m * frobSh Fq m DrinfeldData.inputCoeff m') := by
    funext m'
    rw [Finset.sum_apply]
    simp only [frobSh_apply, DrinfeldData.inputCoeff]
    by_cases hm' : m' ≤ N
    · rw [Finset.sum_eq_single m']
      · simp
      · intro b _ hb
        split_ifs with h1 h2 <;> first | omega | simp
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [hN m' (by omega)]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      have : b ≠ m' := by rw [Finset.mem_range] at hb; omega
      split_ifs with h1 h2 <;> first | omega | simp
  rw [hEq]
  exact sum_mem fun m _ => smul_mem_triSpan (mem_triSpan_of_mem hG m) (halg m)

theorem kapD_zero (φ : DrinfeldData Fq C) (D : HyperDeriv Fq φ.coeffField.toSubalgebra) (J : ℕ) :
    kapD φ D 0 J = φ.κ J := by
  rw [kapD, PowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_toHom]

theorem sum_sum_sub_mem {M : Type*} [AddCommGroup M] (p : AddSubgroup M) {s t : Finset ℕ}
    (f : ℕ → ℕ → M) {J0 β0 : ℕ} (hJ : J0 ∈ s) (hβ : β0 ∈ t)
    (h : ∀ J ∈ s, ∀ β ∈ t, ¬ (J = J0 ∧ β = β0) → f J β ∈ p) :
    (∑ J ∈ s, ∑ β ∈ t, f J β) - f J0 β0 ∈ p := by
  rw [← Finset.add_sum_erase s _ hJ, ← Finset.add_sum_erase t _ hβ]
  have e : f J0 β0 + ∑ β ∈ t.erase β0, f J0 β + ∑ J ∈ s.erase J0, ∑ β ∈ t, f J β - f J0 β0 =
      ∑ β ∈ t.erase β0, f J0 β + ∑ J ∈ s.erase J0, ∑ β ∈ t, f J β := by abel
  rw [e]
  refine add_mem (sum_mem fun β hβ' => h _ hJ _ (Finset.mem_of_mem_erase hβ') ?_)
    (sum_mem fun J hJ' => sum_mem fun β hβ' => h _ (Finset.mem_of_mem_erase hJ') _ hβ' ?_)
  · rintro ⟨-, rfl⟩; exact Finset.notMem_erase _ _ hβ'
  · rintro ⟨rfl, -⟩; exact Finset.notMem_erase _ _ hJ'

/-- **Lemma `tri`, sequence form.** -/
theorem colCoeff_mem_triSpan (φ : DrinfeldData Fq C) (hs : φ.s = 1)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (a j : ℕ) (hj : j < φ.r) :
    φ.colCoeff a j ∈ triSpan (Fq := Fq) (triGenSeq φ D a) := by
  set Q := Fintype.card Fq with hQdef
  have hQ2 : 2 ≤ Q := two_le_card_G (Fq := Fq)
  set S : ℕ → Submodule (algebraicClosure (RatFunc Fq) C) (ℕ → C) :=
    fun L => triSpan (Fq := Fq) (triGenSeq φ D L) with hSdef
  have mono : ∀ {L L'}, L ≤ L' → S L ≤ S L' := by
    intro L L' h
    refine triSpan_mono ?_
    rintro g ((hg | ⟨b, hb, rfl⟩) | ⟨b, j, hb, hj, rfl⟩)
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr ⟨b, by omega, rfl⟩)
    · exact Or.inr ⟨b, j, by omega, hj, rfl⟩
  have gen_inp : ∀ L, DrinfeldData.inputCoeff ∈ triGenSeq φ D L := fun L => Or.inl (Or.inl rfl)
  have gen_exp : ∀ {L b} (k : ℕ), b ≤ L → frobSh Fq k (φ.hyperExpCoeff D b) ∈ S L :=
    fun k hb => mem_triSpan_of_mem (Or.inl (Or.inr ⟨_, hb, rfl⟩)) k
  have gen_col : ∀ {L b j}, b ≤ L → j + 1 < φ.r → hyperColSeq φ D b j ∈ S L :=
    fun hb hj => mem_triSpan_of_mem' (Or.inr ⟨_, _, hb, hj, rfl⟩)
  have fin : ∀ {L} {E : ℕ → C}, FinAlg (Fq := Fq) E → E ∈ S L :=
    fun hE => mem_triSpan_of_finAlg (gen_inp _) hE
  have hr := φ.r_pos
  have hκr : φ.κ φ.r ≠ 0 := φ.κ_top
  -- (iii) `F_r^{[a]}` from `D` applied to eq. `tel`
  have hiii : ∀ a, hyperColSeq φ D a (φ.r - 1) ∈ S a := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
    set F : ℕ → ℕ → (ℕ → C) :=
      fun J β m => kapD φ D β (J + 1) * hyperColSeq φ D (a - β) J m with hF
    have hsum : (∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (a + 1), F J β) =
        φ.hyperExpCoeff D a - (fun m => if a = 0 then DrinfeldData.inputCoeff m else 0) := by
      funext m
      simp only [Finset.sum_apply, Pi.sub_apply, hF]
      rw [hyperDeriv_tel φ D a m]
      ring
    have hT : (∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (a + 1), F J β) ∈ S a := by
      rw [hsum]
      refine sub_mem (by simpa [frobSh_zero_left] using gen_exp (L := a) 0 le_rfl) ?_
      by_cases ha : a = 0
      · simp only [ha, if_true]
        exact mem_triSpan_of_mem' (gen_inp _)
      · simp only [ha, if_false]
        exact zero_mem _
    have hD := sum_sum_sub_mem (S a).toAddSubgroup F (s := Finset.range φ.r)
      (t := Finset.range (a + 1)) (J0 := φ.r - 1) (β0 := 0)
      (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) (by
        intro J hJ β hβ hne
        rw [Finset.mem_range] at hJ hβ
        refine smul_mem_triSpan ?_ (isAlgebraic_kapD φ hsep D _ _)
        by_cases hJr : J + 1 < φ.r
        · exact gen_col (by omega) hJr
        · obtain rfl : J = φ.r - 1 := by omega
          have hβ0 : β ≠ 0 := fun h => hne ⟨rfl, h⟩
          exact mono (by omega) (ih (a - β) (by omega)))
    have hF0 : F (φ.r - 1) 0 ∈ S a := by
      have := sub_mem hT hD
      simpa using this
    have hκ : kapD φ D 0 (φ.r - 1 + 1) = φ.κ φ.r := by
      rw [kapD_zero, Nat.sub_add_cancel hr]
    have h2 := smul_mem_triSpan hF0 (φ.κ_alg φ.r).inv
    convert h2 using 1
    funext m
    simp only [hF, hκ, Nat.sub_zero]
    rw [inv_mul_cancel_left₀ hκr]
  -- main induction on the level
  have hmain : ∀ L, (∀ k, 1 ≤ k → Wseq φ D 0 (L + 1) k ∈ S L) ∧
      (∀ b i k, 1 ≤ b → 1 ≤ i → b + i ≤ L + 1 → 1 ≤ k → Wseq φ D b i k ∈ S L) := by
    intro L
    induction L using Nat.strong_induction_on with
    | _ L IH =>
    refine ⟨?_, ?_⟩
    · -- (i)
      intro k
      induction k using Nat.strong_induction_on with
      | _ k IHk =>
      intro hk
      by_cases hkr : k ≤ φ.r
      · have hU : ∀ a i, a + i ≤ L →
            (HWseq φ D (k - 1) a i - Wseq φ D 0 (a + i + 1) (k - 1 + 1)) ∈ S L := by
          intro a
          induction a with
          | zero =>
            intro i _
            obtain ⟨E, hE, hrec⟩ := hyperCol_step φ hs hsep D (k - 1) 0 i
            have e : HWseq φ D (k - 1) 0 i - Wseq φ D 0 (0 + i + 1) (k - 1 + 1) = E := by
              funext m
              have := hrec m
              simp only [if_true, dvd_zero, Nat.zero_div, zero_add] at this
              simp only [Pi.sub_apply, zero_add]
              rw [this]; ring
            rw [e]; exact fin hE
          | succ a iha =>
            intro i hai
            obtain ⟨E, hE, hrec⟩ := hyperCol_step φ hs hsep D (k - 1) (a + 1) i
            have h1 := iha (i + 1) (by omega)
            have hT : (fun m => if Q ^ (k - 1 + 1) ∣ a + 1 then
                Wseq φ D ((a + 1) / Q ^ (k - 1 + 1)) (i + 1) (k - 1 + 1) m else 0) ∈ S L := by
              by_cases hd : Q ^ (k - 1 + 1) ∣ a + 1
              · simp only [hd, if_true]
                obtain ⟨b, hb⟩ := hd
                have hQk : 2 ≤ Q ^ (k - 1 + 1) :=
                  le_trans hQ2 (Nat.le_self_pow (by omega) Q)
                have hbpos : 0 < Q ^ (k - 1 + 1) := by omega
                rw [hb, Nat.mul_div_cancel_left _ hbpos]
                have hb1 : 1 ≤ b := by
                  rcases Nat.eq_zero_or_pos b with rfl | h
                  · simp at hb
                  · exact h
                have hb2 : 2 * b ≤ a + 1 := by
                  rw [hb]; exact Nat.mul_le_mul_right _ hQk
                exact mono (by omega) ((IH (L - 1) (by omega)).2 b (i + 1) _ hb1 (by omega)
                  (by omega) (by omega))
              · simp only [hd, if_false]
                exact zero_mem _
            have e : HWseq φ D (k - 1) (a + 1) i - Wseq φ D 0 (a + 1 + i + 1) (k - 1 + 1) =
                (HWseq φ D (k - 1) a (i + 1) - Wseq φ D 0 (a + (i + 1) + 1) (k - 1 + 1)) +
                  (fun m => if Q ^ (k - 1 + 1) ∣ a + 1 then
                    Wseq φ D ((a + 1) / Q ^ (k - 1 + 1)) (i + 1) (k - 1 + 1) m else 0) + E := by
              funext m
              have := hrec m
              simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at this
              simp only [Pi.add_apply, Pi.sub_apply]
              rw [this, show a + 1 + i + 1 = a + (i + 1) + 1 by omega]
              ring
            rw [e]
            exact add_mem (add_mem h1 hT) (fin hE)
        have h := hU L 0 (by omega)
        rw [HWseq_zero] at h
        have hH : hyperColSeq φ D L (k - 1) ∈ S L := by
          by_cases hkr' : k < φ.r
          · exact gen_col le_rfl (by omega)
          · obtain rfl : k = φ.r := by omega
            exact hiii L
        have := sub_mem hH h
        simpa [show k - 1 + 1 = k by omega] using this
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + φ.r := ⟨k - φ.r, by omega⟩
        have hk' : 1 ≤ k' := by omega
        obtain ⟨E, hE, hrec⟩ := hyperDeriv_crec_twist φ hs hsep D 0 L k'
        set G : ℕ → (ℕ → C) := fun J m =>
          φ.κ (J + 1) ^ (Q ^ k') * Wseq φ D 0 (L + 1) (k' + (J + 1)) m with hG
        have hsum : (∑ J ∈ Finset.range φ.r, G J) = Wseq φ D 0 L k' -
            (fun m => triDelta Fq C k' * Wseq φ D 0 (L + 1) k' m) - E := by
          funext m
          have := hrec m
          simp only [zero_add, Finset.sum_range_one, dvd_zero, ite_true, Nat.zero_div, Nat.sub_zero,
            kapD_zero, sub_zero] at this
          simp only [Finset.sum_apply, Pi.sub_apply, hG]
          rw [this]; ring
        have hW0 : Wseq φ D 0 L k' ∈ S L := by
          rcases Nat.eq_zero_or_pos L with rfl | hL
          · rw [Wseq_zero_right]; exact gen_exp k' le_rfl
          · have := (IH (L - 1) (by omega)).1 k' hk'
            rw [Nat.sub_add_cancel hL] at this
            exact mono (by omega) this
        have hT : (∑ J ∈ Finset.range φ.r, G J) ∈ S L := by
          rw [hsum]
          refine sub_mem (sub_mem hW0 (smul_mem_triSpan (IHk k' (by omega) hk')
            (isAlgebraic_triDelta k'))) (fin hE)
        have hR : (∑ J ∈ (Finset.range φ.r).erase (φ.r - 1), G J) ∈ S L := by
          refine sum_mem fun J hJ => ?_
          have hJ' := Finset.mem_of_mem_erase hJ
          have hJne := Finset.ne_of_mem_erase hJ
          rw [Finset.mem_range] at hJ'
          exact smul_mem_triSpan (IHk _ (by omega) (by omega)) ((φ.κ_alg _).pow _)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : φ.r - 1 < φ.r))] at hT
        have hGr := sub_mem hT hR
        rw [add_sub_cancel_right] at hGr
        have hκ' : φ.κ φ.r ^ (Q ^ k') ≠ 0 := pow_ne_zero _ hκr
        have h2 := smul_mem_triSpan hGr ((φ.κ_alg φ.r).pow (Q ^ k')).inv
        convert h2 using 1
        funext m
        simp only [hG, Nat.sub_add_cancel hr]
        rw [inv_mul_cancel_left₀ hκ']
    · -- (ii)
      intro b i k hb hi hbi hk
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨E, hE, hrec⟩ := hyperDeriv_crec_twist φ hs hsep D b i' k
      have hW1 : Wseq φ D b i' k ∈ S L := by
        rcases Nat.eq_zero_or_pos i' with rfl | hi'
        · rw [Wseq_zero_right]; exact gen_exp k (by omega)
        · exact mono (by omega) ((IH (L - 1) (by omega)).2 b i' k hb hi' (by omega) hk)
      have hW2 : Wseq φ D (b - 1) (i' + 1) k ∈ S L := by
        rcases Nat.lt_or_ge 1 b with hb1 | hb1
        · exact mono (by omega) ((IH (L - 1) (by omega)).2 (b - 1) (i' + 1) k (by omega)
            (by omega) (by omega) hk)
        · obtain rfl : b = 1 := by omega
          exact mono (by omega) ((IH i' (by omega)).1 k hk)
      have hW3 : ∀ J ∈ Finset.range φ.r, ∀ β ∈ Finset.range (b + 1),
          (fun m => if Q ^ (J + 1) ∣ β then
            kapD φ D (b - β) (J + 1) ^ (Q ^ k) *
              Wseq φ D (β / Q ^ (J + 1)) (i' + 1) (k + (J + 1)) m else 0) ∈ S L := by
        intro J _ β hβ
        rw [Finset.mem_range] at hβ
        by_cases hd : Q ^ (J + 1) ∣ β
        · simp only [hd, if_true]
          obtain ⟨γ, rfl⟩ := hd
          have hQJ : 2 ≤ Q ^ (J + 1) := le_trans hQ2 (Nat.le_self_pow (by omega) Q)
          rw [Nat.mul_div_cancel_left _ (by omega)]
          have hγb : 2 * γ ≤ b := le_trans (Nat.mul_le_mul_right _ hQJ) (by omega)
          refine smul_mem_triSpan ?_ ((isAlgebraic_kapD φ hsep D _ _).pow _)
          rcases Nat.eq_zero_or_pos γ with rfl | hγ0
          · exact mono (by omega) ((IH i' (by omega)).1 _ (by omega))
          · exact mono (by omega) ((IH (L - 1) (by omega)).2 γ (i' + 1) _ hγ0 (by omega)
              (by omega) (by omega))
        · simp only [hd, if_false]
          exact zero_mem _
      have hsum : (fun m => triDelta Fq C k * Wseq φ D b (i' + 1) k m) =
          Wseq φ D b i' k - Wseq φ D (b - 1) (i' + 1) k -
            (∑ J ∈ Finset.range φ.r, ∑ β ∈ Finset.range (b + 1),
              (fun m => if Q ^ (J + 1) ∣ β then
                kapD φ D (b - β) (J + 1) ^ (Q ^ k) *
                  Wseq φ D (β / Q ^ (J + 1)) (i' + 1) (k + (J + 1)) m else 0)) - E := by
        funext m
        have := hrec m
        simp only [show b ≠ 0 by omega, if_false] at this
        simp only [Finset.sum_apply, Pi.sub_apply]
        linear_combination -this
      have hmem : (fun m => triDelta Fq C k * Wseq φ D b (i' + 1) k m) ∈ S L := by
        rw [hsum]
        exact sub_mem (sub_mem (sub_mem hW1 hW2)
          (sum_mem fun J hJ => sum_mem fun β hβ => hW3 J hJ β hβ)) (fin hE)
      have hδ : triDelta Fq C k ≠ 0 := triDelta_ne_zero hk
      have h2 := smul_mem_triSpan hmem (isAlgebraic_triDelta k).inv
      convert h2 using 1
      funext m
      rw [inv_mul_cancel_left₀ hδ]
  rw [← Wseq_colCoeff φ hs D a j]
  exact (hmain a).1 (j + 1) (by omega)

end Seq

/-! ### Evaluation -/

section EvalRel

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem ιL_C_algebraMap' {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (r : RatFunc Fq) :
    ιL 𝔭 (MvPowerSeries.C (algebraMap (RatFunc Fq) C r)) = algebraMap (RatFunc Fq) (LL C n 𝔭) r := by
  show algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 (MvPowerSeries.C _)) = _
  rw [IsScalarTower.algebraMap_apply (RatFunc Fq) (SS C n 𝔭) (LL C n 𝔭)]
  congr 1
  rw [← MvPowerSeries.algebraMap_apply, Ideal.Quotient.mk_algebraMap]

theorem triAlg_ιL_C {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (S : Set (LL C n 𝔭)) {c : C} (hc : IsAlgebraic (RatFunc Fq) c) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S) (ιL 𝔭 (MvPowerSeries.C c)) := by
  let f : C →ₐ[RatFunc Fq] LL C n 𝔭 :=
    { (ιL 𝔭).comp MvPowerSeries.C with commutes' := fun r => ιL_C_algebraMap' 𝔭 r }
  have h : IsAlgebraic (RatFunc Fq) (f c) := by
    obtain ⟨p, hp0, hp⟩ := hc
    exact ⟨p, hp0, by rw [Polynomial.aeval_algHom_apply, hp, map_zero]⟩
  exact h.tower_top _

/-- Setting (F): `valAt` of an element of `triSpan G` is algebraic over any `k(S)` over which
the values of the generators are algebraic. -/
theorem valAt_isAlgebraic_of_mem_triSpan_rel {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C))
    [𝔭.IsPrime] (x : FormalArg C n) (S : Set (LL C n 𝔭)) (G : Set (ℕ → C))
    (hG : ∀ g ∈ G, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt relEv1 𝔭 (Fintype.card Fq) g x))
    {s : ℕ → C} (hs : s ∈ triSpan (Fq := Fq) G) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt relEv1 𝔭 (Fintype.card Fq) s x) := by
  simp only [valAt_relEv1] at hG ⊢
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, g, hg, rfl⟩ := hy
    have h := TotR_frobSh (Fq := Fq) k g x
    simp only [TotR] at h
    rw [h, map_pow]
    exact (hG g hg).pow _
  | zero =>
    have h := TotR_const_mul (Fq := Fq) 0 (0 : ℕ → C) x
    simp only [TotR, zero_mul, map_zero] at h
    rw [show (0 : ℕ → C) = fun _ => 0 from rfl, h, map_zero]
    exact isAlgebraic_zero
  | add y z _ _ hy hz =>
    have h := TotR_add (Fq := Fq) y z x
    simp only [TotR] at h
    rw [show y + z = fun m => y m + z m from rfl, h, map_add]
    exact hy.add hz
  | smul c y _ hy =>
    have h := TotR_const_mul (Fq := Fq) (c : C) y x
    simp only [TotR] at h
    rw [show c • y = fun m => (c : C) * y m from rfl, h, map_mul]
    exact (triAlg_ιL_C 𝔭 S (mem_algebraicClosure_iff.1 c.2)).mul hy

end EvalRel

section EvalArith

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

theorem valAt_arith_eq' {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K)) (a : ℕ → K)
    (x : FormalArg K n) :
    valAt arithEv1 𝔭 (Fintype.card Fq) a x = ιL 𝔭 (Tot Fq a x) := by
  simp only [valAt, Tot, ιL, arithEv1, map_add, RingHom.comp_apply]
  congr 3

/-- Setting (N): as `valAt_isAlgebraic_of_mem_triSpan_rel`, for entire generators. -/
theorem valAt_isAlgebraic_of_mem_triSpan_arith {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K))
    [𝔭.IsPrime] (x : FormalArg K n) (S : Set (LL K n 𝔭)) (G : Set (ℕ → K))
    (hGE : ∀ g ∈ G, EntG Fq g)
    (hG : ∀ g ∈ G, IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt arithEv1 𝔭 (Fintype.card Fq) g x))
    {s : ℕ → K} (hs : s ∈ triSpan (Fq := Fq) G) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S)
      (valAt arithEv1 𝔭 (Fintype.card Fq) s x) := by
  simp only [valAt_arith_eq'] at hG ⊢
  suffices h : EntG Fq s ∧ IsAlgebraic (IntermediateField.adjoin (RatFunc Fq) S) (ιL 𝔭 (Tot Fq s x))
    from h.2
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, g, hg, rfl⟩ := hy
    refine ⟨(hGE g hg).frobSh k, ?_⟩
    rw [Tot_frobSh k x (hGE g hg x.c), map_pow]
    exact (hG g hg).pow _
  | zero =>
    have h := Tot_const_mul (Fq := Fq) 0 (0 : ℕ → K) x
    simp only [zero_mul, map_zero] at h
    refine ⟨fun z => by simpa using summable_zero, ?_⟩
    rw [show (0 : ℕ → K) = fun _ => 0 from rfl, h, map_zero]
    exact isAlgebraic_zero
  | add y z _ _ hy hz =>
    refine ⟨fun w => ((hy.1 w).add (hz.1 w)).congr fun m => by simp [add_mul], ?_⟩
    rw [show y + z = fun m => y m + z m from rfl, Tot_add' x (hy.1 x.c) (hz.1 x.c), map_add]
    exact hy.2.add hz.2
  | smul c y _ hy =>
    refine ⟨hy.1.const_mul (c : K), ?_⟩
    rw [show c • y = fun m => (c : K) * y m from rfl, Tot_const_mul, map_mul]
    exact (triAlg_ιL_C 𝔭 S (mem_algebraicClosure_iff.1 c.2)).mul hy.2

theorem powerSeries_root_unique {C : Type*} [Field C] (P : Polynomial (PowerSeries C))
    (u v : PowerSeries C) (hu : P.eval u = 0) (hv : P.eval v = 0)
    (h0 : PowerSeries.constantCoeff u = PowerSeries.constantCoeff v)
    (hd : PowerSeries.constantCoeff (P.derivative.eval u) ≠ 0) : u = v := by
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion P u (v - u)
  rw [add_sub_cancel, hu, hv, zero_add] at hc
  have hfac : (v - u) * (P.derivative.eval u + c * (v - u)) = 0 := by
    rw [hc]; ring
  rcases mul_eq_zero.1 hfac with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso; apply hd
    have := congrArg PowerSeries.constantCoeff h
    rwa [map_add, map_mul, map_sub, h0, sub_self, mul_zero, add_zero, map_zero] at this

theorem constantCoeff_eval {C : Type*} [Field C] (Q : Polynomial (PowerSeries C))
    (u : PowerSeries C) :
    PowerSeries.constantCoeff (Q.eval u) =
      (Q.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff u) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

omit [Fintype Fq] in
/-- Uniqueness of hyperderivative-type extensions on `k(κ)` (separable coefficients). -/
theorem hyperDeriv_unique {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j))
    (D1 D2 : φ.coeffField.toSubalgebra →+* PowerSeries C)
    (hk : ∀ c : RatFunc Fq, D1 (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra c) =
      D2 (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra c))
    (h1 : ∀ y, PowerSeries.constantCoeff (D1 y) = y)
    (h2 : ∀ y, PowerSeries.constantCoeff (D2 y) = y) (y : φ.coeffField.toSubalgebra) :
    D1 y = D2 y := by
  have hκmem : ∀ j, φ.κ j ∈ φ.coeffField := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hgen : ∀ j, D1 ⟨φ.κ j, hκmem j⟩ = D2 ⟨φ.κ j, hκmem j⟩ := by
    intro j
    set w : φ.coeffField.toSubalgebra := ⟨φ.κ j, hκmem j⟩
    set P := minpoly (RatFunc Fq) (φ.κ j)
    set τ : RatFunc Fq →+* PowerSeries C :=
      D1.comp (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra)
    have hτ2 : τ = D2.comp (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra) :=
      RingHom.ext hk
    have h0 : Polynomial.aeval w P = 0 := by
      apply Subtype.ext
      rw [Polynomial.aeval_subalgebra_coe]
      exact minpoly.aeval _ _
    have hz1 : (P.map τ).eval (D1 w) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, h0, map_zero]
    have hz2 : (P.map τ).eval (D2 w) = 0 := by
      rw [hτ2, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, h0, map_zero]
    have hτ0 : (PowerSeries.constantCoeff (R := C)).comp τ = algebraMap (RatFunc Fq) C :=
      RingHom.ext fun c => by
        rw [RingHom.comp_apply]
        exact h1 _
    refine powerSeries_root_unique (P.map τ) (D1 w) (D2 w) hz1 hz2 (by rw [h1, h2]) ?_
    rw [constantCoeff_eval, Polynomial.derivative_map, Polynomial.map_map, hτ0, h1,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hsep j).aeval_derivative_ne_zero (minpoly.aeval _ _)
  suffices h : ∀ x (hx : x ∈ IntermediateField.adjoin (RatFunc Fq) (Set.range φ.κ)),
      D1 ⟨x, hx⟩ = D2 ⟨x, hx⟩ from h y.1 y.2
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hgen j
  | algebraMap c => exact hk c
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : φ.coeffField.toSubalgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : φ.coeffField.toSubalgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ih =>
    by_cases h0 : x = 0
    · have e : (⟨x⁻¹, show x⁻¹ ∈ φ.coeffField from inv_mem hx⟩ : φ.coeffField.toSubalgebra) = 0 :=
        Subtype.ext (by simp [h0])
      rw [e, map_zero, map_zero]
    · have e : (⟨x⁻¹, show x⁻¹ ∈ φ.coeffField from inv_mem hx⟩ * ⟨x, hx⟩ :
          φ.coeffField.toSubalgebra) = 1 := Subtype.ext (inv_mul_cancel₀ h0)
      have hu : D1 ⟨x, hx⟩ ≠ 0 := by
        intro h
        have := congrArg PowerSeries.constantCoeff h
        rw [h1, map_zero] at this
        exact h0 this
      have k1 := congrArg D1 e
      have k2 := congrArg D2 e
      rw [map_mul, map_one] at k1 k2
      rw [← ih] at k2
      exact mul_right_cancel₀ hu (k1.trans k2.symm)

theorem isSeparable_kinf_of_isSeparable {x : K} (hx : IsSeparable (RatFunc Fq) x) :
    IsSeparable (kinfField Fq K) x := by
  let ι : RatFunc Fq →+* kinfField Fq K :=
    { toFun := fun c => ⟨algebraMap _ K c, algebraMap_mem_kinfField c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hcomp : (algebraMap (kinfField Fq K) K).comp ι = algebraMap (RatFunc Fq) K := by
    ext c; rfl
  have hroot : Polynomial.aeval x ((minpoly (RatFunc Fq) x).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, minpoly.aeval]
  exact (Polynomial.Separable.map hx).of_dvd (minpoly.dvd _ x hroot)

/-- `D` is bounded coefficientwise: it agrees with the bounded lift of the Taylor map to
`k_∞(κ)` (`exists_bounded_liftPowerSeries`, `hyperDeriv_unique`). -/
theorem exists_bound_hyperDeriv (φ : DrinfeldData Fq K)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (b : ℕ) : ∃ M : ℝ, ∀ y : φ.coeffField.toSubalgebra,
      ‖PowerSeries.coeff b (D.toHom y)‖ ≤ M * ‖(y : K)‖ := by
  classical
  set F := kinfField Fq K
  set S : Set K := ↑((Finset.range (φ.r + 1)).image φ.κ) with hSdef
  have hκS : ∀ j, φ.κ j ∈ S := by
    intro j
    by_cases hj : j ≤ φ.r
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
    · rw [φ.κ_supp j (Or.inr (by omega)), ← φ.κ_supp 0 (Or.inl rfl)]
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)
  have hSsep : ∀ x ∈ S, IsSeparable F x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact isSeparable_kinf_of_isSeparable (hsep j)
  let L : IntermediateField F K := IntermediateField.adjoin F S
  have : Finite S := Finset.finite_toSet _
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hSsep x hx).isIntegral
  have hle : L ≤ separableClosure F K :=
    IntermediateField.adjoin_le_iff.2 fun y hy => mem_separableClosure_iff.2 (hSsep y hy)
  have : Algebra.IsSeparable F L := ⟨fun x => by
    rw [IsSeparable, IntermediateField.minpoly_eq]
    exact mem_separableClosure_iff.1 (hle x.2)⟩
  obtain ⟨D0, hD00, hD0k, hD0b⟩ := exists_hyperDeriv_kinfField (Fq := Fq) (K := K)
  obtain ⟨ψ, hψτ, hψ0, hψb⟩ := exists_bounded_liftPowerSeries L D0 hD00
    (fun j => ⟨1, fun c => by rw [one_mul]; exact hD0b j c⟩)
  have hsub : ∀ x ∈ IntermediateField.adjoin (RatFunc Fq) (Set.range φ.κ), x ∈ L := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ (hκS j)
    | algebraMap c =>
      exact IntermediateField.algebraMap_mem L
        (⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩ : F)
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let D' : φ.coeffField.toSubalgebra →+* PowerSeries K :=
    { toFun := fun y => ψ ⟨y, hsub y y.2⟩
      map_one' := by rw [← map_one ψ]; rfl
      map_mul' := fun x y => by rw [← map_mul ψ]; rfl
      map_zero' := by rw [← map_zero ψ]; rfl
      map_add' := fun x y => by rw [← map_add ψ]; rfl }
  have hk : ∀ c : RatFunc Fq, D.toHom (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra c) =
      D' (algebraMap (RatFunc Fq) φ.coeffField.toSubalgebra c) := by
    intro c
    ext j
    show _ = PowerSeries.coeff j (ψ ⟨algebraMap (RatFunc Fq) K c, _⟩)
    have e : (⟨algebraMap (RatFunc Fq) K c, hsub _ (IntermediateField.algebraMap_mem _ c)⟩ : L) =
        algebraMap F L ⟨algebraMap (RatFunc Fq) K c, algebraMap_mem_kinfField c⟩ := rfl
    rw [D.coeff_algebraMap]
    erw [e, hψτ, hD0k]
  have heq := hyperDeriv_unique φ hsep D.toHom D' hk D.constantCoeff_toHom (fun y => hψ0 _)
  obtain ⟨M, hM⟩ := hψb b
  exact ⟨M, fun y => by rw [heq y]; exact hM _⟩

theorem EntG_of_bound {a s : ℕ → K} (ha : EntG Fq a) {M : ℝ} (h : ∀ m, ‖s m‖ ≤ M * ‖a m‖) :
    EntG Fq s := by
  have : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  have : CompleteSpace K := CinfField.complete (Fq := Fq)
  intro z
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  have h0 := (ha z).tendsto_cofinite_zero
  have h1 : Filter.Tendsto (fun m => M * ‖a m * z ^ (Fintype.card Fq ^ m)‖) Filter.cofinite
      (nhds 0) := by
    simpa using (tendsto_norm_zero.comp h0).const_mul M
  refine squeeze_zero_norm (fun m => ?_) h1
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (norm_nonneg _)

/-- **Convergence of `e_φ^{[b]}`** (setting (N)). Route: `D` agrees with the bounded lift
`ψ` of the Taylor map to `k_∞(κ)` (`exists_hyperDeriv_kinfField`, `exists_bounded_liftPowerSeries`;
uniqueness of lifts along separable extensions), so `‖D_b(c_n)‖ ≤ M_b ‖c_n‖`, and `e_φ` is
entire (`EntG_expCoeff`). -/
theorem EntG_hyperExpCoeff (φ : DrinfeldData Fq K) (hs : φ.s = 1)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (b : ℕ) : EntG Fq (φ.hyperExpCoeff D b) := by
  obtain ⟨M, hM⟩ := exists_bound_hyperDeriv φ hsep D b
  refine EntG_of_bound (EntG_expCoeff φ hs) (M := M) fun m => ?_
  unfold DrinfeldData.hyperExpCoeff
  rw [dite_cond_eq_true (eq_true (expCoeff_mem_coeffField φ m))]
  exact hM _

/-- **Convergence of `F_{j+1}^{[b]}`** (setting (N)), as `EntG_hyperExpCoeff`
(`‖D_b(y)‖ ≤ M_b ‖y‖` and `EntG_colCoeff`). -/
theorem EntG_hyperColSeq (φ : DrinfeldData Fq K) (hs : φ.s = 1)
    (hsep : ∀ j, IsSeparable (RatFunc Fq) (φ.κ j)) (D : HyperDeriv Fq φ.coeffField.toSubalgebra)
    (b j : ℕ) : EntG Fq (hyperColSeq φ D b j) := by
  obtain ⟨M, hM⟩ := exists_bound_hyperDeriv φ hsep D b
  refine EntG_of_bound (EntG_colCoeff φ hs 0 j) (M := M) fun m => ?_
  unfold hyperColSeq
  rw [dite_cond_eq_true (eq_true (colCoeff_mem_coeffField φ 0 j m))]
  exact hM _

end EvalArith

end

end DenisAxSchanuel
