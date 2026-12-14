import FixedMass.GaussianEnvelopeMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! Tail and moment conversions used in the between-screenings estimate
of v9, §3.2, with constants uniform over the moment exponent. -/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω]

theorem gaussian_tail_of_bounded_window (P : Measure Ω) {X : Ω → ℝ}
    {D z₀ z₁ c A : ℝ} (hD : 0 < D) (hz₀ : 0 ≤ z₀) (hz₁ : z₀ ≤ z₁) (hzD : z₁ ≤ D)
    (hc : 0 ≤ c) (hBound : ∀ᵐ ω ∂P, X ω ≤ D)
    (hTail : ∀ z ∈ Icc z₀ z₁, P {ω | z < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c*z^2))))
    (hA : 0 ≤ A) : ∀ z ≥ z₀, P {ω | z < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c*(z₁/D)^2*z^2))) := by
  intro z hz
  have hz₀' := hz₀.trans hz
  have hz₁₀ := hz₀.trans hz₁
  have hRatio : z₁ / D ≤ 1 := (div_le_one hD).2 hzD
  by_cases hzD' : z ≤ D
  · by_cases hz' : z ≤ z₁
    · refine (hTail z ⟨hz,hz'⟩).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA))
      have hR : (z₁/D)^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hz₁₀ hD.le) hRatio 2
      have hNum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hc) (sq_nonneg z)
      linarith only [hNum]
    · refine (measure_mono (s := {ω | z < X ω}) (t := {ω | z₁ < X ω})
        (fun ω hω ↦ (le_of_not_ge hz').trans_lt hω)).trans ((hTail z₁ ⟨hz₁,le_rfl⟩).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.exp_le_exp.mpr
      have hZ : (z₁/D) * z ≤ z₁ := by
        calc
          _ ≤ (z₁/D) * D := mul_le_mul_of_nonneg_left hzD' (div_nonneg hz₁₀ hD.le)
          _ = _ := div_mul_cancel₀ _ hD.ne'
      rw [mul_assoc, ← mul_pow]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hZ _) hc)
  · have hZero : P {ω | z < X ω} = 0 := by
      have h : ∀ᵐ ω ∂P, ¬ z < X ω := hBound.mono fun ω hω ↦
        not_lt.mpr (hω.trans (lt_of_not_ge hzD').le)
      simpa only [not_not] using ae_iff.mp h
    rw [hZero]
    exact zero_le _

theorem eLpNorm_le_of_shifted_gaussian_tail (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hNonneg : ∀ ω, 0 ≤ X ω)
    {z₀ c A : ℝ} (hz₀ : 0 ≤ z₀) (hc : 0 < c) (hA : 1 ≤ A)
    (hTail : ∀ z ≥ z₀, P {ω | z < X ω} ≤ ENNReal.ofReal (A * Real.exp (-(c*z^2))))
    {p : ℕ} (hp : 0 < p) :
    eLpNorm X p P ≤ ENNReal.ofReal (z₀ + (1 + A*Real.exp 1) * (Real.sqrt c)⁻¹ * Real.sqrt p) := by
  let Y (ω : Ω) : ℝ := max (X ω-z₀) 0
  let M := (Real.sqrt c)⁻¹
  have hM : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hY : Measurable Y := (hX.sub_const _).max measurable_const
  have hY₀ (ω : Ω) : 0 ≤ Y ω := le_max_right _ _
  have hTail' (u : ℝ) (hu : 1 ≤ u) : P {ω | M*u < Y ω} ≤ ENNReal.ofReal (A * Real.exp (-(u^2))) := by
    have hMu : 0 ≤ M*u := mul_nonneg hM.le (zero_le_one.trans hu)
    have h := hTail (z₀ + M*u) (le_add_of_nonneg_right hMu)
    refine (measure_mono ?_).trans (h.trans ?_)
    · intro ω hω
      change M*u < max (X ω-z₀) 0 at hω
      have h' := (lt_max_iff.mp hω).resolve_right (not_lt.mpr hMu)
      change z₀ + M*u < X ω
      linarith only [h']
    · apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
      apply Real.exp_le_exp.mpr
      have hEq : c*(M*u)^2 = u^2 := by
        rw [mul_pow]
        dsimp only [M]
        rw [inv_pow, Real.sq_sqrt hc.le]
        field_simp
      rw [← hEq]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMu (le_add_of_nonneg_left hz₀) 2) hc.le)
  have hLp := eLpNorm_le_of_gaussian_envelope_tail P hY hY₀ hM hA hTail' hp
  have hPoint (ω : Ω) : ‖X ω‖ ≤ z₀ + Y ω := by
    rw [Real.norm_of_nonneg (hNonneg ω)]
    have h := le_max_left (X ω-z₀) 0
    change X ω ≤ z₀ + max (X ω-z₀) 0
    linarith only [h]
  have hp₁ : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hAdd := eLpNorm_add_le (μ := P) (f := fun _ : Ω ↦ z₀) (g := Y)
    aestronglyMeasurable_const hY.aestronglyMeasurable hp₁
  refine (eLpNorm_mono_ae_real (.of_forall hPoint)).trans ?_
  change eLpNorm ((fun _ : Ω ↦ z₀) + Y) p P ≤ _
  refine hAdd.trans ?_
  rw [eLpNorm_const' _ (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _), measure_univ,
    ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hz₀]
  refine (add_le_add_left hLp _).trans_eq ?_
  exact (ENNReal.ofReal_add hz₀ (by
    have hA₀ := zero_le_one.trans hA
    positivity)).symm

theorem gaussian_tail_of_uniform_moments (P : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {a M : ℝ} (hM : 0 < M)
    (hMom : ∀ p : ℕ, 0 < p → eLpNorm X p P ≤ ENNReal.ofReal (a + M*Real.sqrt p))
    {z : ℝ} (haZ : 4*a ≤ z) (hMZ : 4*M ≤ z) :
    P {ω | z < X ω} ≤ ENNReal.ofReal (Real.exp (-(Real.log 2/32)*(z/M)^2)) := by
  have hz : 0 < z := (mul_pos (by norm_num) hM).trans_le hMZ
  let u := z/(4*M)
  have hu : 1 ≤ u := (one_le_div (by positivity : 0 < 4*M)).2 hMZ
  let p := ⌊u^2⌋₊
  have hp : 0 < p := (Nat.one_le_floor_iff _).2 (one_le_pow₀ hu)
  have hpU : (p : ℝ) ≤ u^2 := Nat.floor_le (sq_nonneg _)
  have hU : u^2 ≤ 2*p := by
    have h₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
    have h₂ : u^2 < (p : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h₁,h₂]
  have hSqrt : Real.sqrt p ≤ u := (Real.sqrt_le_sqrt hpU).trans_eq (Real.sqrt_sq (zero_le_one.trans hu))
  have hMul : M*u = z/4 := by
    dsimp only [u]
    field_simp [hM.ne']
    ring
  have hMoment : eLpNorm X p P ≤ ENNReal.ofReal (z/2) := by
    refine (hMom p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left hSqrt hM.le
    rw [hMul] at h
    linarith only [h,haZ]
  have hCheb := meas_ge_le_mul_pow_eLpNorm (f := X) (p := (p : ℝ≥0∞)) P
    (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _) hX.aestronglyMeasurable
    (ε := ENNReal.ofReal z) (ENNReal.ofReal_ne_zero_iff.mpr hz)
  rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast] at hCheb
  have hSub : {ω | z < X ω} ⊆ {ω | ENNReal.ofReal z ≤ (‖X ω‖₊ : ℝ≥0∞)} := by
    intro ω hω
    change ENNReal.ofReal z ≤ ‖X ω‖ₑ
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hX₀ ω)]
    exact ENNReal.ofReal_le_ofReal (show z < X ω from hω).le
  refine (measure_mono hSub).trans (hCheb.trans ?_)
  refine (mul_le_mul_left' (pow_le_pow_left' hMoment _) _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hz, ← mul_pow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.le),
    show z⁻¹*(z/2) = 2⁻¹ by field_simp [hz.ne'], ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (2 : ℝ)⁻¹ = Real.exp (-(Real.log 2)) by rw [Real.exp_neg, Real.exp_log (by norm_num)]]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hRatio : (z/M)^2 = 16*u^2 := by dsimp only [u]; ring
  rw [hRatio]
  have hLog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hBound := mul_le_mul_of_nonneg_left hU hLog.le
  linarith only [hBound]

theorem eLpNorm_le_of_exponential_exception {E : Type*} [NormedAddCommGroup E] (P : Measure Ω)
    {Y : Ω → E} {D ℓ : ℝ} (hD : 0 ≤ D)
    {S : Set Ω} (hS : MeasurableSet S) (hRare : P S ≤ ENNReal.ofReal (Real.exp (-ℓ)))
    (hBound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ D) (hOff : ∀ᵐ ω ∂P, ω ∉ S → Y ω = 0)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm Y p P ≤ ENNReal.ofReal (D * Real.exp (-(ℓ / p))) := by
  let R := D * Real.exp (-(ℓ / p))
  have hR : 0 ≤ R := mul_nonneg hD (Real.exp_nonneg _)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hDom : ∀ᵐ ω ∂P, ENNReal.ofReal (‖Y ω‖^p) ≤
      S.indicator (fun _ ↦ ENNReal.ofReal (D^p)) ω := by
    filter_upwards [hBound,hOff] with ω hb ho
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb _)
    · rw [ho hw, norm_zero, zero_pow hp.ne', ENNReal.ofReal_zero, indicator_of_not_mem hw]
  have hPow : (∫⁻ ω, ENNReal.ofReal (‖Y ω‖^p) ∂P) ≤ ENNReal.ofReal (R^p) := by
    refine (lintegral_mono_ae hDom).trans ?_
    rw [lintegral_indicator_const hS]
    refine (mul_le_mul_left' hRare _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hD _)]
    congr 1
    dsimp only [R]
    rw [mul_pow,← Real.exp_nat_mul,show (p : ℝ) * -(ℓ / p) = -ℓ by field_simp [hpR.ne']; ring]
  rw [eLpNorm_eq_lintegral_rpow_enorm (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _),ENNReal.toReal_natCast]
  simp_rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.rpow_le_rpow hPow (by positivity : 0 ≤ 1 / (p : ℝ))).trans_eq ?_
  rw [ENNReal.ofReal_pow hR, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div_cancel hpR.ne', ENNReal.rpow_one]

theorem exp_neg_div_le_sqrt_inv {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp : 0 < p) :
    Real.exp (-(ℓ/p)) ≤ Real.sqrt (p/ℓ) := by
  have hU : 0 < ℓ/p := div_pos hℓ hp
  have hS := Real.sqrt_pos.mpr hU
  have hRoot : Real.sqrt (ℓ/p) ≤ ℓ/p + 1 := by
    nlinarith only [Real.sq_sqrt hU.le, sq_nonneg (Real.sqrt (ℓ/p)-1)]
  have hExp : Real.sqrt (ℓ/p) ≤ Real.exp (ℓ/p) := hRoot.trans (Real.add_one_le_exp _)
  rw [Real.exp_neg, show p/ℓ = (ℓ/p)⁻¹ by rw [inv_div], Real.sqrt_inv]
  exact inv_anti₀ hS hExp

theorem eLpNorm_le_of_exponential_exception_of_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {D d ℓ : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d)
    {S : Set Ω} (hS : MeasurableSet S) (hRare : P S ≤ ENNReal.ofReal (Real.exp (-ℓ)))
    (hBound : ∀ᵐ ω ∂P, X ω ≤ D) (hOff : ∀ᵐ ω ∂P, ω ∉ S → X ω ≤ d)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm X p P ≤ ENNReal.ofReal (d + D * Real.exp (-(ℓ / p))) := by
  let Y (ω : Ω) : ℝ := max (X ω-d) 0
  have hY : Measurable Y := (hX.sub_const _).max measurable_const
  have hY₀ (ω : Ω) : 0 ≤ Y ω := le_max_right _ _
  have hPoint (ω : Ω) : ‖X ω‖ ≤ d + Y ω := by
    rw [Real.norm_of_nonneg (hX₀ ω)]
    have h := le_max_left (X ω-d) 0
    change X ω ≤ d + max (X ω-d) 0
    linarith only [h]
  have hBoundY : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ D := hBound.mono fun ω hω ↦ by
    rw [Real.norm_of_nonneg (hY₀ ω)]
    exact max_le ((sub_le_self _ hd).trans hω) hD
  have hOffY : ∀ᵐ ω ∂P, ω ∉ S → Y ω = 0 := hOff.mono fun ω hω hw ↦ max_eq_right (sub_nonpos.mpr (hω hw))
  have hLp := eLpNorm_le_of_exponential_exception P hD hS hRare hBoundY hOffY hp
  have hp₁ : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  refine (eLpNorm_mono_ae_real (.of_forall hPoint)).trans ?_
  change eLpNorm ((fun _ : Ω ↦ d) + Y) p P ≤ _
  refine (eLpNorm_add_le aestronglyMeasurable_const hY.aestronglyMeasurable hp₁).trans ?_
  rw [eLpNorm_const' _ (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top _), measure_univ,
    ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hd]
  exact (add_le_add_left hLp _).trans_eq (ENNReal.ofReal_add hd (mul_nonneg hD (Real.exp_nonneg _))).symm

end FixedMass
