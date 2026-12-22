import Critical.ResetRMSBound
import Critical.JointInput

/-! Fourth moments of heat-smoothed vectors. A global bound for
exceptional samples follows by applying the ball estimate to t times
the vector. It costs only the reciprocal of the ball volume in the
fourth moment. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Method Method.MeanPath
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance alarmBridgeHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {t n β N τ C D A H : ℝ}


def Maximal (D : ℝ) :=
  ∀ {t n : ℝ} (ht : 0 < t) (hn : 0 < n), t/n^2 ≤ 1 →
    ∀ (u : UnitTorusL2) {A : ℝ},
    (∀ x, (∫ y in Metric.ball x (Real.sqrt t), ‖u y‖^2 ∂ν₀) ≤
      (25*Real.sqrt t)^4*A) →
    ∀ᵐ x ∂ν₀, ‖Sync.heat ht hn u x‖ ≤ D*n^4 + 25^4*A

theorem Maximal.crude (h : Maximal D) (ht : 0 < t) (hn : 0 < n) (hu : t/n^2 ≤ 1)
    (u : UnitTorusL2) (hc : ‖u‖ ≤ C) :
    ∀ᵐ x ∂ν₀, ‖Sync.heat ht hn u x‖ ≤ (D*n^4+25^4*C^2)/t := by
  let v := (t:ℂ) • u
  have he (x : UnitTorus) :
      (∫ y in Metric.ball x (Real.sqrt t), ‖v y‖^2 ∂ν₀) ≤
        (25*Real.sqrt t)^4*C^2 := by
    refine (setIntegral_le_integral (Lp.memLp v).norm.integrable_sq
      (.of_forall fun _ => sq_nonneg _)).trans ?_
    rw [complexL2_integral_norm_sq,show v = (t:ℂ) • u from rfl,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow,mul_pow,
      show Real.sqrt t ^ 4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht.le]]
    exact mul_le_mul (le_mul_of_one_le_left (sq_nonneg t) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _) (by positivity)
  have he' := h ht hn hu v he
  unfold v at he'
  rw [map_smul] at he'
  filter_upwards [he',Lp.coeFn_smul (t:ℂ) (Sync.heat ht hn u)] with x hx h'
  rw [h',Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le] at hx
  exact (le_div_iff₀' ht).mpr hx

theorem heat_fourth_le (ht : 0 < t) (hn : 0 < n) (u : UnitTorusL2)
    (hc : ‖u‖ ≤ C) (h : ∀ᵐ x ∂ν₀, ‖Sync.heat ht hn u x‖ ≤ A) :
    Integrable (fun x => ‖Sync.heat ht hn u x‖^4) ν₀ ∧
      fourth (Sync.heat ht hn u) ≤ A^2*C^2 := by
  let v := Sync.heat ht hn u
  have hu : ‖v‖ ≤ C := by
    have hh := Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
      (show 0 < Real.sqrt t/20 by positivity) (χ_measurable t) (χ_range t) (χ_inner ht)
    exact ((Sync.heat ht hn).le_opNorm _).trans ((mul_le_of_le_one_left
      (norm_nonneg _) hh.contract).trans hc)
  have hi := (Lp.memLp v).norm.integrable_sq.const_mul (A^2)
  have he : ∀ᵐ x ∂ν₀, ‖v x‖^4 ≤ A^2*‖v x‖^2 := by
    filter_upwards [h] with x hx
    rw [show ‖v x‖^4 = ‖v x‖^2 * ‖v x‖^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  have hj : Integrable (fun x => ‖v x‖^4) ν₀ := by
    exact hi.mono' ((Lp.memLp v).aestronglyMeasurable.norm.pow 4)
      (he.mono fun x hx => by rwa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖v x‖^4)])
  refine ⟨hj,(integral_mono_ae hj hi he).trans ?_⟩
  rw [integral_const_mul,complexL2_integral_norm_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)

theorem heat_fourth_int (ht : 0 < t) (hn : 0 < n) (hu : t/n^2 ≤ 1) (u : UnitTorusL2) :
    Integrable (fun x => ‖Sync.heat ht hn u x‖^4) ν₀ := by
  obtain ⟨D,_,h⟩ := heat_rms
  exact (heat_fourth_le ht hn u le_rfl (Maximal.crude h ht hn hu u le_rfl)).1

end Critical.Shield.Reset

