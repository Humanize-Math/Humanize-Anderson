import Critical.AlarmMeanFlow

/-! The projected covariance contribution in Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator}

def second (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  let m := ∫ z, Kernel.constant V z ∂μ
  ∫ z, ‖coeff (V z unitVector - (m:ℂ) • unitVector) k‖^2 ∂μ

theorem second_sum (μ : Measure Z) [IsProbabilityMeasure μ]
    (a : RealAxis.HeatSymbol) (x : ℝ)
    (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖V z‖ ≤ B) :
    HasSum (fun k => multiplier a x k * second μ V k) (fluctuation μ V a x) := by
  let m := ∫ z, Kernel.constant V z ∂μ
  let v (z : Z) := V z unitVector - (m:ℂ) • unitVector
  let C := B+|m|
  have hc : 0 ≤ C := add_nonneg hb (abs_nonneg _)
  have he : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hv (z : Z) : ‖v z‖ ≤ C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((V z).le_opNorm _).trans (by rw [he,mul_one]; exact h z)
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,he,mul_one]
  let F (k : Grid 4) (z : Z) := multiplier a x k * ‖coeff (v z) k‖^2
  have meas (k : Grid 4) : Measurable (F k) := by
    have hq : Measurable (fun z => coeff (v z) k) :=
      (innerSL ℂ (torusOperatorMode 1 k)).measurable.comp
        ((continuous_id.sub continuous_const).measurable.comp hm)
    exact measurable_const.mul (hq.norm.pow_const _)
  have hs : HasSum (fun k => ∫ z, F k z ∂μ) (fluctuation μ V a x) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun k _ => multiplier a x k * C^2) (fun k => (meas k).aestronglyMeasurable)
      ?_ (.of_forall fun _ => (multiplier_sum a x).mul_right _)
      (integrable_const _) ?_
    · intro k
      filter_upwards with z
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (multiplier_pos a x k),
        abs_of_nonneg (sq_nonneg ‖coeff (v z) k‖)]
      refine mul_le_mul_of_nonneg_left ?_ (multiplier_pos a x k).le
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (norm_inner_le_norm _ _).trans (by
        rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]; exact hv z)
    · exact .of_forall fun z => energy_sum a x (v z)
  simpa only [F,integral_const_mul] using hs

theorem offset_sum (μ : Measure Z) [IsProbabilityMeasure μ] (a : RealAxis.HeatSymbol)
    (x b : ℝ) (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖V z‖ ≤ B) :
    HasSum (fun k => multiplier a x k * (second μ V k-b)*radiusTime x)
      (offset μ V a x b) := by
  have he := (heat_summable (pos x) a).hasSum.mul_left (2*radiusTime x)
  have hu := ((second_sum μ a x hm hb h).sub (he.mul_right b)).mul_right (radiusTime x)
  unfold offset normalized heatTrace
  rw [show radiusTime x*fluctuation μ V a x -
      2*(radiusTime x^2 * ∑' k, freeHeatSymbol (radiusTime x) (a.ω k))*b =
      (fluctuation μ V a x-(2*radiusTime x * ∑' k, freeHeatSymbol (radiusTime x) (a.ω k))*b)*
      radiusTime x by ring]
  exact hu.congr_fun (fun k => by unfold multiplier; ring)

theorem offset_bound (μ : Measure Z) [IsProbabilityMeasure μ] (a : RealAxis.HeatSymbol)
    (x b : ℝ) (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖V z‖ ≤ B) {R : ℝ}
    (hu : ∀ s : Finset (Grid 4), (∑ k ∈ s,
      multiplier a x k * |second μ V k-b| * radiusTime x) ≤ R) :
    |offset μ V a x b| ≤ R := by
  apply le_of_tendsto (offset_sum μ a x b hm hb h).abs
  filter_upwards with s
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,abs_of_pos (multiplier_pos a x _),abs_of_pos (pos x)]
  exact hu s

end Critical.Shield.Alarm.Mass
