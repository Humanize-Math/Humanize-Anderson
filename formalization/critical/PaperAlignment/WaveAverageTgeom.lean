import PaperAlignment.WaveAverageDiameter
import PaperAlignment.CommonCovariance
import Critical.ContactCrudeProduct

/-! Payment of the fourth power of the diameter with half of the
available exponential decay, followed by three radial factors. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}

def amplification (c : ℝ) := (1+16/c)^4
def pairRate (c : ℝ) := c/6

theorem diameter_bound (p : Two) : Waves.Kernel.diameter p ≤ 2*diameter p := by
  have hl : dist p.1.1 p.1.2 ≤ diameter p := le_max_left _ _
  have hm : dist p.1.1 p.2.1 ≤ diameter p := (le_max_left _ _).trans (le_max_right _ _)
  have hr : dist p.1.1 p.2.2 ≤ diameter p := (le_max_right _ _).trans (le_max_right _ _)
  have he {x y : UnitTorus} (hx : dist p.1.1 x ≤ diameter p)
      (hy : dist p.1.1 y ≤ diameter p) : dist x y ≤ 2*diameter p := by
    rw [two_mul]
    exact (dist_triangle x p.1.1 y).trans (add_le_add ((dist_comm _ _).trans_le hx) hy)
  have hz : dist p.1.1 p.1.1 ≤ diameter p := by rw [dist_self];exact dist_nonneg.trans hl
  exact max_le (max_le (he hz hl) (he hm hr))
    (max_le (max_le (he hz hm) (he hz hr)) (max_le (he hl hm) (he hl hr)))

def threeRadial (c w : ℝ) (p : Two) :=
  let d := radialProfile (pairRate c) w
  d (p.1.2-p.1.1) * (d (p.2.1-p.1.1) * d (p.2.2-p.1.1))

theorem polynomial_payment (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    (1+2*t)^4 * Real.exp (-(c*t)) ≤ amplification c * Real.exp (-(c/2*t)) := by
  have hp := Real.add_one_le_exp (c/8*t)
  have hh : 1 + 2*t ≤ (1+16/c)*Real.exp (c/8*t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+16/c))
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg c) ht]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add,amplification]
  congr 2
  push_cast
  ring

theorem three_cost (hc : 0 < c) (hw : 0 < w) (p : Two) :
    (1+Waves.Kernel.diameter p/w)^4 * Real.exp (-(c*(diameter p/w))) ≤
      amplification c * threeRadial c w p := by
  have hd : 0 ≤ diameter p := dist_nonneg.trans (le_max_left _ _)
  have hh := div_le_div_of_nonneg_right (diameter_bound p) hw.le
  rw [mul_div_assoc] at hh
  have hu : 0 ≤ Waves.Kernel.diameter p := dist_nonneg.trans (Waves.Kernel.diameter_left p)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hh) 4)
    (Real.exp_pos _).le).trans ((polynomial_payment hc (div_nonneg hd hw.le)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by unfold amplification; positivity)
  have hl : dist p.1.1 p.1.2 ≤ diameter p := le_max_left _ _
  have hm : dist p.1.1 p.2.1 ≤ diameter p := (le_max_left _ _).trans (le_max_right _ _)
  have hr : dist p.1.1 p.2.2 ≤ diameter p := (le_max_right _ _).trans (le_max_right _ _)
  have dist_sub_zero (x y : UnitTorus) : dist (x-y) 0 = dist x y := by simpa only [sub_self] using dist_sub_right x y y
  simp only [threeRadial,radialProfile,pairRate,dist_sub_zero,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [dist_comm p.1.2,dist_comm p.2.1,dist_comm p.2.2]
  have h := mul_le_mul_of_nonneg_left (add_le_add hl (add_le_add hm hr)) (div_nonneg hc.le hw.le)
  convert neg_le_neg (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 6)) using 1 <;> ring

end Critical.Shield.Reset.Comparison
end
