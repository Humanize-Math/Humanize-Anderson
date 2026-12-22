import PaperAlignment.WaveAverageDiagonal
import PaperAlignment.WaveAverageInverse

/-! Any diameter dominating the six endpoint distances can be used
in the wavecumulant bound. The two diagonal slots each spend two
powers of the weight. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)


def diameter (p : Two) :=
  max (max (dist p.1.1 p.1.2) (dist p.2.1 p.2.2))
    (max (max (dist p.1.1 p.2.1) (dist p.1.1 p.2.2))
      (max (dist p.1.2 p.2.1) (dist p.1.2 p.2.2)))

theorem diameter_left (p : Two) : dist p.1.1 p.1.2 ≤ diameter p :=
  (le_max_left _ _).trans (le_max_left _ _)
theorem diameter_right (p : Two) : dist p.2.1 p.2.2 ≤ diameter p :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem diameter_across (p : Two) : dist p.1.1 p.2.1 ≤ diameter p :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

def massCost (Q : ProbabilityMeasure Ω) (V : Ω → Edge → ℂ) (R : ℝ) (p : Two) :=
  (1 + diameter p/R)^4 * ‖cov Q V p‖

structure Weighted (Q : ProbabilityMeasure Ω) (V : Ω → Edge → ℂ) (R B : ℝ) : Prop where
  integrable : Integrable (massCost Q V R) ρ₂
  bound : (∫ p, massCost Q V R p ∂ρ₂) ≤ B

theorem Weighted.pair {V : Ω → Edge → ℂ} {R B : ℝ}
    (h : Weighted Q V R B) (hR : 0 < R) : PairCost Q V R B :=
  PairCost.of_weight _ diameter_across hR h.integrable h.bound

def price (p : Grid 4) :=
  8*(3/2*frequency p) + 2*(torusOperatorModeLipschitzConstant p : ℝ)^2

namespace Width
variable {y} (w : Width y)

theorem difference_price (p : Grid 4) (hw : w.t*(3/2*frequency p) ≤ 1/2)
    (z : Edge) {D : ℝ} (hd : dist z.1 z.2 ≤ D) :
    ‖difference p (w.undo p) z‖ ≤ price p * y.S * (1+D/Real.sqrt y.S)^2 := by
  let L : ℝ := torusOperatorModeLipschitzConstant p
  let u := w.undo p
  have hp := y.positive
  have hf : 0 ≤ frequency p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ D := dist_nonneg.trans hd
  have hm := Real.sq_sqrt hp.le
  have hc : y.S ≤ y.S * (1+D/Real.sqrt y.S)^2 :=
    le_mul_of_one_le_right hp.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hb : dist z.1 z.2 ^2 ≤ y.S * (1+D/Real.sqrt y.S)^2 := by
    conv_rhs => lhs;rw [← hm]
    rw [← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
    exact pow_le_pow_left₀ dist_nonneg (hd.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) 2
  have ht := (lipschitzWith_torusOperatorModeFn p).dist_le_mul z.1 z.2
  rw [dist_eq_norm] at ht
  have hg : ‖mode p z.1 - mode p z.2‖^2 ≤
      L^2 * (y.S * (1+D/Real.sqrt y.S)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hh := w.undo_budget p (w.shape_upper p) hw
  have hu : u^2 ≤ 4 := by
    have hu' : |u| ≤ 2 := hh.1
    nlinarith only [sq_abs u,pow_le_pow_left₀ (abs_nonneg _) hu' 2]
  rw [difference,Complex.norm_real,Real.norm_eq_abs]
  rw [show 1-(w.undo p)^2*testPhase p z =
      -(u^2-1) + u^2 * (‖mode p z.1 - mode p z.2‖^2/2) by unfold testPhase u;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ u^2 * (‖mode p z.1 - mode p z.2‖^2/2))]
  refine (add_le_add hh.2 (mul_le_mul hu (div_le_div_of_nonneg_right hg
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by norm_num))).trans ?_
  change _ ≤ (8*(3/2*frequency p) + 2*L^2) * y.S * (1+D/Real.sqrt y.S)^2
  linarith only [mul_le_mul_of_nonneg_right (w.upper.trans hc) hf]
end Width

end Kernel
end Critical.Waves
end
