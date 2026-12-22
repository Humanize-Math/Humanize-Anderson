import PaperAlignment.PowerRealSource
import PaperAlignment.PowerRealPair
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance realBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

theorem inversePoint_bound (hV : AEStronglyMeasurable V μ)
    (hl : 0 ≤ L) (hp : 4 ≤ p)
    (hb : ∀ q : Pair, eLpNorm (fun z => a.inversePoint (((a.base^2:ℝ):ℂ) • V z) q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal L) (q : Pair) :
    MomentBound μ (p-4) (fun z => ((a.S^3:ℝ):ℂ) *
      physicalHeatSmoothedKernel a.half_ratio_pos
        (a.legged a.half_ratio_pos a.half_ratio_le (V z)) q) L := by
  refine ⟨hl,?_,?_⟩
  · have hc : Continuous (fun U : UnitTorusOperator => ((a.S^3:ℝ):ℂ) *
        physicalHeatSmoothedKernel a.half_ratio_pos U q) := by
      unfold physicalHeatSmoothedKernel
      fun_prop
    exact hc.comp_aestronglyMeasurable ((a.continuous_legged a.half_ratio_pos
      a.half_ratio_le).comp_aestronglyMeasurable hV)
  · rw [order,order_eq,abs_of_nonneg (sub_nonneg.mpr hp),sub_add_cancel]
    simpa only [a.inversePoint_legged] using hb q

theorem report_lowering (hS : a.S ≤ 1) (hl : 0 ≤ L)
    {f g : UnitTorusL2} (hf : volumeCost f ≤ a.S) (hg : volumeCost g ≤ a.S) :
    (a.base^2)⁻¹ * (volumeCost f * (volumeCost g * L)) ≤ 4*L := by
  have hh := Reading.base_lower a hS
  have hx := a.base_pos
  rw [←div_eq_inv_mul,div_le_iff₀ (by positivity)]
  have he := mul_le_mul (hf.trans hh) (hg.trans hh) (volumeCost_pos g) (by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right he hl).trans_eq (by ring)

/-- The two physical inverse legs can be removed with the absolute factor
four, independently of the radius, anisotropy and smoothing ratio. -/
theorem report_of_inversePoint (hS : a.S ≤ 1) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (hV : AEStronglyMeasurable V μ)
    (hl : 0 ≤ L) (hp : 4 ≤ p)
    (hb : ∀ q : Pair, eLpNorm (fun z => a.inversePoint (((a.base^2:ℝ):ℂ) • V z) q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal L) (q : Pair) :
    eLpNorm (fun z => Reading.report a.positive (V z) q)
      (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (4*L) := by
  let t := a.S * heatRatio / 2
  have ht := a.half_ratio_pos
  have hu := a.half_ratio_le
  have hε := sub_pos.mpr a.half_ratio_lt
  let f := a.weightedProbe hε q.1
  let g := a.weightedProbe hε q.2
  have hf : volumeCost f ≤ a.S := a.weightedProbe_volume hG ha hε _
  have hg : volumeCost g ≤ a.S := a.weightedProbe_volume hG ha hε _
  have he : a.S / 16 = t + (t + (a.S/16 - a.S * heatRatio)) := by unfold t; ring
  have hh := smoothed_kernel_pair ht ((a.S^3:ℝ):ℂ)
    ((a.continuous_legged ht hu).comp_aestronglyMeasurable hV) hl
    (a.inversePoint_bound hV hl hp hb) f g
  have hy := hh.scale ((a.base^2)⁻¹)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹)] at hy
  have hi := (hy.mono (a.report_lowering hS hl hf hg)).upper
  rw [order,order_eq,abs_of_nonneg (sub_nonneg.mpr hp),sub_add_cancel] at hi
  have heq : (fun z => Reading.report a.positive (V z) q) =
      fun z => ((a.base^2)⁻¹:ℝ) • (((a.S^3:ℝ):ℂ) * ⟪torusFourierHeat t ht.le f,
        a.legged ht hu (V z) (torusFourierHeat t ht.le g)⟫_ℂ) := by
    funext z
    have hh := div_pos a.positive (show (0:ℝ) < 16 by norm_num)
    unfold f g Reading.report
    rw [a.legged_probe ht hu hε hh he (V z) q.1 q.2,Complex.real_smul]
    have hn : (↑(a.base^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos a.base_pos).ne'
    rw [Complex.ofReal_inv]
    change _ = _ * (_ * (_ * physicalHeatSmoothedKernel hh (V z) q))
    rw [mul_left_comm, inv_mul_cancel_left₀ hn]
  rw [heq]
  exact hi

end Critical.Trajectory.FirstContact.Contact
end
