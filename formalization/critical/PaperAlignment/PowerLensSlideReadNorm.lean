import PaperAlignment.PowerLensSlideReadVolume
import PaperAlignment.PowerLensPair
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

theorem inverseProbe_bound {D r : ℝ} (hd : ProbePrice D)
    (hr : 0 < r) (hu : r ≤ 1) (hπ : 2*Real.pi*r ≤ 1)
    (hs : a.S = r^2) (hG : matrixCube G (1/8)) (ha : a.a = matrixHeat G hG)
    {k : ℕ} (hk : 4 ≤ k)
    (hV : AEStronglyMeasurable V μ)
    (hb : ∀ q : Pair, Bound μ k (fun z =>
      Reading.shortReport a.positive (half_pos heatRatio_pos) (V z) q) L) (q : Pair) :
    Bound μ k (fun z => a.inversePoint (((a.base^2:ℝ):ℂ) • V z) q) (D^2*L) := by
  let t := a.S*heatRatio/2
  have ht := a.half_ratio_pos
  have hl := (hb q).pos
  have he : order ((k:ℝ)-4) = k := by
    rw [order,order_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)),
      sub_add_cancel,ENNReal.ofReal_natCast]
  have hw (y : Pair) : MomentBound μ ((k:ℝ)-4) (fun z =>
      ((a.S^3:ℝ):ℂ)*physicalHeatSmoothedKernel ht (V z) y) L := by
    have hh := hb y
    have ht' : heatRatio/2*a.S = t := by unfold t;ring
    have hj : (fun z => Reading.shortReport a.positive (half_pos heatRatio_pos) (V z) y) =
        (fun z => ((a.S^3:ℝ):ℂ)*physicalHeatSmoothedKernel ht (V z) y) := by
      funext z
      unfold Reading.shortReport physicalHeatSmoothedKernel
      rw [pulse_congr _ ht ht' y.1,pulse_congr _ ht ht' y.2]
    rw [hj] at hh
    exact ⟨hl,hh.measured,by rw [he];exact hh.upper⟩
  have hf := hd a hr hu hπ hs hG ha
  have hD := (volumeCost_pos _).trans (hf q.1)
  have hc : volumeCost (a.inverseProbe q.1)*(volumeCost (a.inverseProbe q.2)*L) ≤ D^2*L := by
    rw [sq,mul_assoc]
    exact mul_le_mul (hf _) (mul_le_mul_of_nonneg_right (hf _) hl)
      (mul_nonneg (volumeCost_pos _) hl) hD
  have hh := (smoothed_kernel_pair ht ((a.S^3:ℝ):ℂ) hV hl hw
    (a.inverseProbe q.1) (a.inverseProbe q.2)).mono hc
  simp_rw [a.inverseProbe_pair]
  exact ⟨hh.pos,hh.measured,by rw [←he];exact hh.upper⟩

end Critical.Trajectory.FirstContact.Contact
end

