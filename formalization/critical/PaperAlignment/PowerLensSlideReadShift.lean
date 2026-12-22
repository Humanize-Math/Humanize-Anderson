import PaperAlignment.PowerLensSlideReadCenter
import PaperAlignment.PowerLensPair
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}


def shortShift (μ : Measure Ω) (V : Ω → UnitTorusOperator) (q : Pair) (z : Ω) :=
  Reading.shortReport a.positive (half_pos heatRatio_pos) (V z) q -
    ∫ b, Reading.shortReport a.positive (half_pos heatRatio_pos) (V b) q ∂μ

def beamShift (μ : Measure Ω) (V : Ω → UnitTorusOperator) (q : Pair) (z : Ω) :=
  a.inversePoint (((a.base^2:ℝ):ℂ) • V z) q -
    ∫ b, a.inversePoint (((a.base^2:ℝ):ℂ) • V b) q ∂μ

theorem shift_price {D r : ℝ} (hd : ProbePrice D)
    (hr : 0 < r) (hu : r ≤ 1) (hπ : 2*Real.pi*r ≤ 1)
    (hs : a.S = r^2) (hG : matrixCube G (1/8)) (ha : a.a = matrixHeat G hG)
    (hV : Integrable V μ) (hc : ∀ q : Pair, Bound μ 128 (a.shortShift μ V q) L) (q : Pair) :
    Bound μ 128 (a.beamShift μ V q) (D^2*L) := by
  exact a.inverseProbe_center (V:=V) (μ:=μ) (k:=128) (L:=L) hd hr hu hπ hs hG ha
    (by norm_num) hV hc q

end Critical.Trajectory.FirstContact.Contact
end

