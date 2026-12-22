import Critical.TransitArcLegTiltStep
import Critical.TransitArcLegTiltSeries
import Critical.FastThetaRate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltWeightOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}

def legWaves (f : I → ℝ) (x : UnitTorus) := unitKernelSeries (fun k => (f k:ℂ)) x

theorem stripValue_eq (a : Coordinates.Kinetic) (t : ℝ) (k : I) :
    stripValue t a k = symbol (G (0,0,a)) t k := by
  rw [stripValue,flat_rate,symbol,refShift,refSymbol]
  have he : squareSum (periodicFrequency 1 k) = frequency k := by
    simp [squareSum,periodicFrequency,frequency]
  rw [he]
  congr 2
  ring

theorem legWaves_sum {f : I → ℝ} (hf : Summable f) (x : UnitTorus) :
    Summable (fun k => (f k:ℂ) * torusOperatorModeFn 1 k x) := by
  refine Summable.of_norm_bounded _ hf.norm (fun k => ?_)
  rw [norm_mul,Complex.norm_real,show ‖torusOperatorModeFn 1 k x‖ = 1 by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe],mul_one]

def tiltPrice := 4096*256*(traceCost+continuum)

theorem tiltPrice_pos : 0 < tiltPrice := by
  have := traceCost_positive
  have := continuum_pos
  unfold tiltPrice
  positivity

theorem stripError_series (ht : 0 < t) (ht' : t ≤ 1) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) (hh₂ : u^2 = h) (hp : 0 ≤ u) :
    Summable (stripError t a L h) ∧
    ∀ x, ‖legWaves (stripError t a L h) x‖ ≤ tiltPrice/t^3*u := by
  have hv : t/16 ≤ 1 := by linarith only [ht']
  have hx : 0 < t/16 := by positivity
  have hb : (t/16)^2*scalarTrace (t/16) ≤ traceCost+continuum := by
    linarith only [(abs_le.mp (trace_rate hx hv)).2,mul_le_of_le_one_right traceCost_positive.le hv]
  have H := (heat_sum hx 1).mul_left (4096/t*u)
  have he (k : I) : ‖(stripError t a L h k:ℂ)‖ ≤
      4096/t*u * freeHeatSymbol (t/16) (massiveFrequency 1 k) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact stripError_bound ht ha hl hh hu hh₂ hp k
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he H
  refine ⟨Summable.of_norm ?_,fun x =>
    (unitKernelSeries_norm_le hf x).trans ((hf.tsum_le_tsum he H).trans ?_)⟩
  · simpa only [Complex.norm_real] using hf
  rw [tsum_mul_left]
  change 4096/t*u * scalarTrace (t/16) ≤ _
  refine (le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 4096*256/t^3*u by positivity)).trans_eq (by unfold tiltPrice; ring)))
  exact le_of_eq (by field_simp; ring)

end Critical.LinearFlow.Meter
