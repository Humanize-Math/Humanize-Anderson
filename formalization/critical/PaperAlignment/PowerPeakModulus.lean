import PaperAlignment.PowerPeakWarm
import PaperAlignment.PowerPeakBridge
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
local notation "PT" => UnitTorus × UnitTorus

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cold_delta (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) {δ : ℝ} (hd : δ ≤ 1)
    (x y : UnitTorus) (hxy : dist x y ≤ δ*Real.sqrt heatRatio*Real.sqrt a.S) :
    ‖physicalHeatVector (L:=1) (ratioCold a) x - physicalHeatVector (L:=1) (ratioCold a) y‖ ≤
      3842*(coldNorm/a.S)*δ := by
  have hp := a.positive
  have hσ := heatRatio_pos
  have hx := coldNorm_nonneg
  have hl : dist x y / Real.sqrt (a.S*heatRatio) ≤ δ := by
    rw [div_le_iff₀ (by positivity),Real.sqrt_mul hp.le,mul_comm (Real.sqrt a.S),← mul_assoc]
    exact hxy
  have hm (p : UnitTorus) : ‖physicalHeatVector (L:=1)
      (show 0 < 4*(a.S*heatRatio) by positivity) p‖ ≤ coldNorm/a.S := by
    obtain ⟨hb,hk⟩ := exists_physicalHeatVector_norm_le_inverse.choose_spec
    have hg : 4*(a.S*heatRatio) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hu hσ.le,heatRatio_le]
    refine (hk (by positivity) hg p).trans ?_
    unfold coldNorm
    rw [div_div, mul_comm heatRatio]
    exact div_le_div_of_nonneg_left hb (by positivity)
      (by linarith only [mul_pos hp hσ])
  exact (warm_lipschitz (ratioCold a) (cold_norm a hu) hm x y (hl.trans hd)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem balanced_field (h : s.Room w) (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hM : 0 < M) (hτ : Real.exp t^2 ≤ M*s.startTime) (z : ℕ → Ω) :
    let a := h.contact hj.le ht
    ‖a.field z‖ ≤ ((1+q.setup.potential*M/β)*q.setup.potential*M)/a.S := by
  intro a
  have hp := a.positive
  have hh := q.beta
  have hP : 0 ≤ q.setup.potential := by
    have := q.setup.nonneg
    have := q.setup.ratio
    unfold Setup.potential
    positivity
  have h₀ := s.startTime_pos
  have he : a.S ≤ M*s.startTime := (h.true_arc_time hj.le ht).le.trans hτ
  have hv : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := h.bounded hj.le (restore W z)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => ?_)
  refine (initial_field a hh z h₀ hP he hv u).trans
    ((mul_le_mul_of_nonneg_left ((a.b.V z).le_of_opNorm_le hv u) (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_div_iff₀ h₀ hp]
  exact (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (1+q.setup.potential*M/β)*q.setup.potential)).trans_eq (by ring)
end Critical.Shield.Method.Vary.Gauge.Room
end
