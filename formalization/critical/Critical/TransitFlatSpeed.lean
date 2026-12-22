import Critical.TransitFlatSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFlatSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}





theorem stationary_gain (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (scale (j+1))) (hb : β/2 ≤ 1) (hm : D₀/scale (j+1) ≤ 1/128)
    (ht : t ∈ Ioo (0:ℝ) 1) (f : ℝ → ℝ) :
    let v := (levelVelocity j w y f t).2.1
    |2*v.2.1| + ‖v.2.2‖ ≤ 1601*naturalSize (j+1) w y := by
  have hn := scale_pos (j+1)
  have he := (coupling_gain e d hb hm ht).2
  change |2*deriv (couplingAt (j+1) w y) t| + ‖secondChange w y‖ ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),naturalSize]
  unfold Secant.weight at he
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc (1601:ℝ),add_mul (‖secondChange w y‖),div_mul_cancel₀ _ hn.ne']
  linarith only [he,abs_nonneg (firstChange (j+1) w y),
    mul_nonneg hn.le (norm_nonneg (secondChange w y))]

theorem stationary_time {Y : ℝ}
    (h : ∃ n, j ≤ n ∧ n ≤ j+1 ∧ Y = -β*scale n) :
    Y = -(β/2)*(2*scale (j+1)) ∨ Y = -(β/2)*scale (j+1) := by
  obtain ⟨n,hl,hr,rfl⟩ := h
  rcases show n = j ∨ n = j+1 by omega with rfl|rfl
  · right
    rw [scale_succ]
    ring
  left
  ring

end Gauge
end Critical.Shield.Method.Vary
