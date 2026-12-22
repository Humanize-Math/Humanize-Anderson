import Critical.TransitWideScreen
import Critical.MeterHalfCoverage

/-! On the longer mesh the smallness estimate uses the original
layer width and the quarter terminal exponent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarterCoresFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Alarm.Selection


theorem quarter_cores (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m.half.half 2 B (crudePrice m.half.half + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half.half B J R N := by
  obtain ⟨K,hK,hm,hk⟩ := capacity_quarter q.beta hu
  refine cores_budget d.half.half hh hb hT hp hK hm ?_
  have h := mul_le_mul_of_nonneg_right
    (by linarith only [hδ] : 8*(10*q.δ) ≤ 8*(10*β)) (zero_le_one.trans hK)
  change 8*(10*q.δ)*K < 1/100
  unfold Critical.Shield.Frozen.margin at hk
  linarith only [hk,h]

theorem quarter_covered (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m.half.half 2 B (crudePrice m.half.half + 13))
    (hg : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m.half B J R N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Covered W φ m.half.half B J R N := by
  have he : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop (by norm_num)
  filter_upwards [hg,he.eventually (quarter_cores d hh hb hδ hu hT hp)] with R hg hc
  filter_upwards [hg,hc,eventually_gt_atTop (0:ℝ)] with J hg hc hj
  filter_upwards [hg,hc,eventually_gt_atTop (64*J)] with N hg hc hn
  exact ⟨hc,hg.have_gauges,hg.switches,by linarith only [hg.radius],hj,hn⟩

end Gauge
end Critical.Shield.Method.Vary
