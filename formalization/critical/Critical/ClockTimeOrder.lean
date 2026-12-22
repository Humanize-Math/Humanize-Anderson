import Critical.OrdinaryFirstBound
import Critical.ClockTimeCoarse

/-! The projected mean at the common observation time supplies all
ten kinetic shifts. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeSharpShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical




theorem projected_order (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, AtTime W φ m B J N rates (C/N) := by
  obtain ⟨C,hC,hc⟩ := Ordinary.first_bound (scope:=fun _ => True) h hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp hc
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (0:ℝ)] with N hX' hn
  intro v hl _ hv r hr j hj ha
  have hp := hX _ (hX'.trans hl) v rfl hv r j (hj.trans r.prior) _
    (scan_arc (hj.trans r.prior) (retained_arc r hj ha)) (by linarith only [hn,hr])
  rw [MeanPath.value,retained_field hv.1.origin r hj ha] at hp
  exact hp.trans (div_le_div_of_nonneg_left hC hn hl)

theorem shift_order (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ K : ℝ, ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules}, K ≤ a.K →
      Gain W φ m B J R (rates.height φ β J) N a →
      Shift W φ m B J R N ((a.K/N)/2) := by
  obtain ⟨_,_,hd⟩ := projected_order h hb d
  exact shift_of_order hb hβ d hd

end Gauge
end Critical.Shield.Method.Vary
