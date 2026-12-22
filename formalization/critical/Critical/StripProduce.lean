import Critical.StripDescent
import Critical.StripStage

/-! Scheduling all intervals for a physical shooting experiment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

namespace Descent
open Trajectory (Rules)
variable {i : Cutoff} {k : ℕ}

def Follows (p : Descent W φ m B i k) (r : Rules) : Prop :=
  ∀ n, ∀ h : n < i.last+1-k, r.Follows (p.chain n h)

theorem produce (r : Rules) (hr : ∀ᶠ N in atTop, r.Local N)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    ∀ᶠ k in atTop, ∀ i : Cutoff, 1 ≤ i.length → k < i.last →
      ∃ p : Descent W φ m B i k, p.Follows r := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp hg
  filter_upwards [r.build_all hr,scale_tendsto.eventually (eventually_ge_atTop T)]
    with k h hk
  intro i hi hj
  choose p hp using h i hi hj
  let g (n : ℕ) (hn : n < i.last+1-k) := (ht _ (hk.trans (i.stop_lower hi hj hn))).some
  exact ⟨⟨(ht _ hk).some,g,p⟩,hp⟩

end Descent
end Critical.Shield.Method.Vary
