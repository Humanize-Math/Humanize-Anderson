import Critical.TransitGatePortion

/-! Clock control on both finer meshes follows from the same balanced state. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateQuarterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A H : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}



variable {ρ : ℝ} {a : ℝ}

open Trajectory.Chart
namespace GateCourse
variable {V : ℝ} (h : p.GateCourse t A J H r)
include h


theorem quarter_safe (hn : n < i.last+1-k)
    (hz : Arrived t p.observations A n {a})
    (hnar : Narrow (β/2) H (i.stopLength (n+1)) r) :
    ∀ j < (p.chain n hn).n, ∀ u ∈ (p.chain n hn).arc j,
      Trajectory.Body.Safe (β/2/2) J (-u) ((p.chain n hn).piece (p.body n a) j u) := by
  have hc := fun n hn => (h.stages n hn).setup
  have hg := fun n hn => (h.stages n hn).gain
  obtain ⟨hb,s,hs⟩ := h.readings.stem h.initial h.size h.follows h.clock hc hg n hn a hz
  obtain ⟨U,F,hh⟩ := h.readings n hn a hz hb s hs
  obtain ⟨hl,hu⟩ := i.stop_separation h.size (show n ≤ i.last by omega)
  obtain ⟨ht',hb'⟩ := hh.close (hc n hn) (h.follows n hn) hl hu h.clock hb
  intro j hj u hm
  have hv := (ht'.gate (hg n hn) ((h.follows n hn).2.1 (p.body n a)).count hu).reach hj hm
  obtain ⟨hm₀,hM⟩ := Trajectory.StripChain.sizes hj hm
  exact hnar hm₀ (hM.trans hu) h.clock (hb' j hj u hm hv) ((h.state hn hz).2 j hj u hm).safe

end GateCourse
end Descent
end Critical.Shield.Method.Vary
