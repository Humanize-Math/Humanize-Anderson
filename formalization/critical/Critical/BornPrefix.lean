import Critical.BornRecorded
import Critical.WardTests

/-! The alarm hypothesis at a microscopic reading follows from the
height cap and the radial estimate at the same physical point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance bornPrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem prior_cost (h : Inward (s.sample x) P R A)
    (ht : Through (s.sample x) P y R)
    {j : ℕ} (hj : Face (s.sample x) t j) (hy : t ≤ y) :
    ∀ l < j, m.prefixAlarm W φ q (record s.pos x) (s.mesh x) (s.sample x).x
      (s.start x).good.2.1.1 l := by
  have hh : Through (s.sample x) P t R :=
    fun k hk v hv hvt => ht k hk v hv (hvt.trans hy)
  have he := h.reliable.2 j hj.bound
    (hh.near (by linarith only [h.large]) h.gap hj).1
  intro l hl k
  let p := record s.pos x
  let b := original W φ p.i B p.c p.kinetic
  have hb := m.alarms W (s.mesh x) (Readout.reference p) (s.start x).good.2.1.1 b l k
  exact (measureReal_mono hb).trans ((he l hl).safe k)

theorem sample_clock (h : Trajectory.Body.Safe β J L x) :
    |(s.sample x).x| ≤ 2*β/1000 := by
  let p := record s.pos x
  change |p.i.y*Real.sqrt p.G.det/p.i.length-1| ≤ _
  unfold p
  rw [clock_eq s.pos x h.toInside,(values s.pos x h.toInside).2.2,record_length]
  exact h.clock

end Gauge
end Critical.Shield.Method.Vary
