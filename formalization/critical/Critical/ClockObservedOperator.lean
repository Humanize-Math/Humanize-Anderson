import Critical.ClockObservedTrim
import Critical.ResidualFace

/-! Initial expansion and operator reading on just one retained path. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeOperatorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem TreeData.operator (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (r : Trajectory.Rules) (hd : r.δ ≤ 1/100) :
    ∀ᶠ N in atTop, ∀ {L R y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R → y < 0 →
      ∀ p : s.TreeData x r.K N r.δ, p.Aligned y rates J →
      ∃ e : TwoLoop.Endpoint, AtPoint e L x ∧
        OperatorReading φ (Seed.copy W 0) e x r.K N r.δ ∧ e.run.time e.run.n = p.finish := by
  filter_upwards [TreeData.trim h hb d r.power,Trimmed.project h hb d hj,
    Projected.residual_window W φ m d.profiles B J hj,
    Projected.centered_initial W φ m B J hj,initial_readings W φ m B J hj,
    eventually_ge_atTop (2:ℝ)] with N hm hp hr hi hv hN
  intro L R y s x hl hu hx hw ht hy p ha
  obtain ⟨a,ha,ta⟩ := hm hl hu hx hw ht p ha
  obtain ⟨b,hb',hs,h₁,_,hω,hb₀,tb,_⟩ := hp hl hu
    (hd.trans (by norm_num : (1:ℝ)/100 ≤ 1/2)) hx hw ht a ha
  obtain ⟨h₂,h₃⟩ := b.windows hb₀
  have hc := b.centered_of_residual hb' hx hN hl hu h₁ hω
    (hd.trans (by norm_num : (1:ℝ)/100 ≤ 1))
    (hr hx b hl hu r.basic.1 r.power hd hw ht hs h₂ h₃)
  obtain ⟨e,he,hf,te,_⟩ := b.initial hb' hx hN hs hy
    (hi hx b hl r.basic.1 r.power hd hw ht hs hc)
  exact ⟨e,he,hv s hx hl r.basic.1 r.power hd hw ht he hf,te.trans (tb.trans ta)⟩

end Gauge
end Critical.Shield.Method.Vary
