import Critical.ClockTimeProduce

/-! The terminal reading is the physical variance and the ten
real Fourier differences at a single face of the uncut course. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def observedClock (s : Gauge W φ m B L) (x : State) (j : ℕ) (u : ℝ) : ℝ :=
  let V := courseField (s.sample x) j u
  let G := Trajectory.Body.G x
  let Z := TwoLoop.Physical.matrix (fun k => ∫ z, obs k (V z) ∂supply P)
  Real.sqrt (G+Z).det / (d₀*ProbabilityTheory.variance (Alarm.Kernel.constant V) (supply P))

theorem TreeData.actual (p : s.TreeData x K N δ) (hx : Trajectory.Body.Safe β J L x) :
    ∃ j < (s.sample x).r.k, p.finish ∈ (s.sample x).r.arc j ∧
      p.finalValue = s.observedClock x j p.finish := by
  let a := p.data
  let j := a.index a.n
  have hj : j ≤ p.retained.k := a.prior _
  have hn := a.positive
  have he : a.n-1+1 = a.n := Nat.sub_add_cancel hn
  have h₀ : a.time a.n ≤ p.retained.logRadius (a.index a.n+1) := by
    have hh := a.hi (a.n-1)
    rw [he,← (a.frozen _ le_rfl).1] at hh
    exact hh
  have ht : p.finish ∈ Icc (p.retained.logRadius j) (p.retained.logRadius (j+1)) :=
    ⟨a.lo _,h₀⟩
  have h₁ := hj.trans p.retained.prior
  have h₂ := h₁.trans_lt p.visit.inside
  have h₃ := scan_arc h₁ (retained_arc p.retained hj ht)
  have ho : p.visit.p.Origin W φ (2+1) B := by rw [p.source]; exact (s.valid hx).origin
  have hh := retained_field ho p.retained hj ht
  rw [p.source] at h₂ h₃ hh
  refine ⟨j,h₂,h₃,?_⟩
  unfold observedClock
  rw [hh]
  rfl

end Gauge
end Critical.Shield.Method.Vary
