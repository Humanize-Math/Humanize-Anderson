import Critical.ClockProfileProjected

/-! Endpoint observations on the physical subarc retained by the gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Projected
variable (p : s.Projected x K N δ)

def beginTime := p.data.time 0
def finish := p.data.time p.data.n
def coeff (_p : s.Projected x K N δ) := (2*Real.pi^2*Real.sqrt (Trajectory.Body.G x).det)⁻¹
def firstCharge := p.retained.profile (p.data.index 0) p.beginTime
def finalValue := Real.sqrt (Trajectory.Body.G x+
  TwoLoop.Physical.matrix (fun k => TwoLoop.Physical.M p.retained (p.data.index p.data.n) k p.finish)).det /
   (d₀*p.retained.profile (p.data.index p.data.n) p.finish)

theorem chosen (j : ℕ) :
    p.data.time j ∈ Icc (p.retained.logRadius (p.data.index j))
      (p.retained.logRadius (p.data.index j+1)) :=
  p.data.slice j (left_mem_Icc.mpr (p.data.ordered (Nat.le_succ j)))

theorem onArc (j : ℕ) : p.data.time j ∈ p.visit.p.r.arc (p.data.index j) :=
  scan_arc ((p.data.prior j).trans p.retained.prior)
    (retained_arc p.retained (p.data.prior j) (p.chosen j))

theorem face : Face (s.sample x) p.beginTime (p.data.index 0) := by
  rw [← p.source]
  exact ⟨((p.data.prior 0).trans p.retained.prior).trans p.visit.inside.le,p.onArc 0⟩

theorem before (h : p.Stopped y) (j : ℕ) : p.data.time j ≤ y :=
  (p.onArc j).2.trans ((p.visit.p.r.logPoint_mono
    (Nat.succ_le_succ ((p.data.prior j).trans p.retained.prior))).trans h)

def Initial (hx : Trajectory.Body.Safe β J L x) : Prop :=
  Window N (Real.exp (p.beginTime+L)) ∧
  (Real.exp (p.beginTime+L)^2)^2 ≤ N^(1/8:ℝ) ∧
  let b := s.firstOperator hx p.face
  let F := probeValue (remainder φ (Seed.copy W 0) (record s.pos x).i b x.2.1 x.1)
  let b₀ := ProbabilityTheory.variance (Alarm.Kernel.constant b.field) π₀
  |(b.mean (Seed.product P) 0 0).re+p.coeff/8*b₀| ≤ x.2.1^2*(K*N^(-δ))/6144 ∧
  (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) <
    x.2.1^2*(x.2.1^2*N^(-δ)/16384)^2 ∧
  (∀ l j, |cosine (Seed.product P) F l j| < x.2.1^2*(K*N^(-δ))/4096/2)

end Projected
end Gauge
end Critical.Shield.Method.Vary
