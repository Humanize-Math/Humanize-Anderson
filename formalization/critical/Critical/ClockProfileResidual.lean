import Critical.ClockProfileFaceMean

/-! With the physical profile estimates, only the centered residual remains at the first face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileResidualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def Residual (hx : Trajectory.Body.Safe β J L x) : Prop :=
  Window N (Real.exp (p.beginTime+L)) ∧
  (Real.exp (p.beginTime+L)^2)^2 ≤ N^(1/8:ℝ) ∧
  let b := s.firstOperator hx p.face
  let F := probeValue (remainder φ (Seed.copy W 0) (record s.pos x).i b x.2.1 x.1)
  (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂π₀) <
    x.2.1^2*(x.2.1^2*N^(-δ)/16384)^2

theorem centered_of_residual (h : p.Ready) (hx : Trajectory.Body.Safe β J L x) (hN : 2 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hc : 8 ≤ p.C) (hω : p.data.ω ≤ 1) (hd : δ ≤ 1)
    (hr : p.Residual hx) : p.Centered hx :=
  ⟨hr.1,hr.2.1,p.mean_bound h hx hN hl hu hr.1 hc hω hd,hr.2.2⟩

theorem initial_of_residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ N in atTop, ∀ {K L R A δ y : ℝ} {s : Gauge W φ m B L} {x : State}
      (hx : Trajectory.Body.Safe β J L x) (p : s.Projected x K N δ),
      N ≤ L → L ≤ 2*N → 8 ≤ p.C → p.data.ω ≤ 1 → δ ≤ 1/100 →
      Inward (s.sample x) P R A → Through (s.sample x) P y R →
      p.Stopped y → p.Ready → p.Residual hx → p.Initial hx := by
  filter_upwards [centered_initial W φ m B J hj,eventually_ge_atTop (2:ℝ)] with N he hN
  intro K L R A δ y s x hx p hl hu hc hω hd hw hv hy h hr
  exact he hx p hl (p.data.ctrl.unit.trans p.data.ctrl.limit)
    p.data.power hd hw hv hy (p.centered_of_residual h hx hN hl hu hc hω
      (hd.trans (by norm_num)) hr)

end Projected
end Gauge
end Critical.Shield.Method.Vary
