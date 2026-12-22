import Critical.TransitArcMassLine
import Critical.TransitArcEarlier
import Critical.RingsResponse
import Critical.TransitGateActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortArcMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {V L' : ℝ}

theorem GateState.raised_safe (h : GateState W φ m B J V L M z) :
    Trajectory.Body.Safe (2*β) J M z := ⟨h.safe.toInside,h.safe.bound,
    h.safe.clock.trans (by linarith only [q.beta]),h.safe.small⟩

theorem earlier_distance (hu : 2*β ≤ 1) (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (f : Gauge W φ (doubleMethod m hu) B M) (hd : f.Ridge J R A)
    {norms : Collar.normalized (doubleMethod m hu)} (hr : f.Responds norms J R)
    (ha : 5*R ≤ A) (hv : 9*V/2+1 < R)
    (hn : (2*Real.pi)^2 ≤ M) (hn' : 2*R*(2*Real.pi)^2 ≤ M)
    (ht : ∀ x : State, Trajectory.Body.Safe (2*β) J M x → Tie (f.sample x) P)
    (hx : GateState W φ m B J V L M x) (hz : GateState W φ m B J V L' M z)
    (hl : L ≤ 2*M) (hl' : L' ≤ 2*M) (he : x.2 = z.2) :
    |z.1-x.1| ≤ 2*R/(MassRay.price (2*β) M/8) := by
  exact Gauge.mass_distance hd ha hr hn hn' hx.raised_safe hz.raised_safe he
    (hx.early_reading hu hl v g f hd (ht _ hx.raised_safe) hv)
    (hz.early_reading hu hl' v g f hd (ht _ hz.raised_safe) hv)

theorem earlier_price (hp : 0 < β) (R : ℝ) :
    ∀ᶠ M in atTop, 2*R/(MassRay.price (2*β) M/8) ≤ Real.exp (5*β*M) := by
  filter_upwards [eventually_ge_atTop (16*R/β)] with M hM
  have hh : 16*R ≤ Real.exp (β*M) := by
    linarith only [(div_le_iff₀ hp).mp hM,Real.add_one_le_exp (β*M)]
  rw [MassRay.price,RealAxis.HeatSymbol.time,div_div_eq_mul_div,
    div_le_iff₀ (by positivity),← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  rwa [show 5*β*M+2*(-(2*β*M)) = β*M by ring,show 2*R*8 = 16*R by ring]

def GateMassBound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J V M : ℝ) : Prop :=
  ∀ {L L' : ℝ} {x z : State}, GateState W φ m B J V L M x →
    GateState W φ m B J V L' M z → L ≤ 2*M → L' ≤ 2*M → x.2 = z.2 →
    |z.1-x.1| ≤ Real.exp (5*β*M)

end Critical.Shield.Method.Vary
