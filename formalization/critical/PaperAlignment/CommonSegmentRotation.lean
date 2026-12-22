import Critical.SpatialRestartOrbitInput
import Critical.SpatialRestartOrbitPoints

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentRotationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}

/-- The analytic inputs for the rotation step do not depend on the states
or on the chosen interpolation curve. -/
structure RotationRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀ : ℝ) : Prop where
  beta : β ≤ 1/100000000
  origin : OriginAtBase W φ m B J N beta
  move : MovingProbes m
  large : 1 ≤ N
  rate : δ < 1/200
  height : 64*(J+40) ≤ Tangent.Origin.root N
  price : C ≤ Real.exp (β/2*M)
  back : Room.BackLaw W φ m B f₀ C₁ M
  size : J ≤ M
  start : 800 ≤ M
  wide : Tangent.Cubic.Feed.Wide N
  early : Tangent.Cubic.Feed.Early β M
  switch : Room.MassSwitchLaw W φ m B M
  ordinary : Room.OrdinaryLaw W φ m B J R N
  earlyQuarter : Tangent.Cubic.Feed.Early (β/4) M
  bound : 0 ≤ R
  amount : 320*R ≤ Tangent.Origin.root N
  reflected : Room.ReflectedLaw W φ m B N
  nonneg : 0 ≤ δ
  lifts : Room.EvidenceLift W φ m B J R f₀ C₁ N
  fold : Room.FoldLift W φ m B J R f₀ C₁ N
  angle : Room.AngleLaw W φ m B J R N
  log : 100 ≤ Real.log N
  prices : Room.TurnPrices W φ m B J R f₀ C₁ N
  turn : Room.TurnLaw W φ m B f₀ C₁ M
  positive : 0 < f₀
  first : Meter.LeadingBounds P₀
  second : Meter.LeadingBounds H
  margin : 2*P₀ ≤ β*H
  scale : 6*H ≤ Tangent.Origin.root N^2
  major : H ≤ V₀
  floor : 102401 ≤ V₀
  mesh : 8*V₀^6 ≤ Tangent.Origin.root N
  scalar : ScalarAtBase W φ m B J N beta
  rotation : Tangent.Cubic.Feed.Scalar.RotatingSize N H K₀ A₀
  limit : H ≤ Tangent.Origin.root N^75
  cost : 800 < J

theorem OrbitSite.rotate {h : g.Room (-M,b r,0)}
    (e : g.OrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (d₀ : h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f₀ C₁ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1) :
    h.CubicBalance p₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  have hb₀ : β ≤ 1 := by linarith only [q.short]
  have q₁ : g.Shot (-β*M) :=
    g.strip_shot (by linarith only [mul_le_mul_of_nonneg_right hb₀ g.pos.le]) le_rfl
  have hband := (first_range (zero_lt_one.trans_le w.large) e.lower e.upper
    (e.regular.domain _ (Ioo_subset_Icc_self hr))).2
  have hterm := e.terminal.mono (mul_le_mul_of_nonneg_right w.price e.positive.le)
  have hy : y ≤ 0 := e.stop.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos zero_lt_two q.beta).le) g.pos.le)
  have hJ : 0 ≤ J := by linarith only [w.cost]
  have htrial := d₀.ready (δ:=δ) (w:=u₀) w.log w.beta e.interior e.safe w.lifts e.positive
    w.move w.wide w.earlyQuarter w.bound w.amount hterm q₁ w.back e.free e.unit e.mass e.slope
    w.size w.start w.scalar e.small hband w.second w.first w.margin w.scale e.start e.stop p₀
    w.early w.prices w.turn w.positive w.major w.floor w.mesh w.rate hclock
  exact (htrial.joint (hu:=w.beta) w.back e.interior e.safe e.free p₀ e.stop e.positive e.unit
    e.mass e.slope w.size w.start w.origin w.move w.wide w.early w.switch e.start hy hJ w.rate
    w.height w.ordinary w.earlyQuarter w.bound w.amount hterm w.reflected w.nonneg w.lifts w.fold
    w.angle w.log w.prices w.turn w.positive w.rotation w.limit h₁ h₂).1

#print axioms OrbitSite.rotate
end Gauge
end Critical.Shield.Method.Vary
