import PaperAlignment.CommonSafeSite
import PaperAlignment.CommonSegmentRotation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFlightSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent
variable {g : Gauge W φ m B M}
theorem SafeOrbitSite.joint_flight {h : g.Room (-M,b r,0)}
    (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (d₀ : h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f₀ C₁ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1) :
    let V := h.terminalChannels p₀ (arcDirection b r l (σ • L))
    h.CubicBalance p₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) ∧
    ∃ b₁ v₁ : ℝ, Meter.Flight N (N*σ) H δ (kinetic (b r)) L u₀
      (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) b₁ v₁ := by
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
    w.angle w.log w.prices w.turn w.positive w.rotation w.limit h₁ h₂)

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "n₀" => g.grid.firstFace y
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "α₀" => kinetic (b r)

theorem SafeOrbitSite.flight_source
    (e : g.SafeOrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (s : g.SafeOrbitSupply y N J R C ξ C₁ α₁ f₀ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048)
    (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase n₀ (b u)) (τ (-y)) a z) (Q z) r)
    (hq : Meter.KernelReader W Q) (hmark : Meter.Mark Q) :
    ∃ d₁ : Room.OrbitBundle g n₀ (b r) (τ (-y)) (α₀)
        (Meter.moved (D₁) (τ (-y)) a Q (α₀)) N ξ σ C₁ α₁,
    let V := d₁.home.terminalChannels p₀ (arcDirection b r l (σ • L))
    d₁.home.CubicBalance p₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) ∧
    ∃ b₁ v₁ : ℝ, Meter.Flight N (N*σ) H δ (α₀) L u₀
      (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) b₁ v₁ := by
  obtain ⟨⟨d₁⟩,hrot⟩ := s (a:=a) (Q:=Q) e e.free.around.self_of_nhds hr hs ha hd hp hq hmark
  exact ⟨d₁,e.joint_flight w hrot p₀ hr h₁ h₂ hclock⟩

end Gauge
end Critical.Shield.Method.Vary
