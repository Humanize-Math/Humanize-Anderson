import PaperAlignment.CommonSegmentBundle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "n₀" => g.grid.firstFace y
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "α₀" => kinetic (b r)

theorem orbit_range_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    ∀ᶠ N : ℝ in atTop, ∀ {M y r l Z J R C D₀ H : ℝ} {g : Gauge W φ m B M}
      {a m₀ L : Coordinates.Kinetic} {b : ℝ → State} {Q : (ℕ → Ω) → UnitTorusOperator}
      {u₀ : Fast},
    g.OrbitSite b r l y N (Z/N) J R C L →
    OrbitRange g y N J R δ ξ C →
    g.Shot y → r ∈ Ioo (0:ℝ) 1 →
    |u₀.1| ≤ N*(Z/N) → u₀.2 = (N*(Z/N)) • L →
    Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/(Z/N)) * (N*(Z/N)) =
        u₀.1 →
    (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) →
    ‖a‖ ≤ β/2048 → ‖m₀‖ ≤ β/1024 →
    HasDerivAt (fun t => kinetic (b t)) ((Z/N) • L) r →
    (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (radiusTime y) a z) (Q z) r) →
    Meter.KernelReader W Q → Meter.Mark Q →
    -M+Real.log 32/2 ≤ y → 2*Real.pi*Real.sqrt (radiusTime y) ≤ 1 →
    ‖kinetic (b r)-a‖ ≤ (M^4)⁻¹ → 0 < Z → 1 ≤ H → 256/β ≤ D₀ →
    ‖a‖+N^(-(2*δ)) ≤ Meter.radius →
    let d := g.gridPhase (g.grid.firstFace y) (b r)
    Meter.SegmentSafe d (radiusTime y) a m₀ (radiusTime y/(β/2)) →
    N*Meter.primary law₀ d (radiusTime y) a ∈ Icc (1:ℝ) (256/β) →
    |N*Meter.velocity law₀ d (radiusTime y) a L Q (Z/N)| ≤ H →
    Meter.SegmentBandBounds law₀ d (radiusTime y) a m₀ Q N (N^ξ) (N^(2*ξ)*(Z/N)) ∧
    Meter.Finish law₀ d (radiusTime y) a L Q Z N D₀ (N^(-(2*δ))) H := by
  filter_upwards [orbit_range_closing W φ m B hξ hd hx] with N hclose
  intro M y r l Z J R C D₀ H g a m₀ L b Q u₀ e o p₀ hr h₁ h₂ hclock hs ha hm hder hp hq hmark
    hstart hπ hnear hz hH hD hwidth d hsafe hpri hvel
  have hh := hclose (m₀:=m₀) (D₀:=D₀) (H:=H) (Q:=Q) e o p₀ hr h₁ h₂ hclock hs ha hm hder
  have ht : τ (-y) = radiusTime y := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [ht] at hh
  exact hh hp hq hmark hstart hπ hnear hz hH hD hwidth hsafe hpri hvel

#print axioms orbit_range_physical
end Gauge
end Critical.Shield.Method.Vary
