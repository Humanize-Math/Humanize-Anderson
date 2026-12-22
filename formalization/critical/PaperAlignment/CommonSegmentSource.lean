import PaperAlignment.CommonSegmentRotation
import PaperAlignment.CommonSegmentPlain
import PaperAlignment.CommonSegmentClosing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem OrbitSite.segment_source
    (e : g.OrbitSite b r l y N σ J R C L)
    (w : RotationRange W φ m B J R N M δ C f₀ C₁ K₀ A₀ H P₀ V₀)
    (s : g.OrbitSupply y N J R C ξ C₁ α₁ f₀ K₀ A₀)
    (p₀ : g.Shot y) (hr : r ∈ Ioo (0:ℝ) 1) {u₀ : Fast}
    (h₁ : |u₀.1| ≤ N*σ) (h₂ : u₀.2 = (N*σ) • L)
    (hclock : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
        u₀.1)
    (hrep : g.ReplayWindow J d) (ht : τ (-y) ≤ 1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048)
    (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase n₀ (b u)) (τ (-y)) a z) (Q z) r)
    (hq : Meter.KernelReader W Q) (hmark : Meter.Mark Q) :
    Nonempty (Room.OrbitBundle g n₀ (b r) (τ (-y)) a Q N ξ σ C₁ α₁) ∧
      Room.PlainBalance (D₁) P (τ (-y)) a (α₀) Q L σ (N^(-(2*δ))) := by
  obtain ⟨⟨d₁⟩,hrot⟩ := s (a:=a) (Q:=Q) e e.free.around.self_of_nhds hr hs ha hd hp hq hmark
  have hh := hs _ (Ioo_subset_Icc_self hr)
  have hg := (p₀.gap_prefix g e.safe.toInside hh hh).origin
  have ha' := (p₀.gap_prefix g e.safe.toInside hh
    (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)).origin
  have hbal := e.rotate w hrot p₀ hr h₁ h₂ hclock
  have hy : -M ≤ y := by linarith only [e.start,g.pos]
  have hy' : y ≤ -β*M := by linarith only [e.stop,mul_pos q.beta g.pos]
  exact ⟨d₁.segment_source hg ha',Room.segment_plain hbal hrep hy hy' ht e.free e.regular hr
    w.large e.lower w.cost hs ha e.positive e.unit hd e.slope e.mass hp hq w.rate⟩

#print axioms OrbitSite.segment_source
end Gauge
end Critical.Shield.Method.Vary
