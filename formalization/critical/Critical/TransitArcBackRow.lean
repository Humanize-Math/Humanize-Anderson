import Critical.TransitArcBackSignal
import Critical.TransitArcMeanRow
import Critical.TransitFlatScalar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open TwoLoop.Return.Difference.Fourth

theorem signal_row (p : g.Shot y) (t : ℝ) (X : Bloc) :
    radiusTime y * ‖h.massSignal t X (g.grid.firstFace y) y‖ = |p.massRow h hw t X| := by
  have he : h.massSignal t X (g.grid.firstFace y) y = p.spectrum h hw t X 0 := by
    rw [massSignal,Cubic.paired,even_zero,p.records_eq]
    exact p.marginal_spectrum h hw t X 0
  have ht : (h.contact p.bound p.arc).S = radiusTime y := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    rfl
  rw [he,Real.norm_eq_abs,p.massRow_eq,ht,abs_mul,abs_of_pos (Alarm.Mass.pos y)]

theorem signal_physical (p : g.Shot y) {t : ℝ} (ht : 0 < t) (e : State) :
    radiusTime y * ‖h.massSignal t (readingVelocity t x.2.1 e) (g.grid.firstFace y) y‖ =
      |radiusTime y * p.physicalRow h hw 0 (0,e,0)| := by
  have he : x.2.1 * Real.sqrt (- -M) ≥ Real.pi := h.inside.strength.1
  have hg := pos_of_mul_pos_left (Real.pi_pos.trans_le he) (Real.sqrt_nonneg _)
  rw [h.signal_row hw p,p.mass_physical,reading_forward ht hg]

end Room
end Gauge
end Critical.Shield.Method.Vary
