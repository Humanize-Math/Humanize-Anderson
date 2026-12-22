import Critical.SpatialRestartRead
import Critical.AnnulusConstantUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

namespace Board
variable (d : Board s w N θ M) [StandardBorelSpace Ω]
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "ord" => Tangent.Radii.order N A θ j
open Even.Pieces
local instance restartTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

/-- The first endpoint of a probe pair, equivalent to the saved stencil tag. -/
def savedTag (hj : j < endIndex) (i : Local.Lattice.Site (ord)) :
    Tag (lattice N A θ (j+1)) (annulus N θ) :=
  (⟨Fin.last j,i,fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)⟩,false)

def savedLaw (hj : j < endIndex) (t : UnitTorus) (i : Local.Lattice.Site (ord)) :=
  Twin.law (ν₀) (Raw.local_test W ((h₀).channels (endLevel))
    (((d.pairs (k:=j+1) hj).stencil (endLevel)).region (d.savedTag hj i) t)).measured.comap_le

include d in
omit [StandardBorelSpace Ω] in
theorem saved_level (hj : j ≤ endIndex) : level s N θ j ≤ endLevel := by
  have hh := (s.scheduled d.fit d.small (le_refl (endIndex))).arc.2
  rw [Tangent.Radii.radius,if_neg (Nat.lt_irrefl _),Real.log_exp] at hh
  have he : -Critical.Budget.a*A = -A/100 := by unfold Critical.Budget.a; ring
  rw [he]
  exact s.grid.first_le ((d.radius_upper hj).trans hh)

theorem saved_test (hj : j < endIndex) (t : UnitTorus) (i : Local.Lattice.Site (ord))
    {l : ℕ} (hl : l ≤ level s N θ j) {u : RealTorusL2}
    (hu : Supported u (Metric.ball (t+Local.Lattice.center i) (16*(M*Real.log N)*rad j))) :
    ∀ᵐ z ∂d.savedLaw hj t i, W.evaluate u (z.1 l) = W.evaluate u (z.2 l) := by
  refine (d.pairs (k:=j+1) hj).twin_region W ((h₀).channels (endLevel))
    (d.savedTag hj i) t hl (hl.trans (d.saved_level hj.le)) ?_
  change Supported u (Metric.ball (t+Local.Lattice.center i) (Tangent.Radii.window N M/(ord:ℝ)))
  rw [div_eq_mul_inv,inv_order hj]
  exact hu

end Board
end Gauge
end Critical.Shield.Method.Vary
