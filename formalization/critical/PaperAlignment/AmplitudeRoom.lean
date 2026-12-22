import PaperAlignment.AmplitudeReplay
import PaperAlignment.OrbitScreen

/-! Rotations act on the physical potential, the Hamiltonian and
the true screened inverse on every mesh arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeRoomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

namespace Room

variable (h : s.Room w)
open Critical.Amplitude FreeSum Pulse
variable {r : Axes} {z z' : ℕ → Ω}

variable {h} {d : ℝ} (ht : h.RotatedTape r z z') (hm : SymmetricProbes m)
  (hd : SymmetricKernel m.d.φ) (hg : G w.2.1 = Amplitude.principal d)

include hg in
theorem axis_symbols (h : s.Room w) (r : Axes) :
    AxisHeat r h.symbol ∧ Intertwines r h.data.kinetic.D h.data.kinetic.D := by
  have he : h.data.G = Amplitude.principal d := ((values _ _ h.inside).2.2).trans hg
  have hh (X : KineticMatrix) (hx : matrixCube X (1/8)) (hu : X = Amplitude.principal d) :
      AxisHeat r (matrixHeat X hx) ∧ Intertwines r (matrixKinetic X hx).D (matrixKinetic X hx).D := by
    subst X
    exact ⟨principal_axisHeat r hx,principal_intertwines r hx⟩
  exact hh _ h.cube he

include ht hm hd hg in
theorem RotatedTape.hamiltonian (k : ℕ) :
    Intertwines r ((h.stage k).A (restore W z)) ((h.stage k).A (restore W z')) := by
  rw [← h.play_eq,← h.play_eq,ht k]
  have ha := axis_symbols hg h r
  exact (replay_rotation hm hd s.grid ha.1 s.rolling_good.2.1.1 h.data.i B h.data.c
    h.data.kinetic (h.deck k (restore W z)) ha.2 k).2

include ht hm hd hg in
theorem RotatedTape.potential (k : ℕ) (f : UnitTorusL2) :
    s.potentialAt k w z' (r.pull f) = r.pull (s.potentialAt k w z f) := by
  rw [← h.play_current,← h.play_current]
  change (h.play k k).V (h.deck k (restore W z')) _ = _
  rw [ht k]
  have ha := axis_symbols hg h r
  exact (replay_rotation hm hd s.grid ha.1 s.rolling_good.2.1.1 h.data.i B h.data.c
    h.data.kinetic (h.deck k (restore W z)) ha.2 k).1 f

include ht hm hd hg in
theorem RotatedTape.inverse (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (f : UnitTorusL2) :
    (h.contact hj hy).G z' (r.pull f) = r.pull ((h.contact hj hy).G z f) := by
  let a := h.contact hj hy
  have ha : AxisHeat r a.a := (axis_symbols hg h r).1
  exact (ht.hamiltonian hm hd hg j).resolved ha (a.inverse z) (a.inverse z') f

#print axioms RotatedTape.inverse
end Room
end Gauge
end Critical.Shield.Method.Vary
