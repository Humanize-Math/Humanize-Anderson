import PaperAlignment.SecantLocal

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


def stopIndex (v : Gauge W φ m B L) (y : ℝ) (j : ℕ) := min j (v.grid.firstFace y)

def stopLog (v : Gauge W φ m B L) (y : ℝ) (j : ℕ) :=
  if j ≤ v.grid.firstFace y then v.grid.logPoint j else y

def stopTime (v : Gauge W φ m B L) (y : ℝ) (j : ℕ) :=
  if j ≤ v.grid.firstFace y then v.grid.t j else radiusTime y

structure Observation (v : Gauge W φ m B L) (y : ℝ) : Prop where
  bound : v.grid.firstFace y ≤ v.grid.k
  arc : y ∈ v.grid.arc (v.grid.firstFace y)

theorem Observation.ordered (h : v.Observation y) : Monotone (v.stopLog y) := by
  intro i j hij
  unfold stopLog
  split_ifs with hi hj hj
  · exact v.grid.logPoint_mono hij
  · exact (v.grid.logPoint_mono hi).trans h.arc.1
  · exact (hi (hij.trans hj)).elim
  · exact le_rfl

theorem Observation.range (h : v.Observation y) (j : ℕ) :
    v.stopIndex y j ≤ v.grid.k ∧
    v.grid.t (v.stopIndex y j) ≤ v.stopTime y j ∧
    v.stopTime y j ≤ (1+10*q.setup.δ/2)*v.grid.t (v.stopIndex y j) := by
  unfold stopIndex stopTime
  by_cases hj : j ≤ v.grid.firstFace y
  · rw [min_eq_left hj,if_pos hj]
    exact ⟨hj.trans h.bound,le_rfl,le_mul_of_one_le_left (v.grid.pos _).le
      (by linarith only [q.setup.pos])⟩
  rw [min_eq_right (not_le.mp hj).le,if_neg hj]
  let hr := v.grid.onArc h.bound h.arc
  have he : RealAxis.HeatSymbol.time hr.s = radiusTime y := by
    change RealAxis.HeatSymbol.time (-y) = radiusTime y
    simp [RealAxis.HeatSymbol.time,radiusTime]
  rw [← he]
  exact ⟨h.bound,hr.before,hr.after⟩

theorem Observation.advance (h : v.Observation y) (hj : l₁ < v.grid.firstFace y+1) :
    v.stopIndex y l₁ ≤ v.grid.k ∧
    v.grid.t (v.stopIndex y l₁) ≤ v.stopTime y (l₁+1) ∧
    v.stopTime y (l₁+1) ≤ (1+10*q.setup.δ/2)*v.grid.t (v.stopIndex y l₁) := by
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with he|hl
  · rw [he]
    simpa [stopIndex] using h.range (v.grid.firstFace y+1)
  have he := hl.trans_le h.bound
  rw [stopIndex,min_eq_left hl.le,stopTime,if_pos (Nat.succ_le_of_lt hl)]
  exact ⟨he.le,(v.grid.step _ he).1,(v.grid.drift _ he).2⟩

def stoppedSample (v : Gauge W φ m B L) (y : ℝ) (p z : State) (c : ℝ → ℝ) (k i j : ℕ) :=
  v.stripSample p z c k i (v.stopIndex y j)

def stripTable (v : Gauge W φ m B L) (y : ℝ) (p z : State) (c : ℝ → ℝ)
    (k i : ℕ) (u : ℝ) : Meter.Table (Space Ω) where
  n := v.grid.firstFace y + 1
  t := v.stopTime y
  time := v.stopLog y
  d j := v.stoppedSample y p z c k i j u
  P j := Meter.pulse (v.stoppedSample y p z c k i j) (v.stopTime y j) (chordAnchor p z k i) u

theorem strip_terminal (v : Gauge W φ m B L) (p z : State) (y u : ℝ) (c : ℝ → ℝ) (k i : ℕ) :
    let b := v.stripTable y p z c k i u
    b.time b.n = y ∧ b.t b.n = radiusTime y ∧
    b.d b.n = v.frozenSample L (atChord p z c (segmentAt k i u)) y := by
  simp [stripTable,stopTime,stopLog,stoppedSample,stopIndex,stripSample,chartStage,frozenSample]

end Gauge
end Critical.Shield.Method.Vary
