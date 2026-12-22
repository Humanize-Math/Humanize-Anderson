import PaperAlignment.PowerSigmaDense
import Critical.TangentFlowPulseTape
import Critical.SpatialRestartMacroCore
import Critical.BornHistory

/-! A single exceptional set for all balls. On its complement, agreement
of the unsmoothed noise on a ball implies agreement of the regularized
tape on a smaller ball whenever the ball contains the probes' supports. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaReadInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
set_option pp.deepTerms false
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall
open Metric TopologicalSpace

theorem raw_event (h : s.Room w) (hj : j < s.grid.k) :
    ∃ G : Set (ℕ → Ω), (ν₀) Gᶜ = 0 ∧
      ∀ z ∈ G, ∀ z' ∈ G, ∀ x : UnitTorus, ∀ R : ℝ,
      m.padding φ h.data.i s.grid j < R/2 → NoiseReads W z z' x R →
      h.sharedTape j z z' x (R/2) := by
  let d := m.padding φ h.data.i s.grid j
  let f := denseSeq UnitTorus
  choose U hu he using fun n => almost_reads h hj (f n)
  let T := m.restoredTape W φ h.data.i s.grid j
  let G := ⋂ n, U n
  refine ⟨G,?_,?_⟩
  · unfold G
    rw [Set.compl_iInter]
    exact measure_iUnion_null hu
  intro z hz z' hz' x R hd hh k y hy
  let F (u : ℕ → Ω) (v : UnitTorus) := (T u k v).re
  let B := {v | F z v = F z' v}
  have hc : IsClosed B := isClosed_eq
    (Complex.continuous_re.comp (T z k).continuous)
    (Complex.continuous_re.comp (T z' k).continuous)
  change y ∈ B
  rw [← hc.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (denseRange_denseSeq UnitTorus).exists_dist_lt y
    (lt_min hε (sub_pos.mpr hd))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hn
  have hs : testing d (f n) ⊆ testing R x := by
    intro v hv
    have hu := Metric.mem_closedBall.mp hv
    have hr := Metric.mem_closedBall.mp hy
    apply Metric.mem_closedBall.mpr
    change dist y (f n) < R/2-d at he₂
    change dist v (f n) ≤ d at hu
    change dist y x ≤ R/2 at hr
    linarith only [hu,hr,he₂,dist_triangle v (f n) x,dist_triangle (f n) y x,dist_comm (f n) y]
  refine ⟨f n,?_,he₁⟩
  exact he n z (Set.mem_iInter.mp hz n) z' (Set.mem_iInter.mp hz' n) (hh.mono hs) k


end Room
end Gauge
end Critical.Shield.Method.Vary
end

