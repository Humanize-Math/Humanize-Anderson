import PaperAlignment.EarlierInitialId
import PaperAlignment.EarlierBareCost
import PaperAlignment.EarlierShort

/-! Simultaneous initial estimates from the unmodified bare derivative and the actual annular motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)




def BareObservation (D : Set (ℕ → Ω)) (n : ℕ) (Y : (ℕ → Ω) → ℝ) :=
  (∀ z ∉ D, ∀ x, ∃ U : Finset ((l : ℕ) × Fin (s.grid.tiles l).n), U.card ≤ n ∧
    ∀ j < s.grid.firstFace y, ∀ u, dist u x ≤ A^3*Real.exp y →
      (⟨j,(s.grid.tiles j).label u⟩ : (l : ℕ) × Fin (s.grid.tiles l).n) ∉ U →
        (h₀).mask j z u = 0 ∧ ∀ v, d.firstInsert v z j u = 0) ∧
  ∀ X : TangentV,
    let V := forward (r₀) w.2.1.2.1 X
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) →
      let T := Shot.sandwich (d.point e) z V.2.1 (d.firstVariation y V z)
      (d.point e).S*‖d.pointRow e (Nat.zero_le (endIndex)) X z‖ ≤ Y z * shortSize s V ∧
      ∀ p : PT, ‖Reading.report (d.point e).positive T p‖ ≤
        Reading.report_bound.choose * (Y z * shortSize s V) ∧
        ∀ (l : ℕ) (hl : l ≤ endIndex),
          Reading.report (d.point e).positive (d.pointRow e hl X z) p =
            Reading.report (d.point e).positive T p +
            ∑ j ∈ Finset.Ico 0 l, Reading.report (d.point e).positive (d.pointMotion e j X z) p

theorem bare_observation {D : Set (ℕ → Ω)} (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (d.point e).S ≤ 1) (hS : (d.point e).S ≤ A^i*s.startTime)
    (hr : (1+allGain m K)^(s.grid.firstFace y) ≤ A^j)
    (hc : ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => (h₀).mask r z) s.grid.k n i)
    (hj : s.grid.firstFace y < s.grid.k)
    (ht : s.grid.t (s.grid.firstFace y+1) ≤ A^i*s.grid.t 0) :
    d.BareObservation e D n (fun z => startEnvelope s i j ‖(h₀).width z‖) := by
  constructor
  · have hh : Real.exp y ≤ Real.sqrt (s.grid.t (s.grid.firstFace y+1)) := by
      have hh := Real.exp_le_exp.mpr e.arc.2
      rwa [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hh
    exact fun z hz => d.first_cells (d.fit.positive.le.trans d.fit.low) (hc z hz) hj ht hh
  intro X V
  filter_upwards [d.bare_operator e hg hp hu hS hr X, d.first_report e X,
    d.bare_entries e hg hp hu hS hr X] with z h₁ h₂ h₃ hs T
  refine ⟨h₁ hs,?_⟩
  intro p
  refine ⟨?_,fun l hl => h₂ hs l hl p⟩
  have hh := h₃ hs p
  rw [h₂ hs 0 (Nat.zero_le _) p,Finset.Ico_self,Finset.sum_empty,add_zero] at hh
  exact hh

end Board
end Gauge
end Critical.Shield.Method.Vary