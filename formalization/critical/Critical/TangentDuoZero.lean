import Critical.TangentDuoSwitch
import Critical.TransitArcMeanRow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)

/-- No normalization cost is incurred at the zero velocity, even for
arbitrarily small prescribed scales. -/
theorem flat_zero (hl : l < s.grid.k) (hσ : 0 ≤ σ) (b Y : ℝ) :
    d.room.self_of_nhds.RawSwitch hl 0 σ b Y := by
  let m₀ := d.motion (Nat.zero_le endIndex) (0:TangentV)
  refine ⟨_,_,_,_,m₀,0,?_,by rw [abs_zero]; positivity,?_⟩
  · unfold m₀
    rw [d.motion_off]
    intro i hi
    omega
  have aux {i : ℕ} (hi : i ≤ s.grid.k) (hy : s.grid.logPoint (l+1) ∈ s.grid.arc i)
      (p : Ends) : Capped ν₀ 4
        (((h₀).adjustedForm (m₀.response i) 0 hi hy 0) (Cubic.Warm.sample p)).tangent
        (σ*Real.exp (b*A)/radiusTime (s.grid.logPoint (l+1))^3) := by
    have hu := Alarm.Mass.pos (s.grid.logPoint (l+1))
    refine ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),.of_forall ?_⟩
    intro z
    have hi₀ : Shot.insertion ((h₀).contact hi hy) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift ((h₀).contact hi hy) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift ((h₀).contact hi hy) z f)
      have hv : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    by_cases hz : z ∈ (h₀).safe i
    · simp [Room.adjustedForm,Shot.adjustedProbe,Shot.probeRead,hz,Shot.sandwich,hi₀,
        Cubic.Warm.adapted]
    · simp [Room.adjustedForm,Shot.adjustedProbe,Shot.probeRead,hz]
  exact ⟨aux hl.le (s.grid.arc_right l),aux hl (s.grid.arc_left (l+1))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem flat_factor (hg : 0 < x.2.1) (he : e ≠ 0) (hs : 0 ≤ σ)
    (hv : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*A)*σ) :
    |Shot.factor A (r₀) x.2.1 (readingVelocity (r₀) x.2.1 e)| ≤ Real.exp (0*A)*σ := by
  have hf := Gauge.reading_forward (d.fit.pos (Nat.zero_le _)) hg e
  have he' : ((0:ℝ),e,(0:State)) ≠ (0:Input) := by simp [he]
  rw [abs_of_pos (Shot.factor_pos _ _ _ _),Shot.factor,hf,if_neg he',zero_mul,
    Real.exp_zero,one_mul]
  refine max_le (by change |(0:ℝ)| ≤ σ;rwa [abs_zero]) ?_
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [s.pos])) hs)

end Board
end Gauge
end Critical.Shield.Method.Vary
