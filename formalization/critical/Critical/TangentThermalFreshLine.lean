import Critical.TangentThermalGateView
import Critical.AnnulusFrozenSubtract
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFreshLineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

/-- Gradient of the observed, heat-tested solution in a raw Gaussian direction. -/
def heatLine (a : Contact (ℕ → Ω) β) (l : ℕ) (z : ℕ → Ω)
    (p : Ends) : D₀ →L[ℝ] ℂ :=
  let v := fun x => a.G z (Shot.markedSource a x)
  (((innerSL ℂ (v p.1)).comp
     (ContinuousLinearMap.apply ℂ UnitTorusL2 (v p.2))).restrictScalars ℝ).comp
    ((h₀).jointRate (π₀) l z)

theorem heat_line_response (a : Contact (ℕ → Ω) β) (l : ℕ) (z : ℕ → Ω)
    (p : Ends) (hk : k ≤ endIndex) (X : TangentV) :
    d.heatLine a l z p ((d.motion hk X).perturb.average volume z) =
      let v := fun x => a.G z (Shot.markedSource a x)
      ⟪v p.1,(d.motion hk X).response l z (v p.2)⟫_ℂ := rfl

theorem heat_recent (a : Contact (ℕ → Ω) β) (l : ℕ) (p : Ends)
    (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) :
    ∀ᵐ z ∂ν₀,
      ‖Shot.changeJet a 0 (d.changeResponse X (hi.trans hk) hk l) p z‖ = scaling w A (r₀) X *
        ‖∫ t, ∑ e ∈ d.batch hk i,
          d.heatLine a l z p ((d.motion hk X).perturb.term t e z)‖ := by
  filter_upwards [d.prefix_average hi hk X,d.term_integrable hk X] with z hz ht
  let T := d.heatLine a l z p
  let F := (d.motion hk X).perturb
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e he => ht e (Finset.mem_filter.mp he).1)
  have he : T ((d.motion hk X).perturb.average volume z -
      (d.motion (hi.trans hk) X).perturb.average volume z) =
      ∫ t, ∑ e ∈ d.batch hk i, T (F.term t e z) := by
    rw [hz,← T.integral_comp_comm hu]
    simp only [map_sum]
  change _ = _ * ‖∫ t, ∑ e ∈ d.batch hk i, T (F.term t e z)‖
  rw [←he,map_sub,norm_sub_rev]
  unfold T
  simp only [d.heat_line_response,Shot.changeJet,Pi.zero_apply,sub_zero,
    changeResponse,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Shot.factor_pos A (r₀) w.2.1.2.1 X)]
  rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
