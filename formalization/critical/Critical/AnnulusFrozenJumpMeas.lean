import Critical.AnnulusFrozenPatch
import Critical.TransitFrozenStrong
import Critical.AnnulusFrozenMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenJumpMeasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)


theorem frozen_force_meas (hk : k ≤ endIndex) (X : TangentV) (hl : l ≤ level s N θ k) :
    AEStronglyMeasurable (d.frozenForce hk X l) (d.frozenPointLaw k) := by
  have ht := hl.trans (s.scheduled d.fit d.small hk).bound
  have hb := (h₀).frozenJet_meas d.room ht (passing w A (r₀) X)
  have he := (d.motion hk X).frozen_strong ht
  exact ((hb.add he).mono_measure (Measure.restrict_mono
    ((h₀).frozen_later hl) le_rfl)).const_smul (-(scaling w A (r₀) X))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem measuring (a : Contact (ℕ → Ω) β) (x : PT)
    {μ : Measure (ℕ → Ω)} {T : (ℕ → Ω) → Op} (ht : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun z => Reading.jump a z (T z) x) μ := by
  let F (p : Op × UnitTorusL2 × UnitTorusL2) :=
    ((a.S^3 / a.base^2:ℝ):ℂ) * ⟪p.2.1,p.1 p.2.2⟫_ℂ
  have hf : Continuous F := by unfold F; fun_prop
  have hm (x : UnitTorus) : Measurable (fun z => a.G z (Reading.pulse a x)) :=
    a.measurable.apply_continuousLinearMap _
  haveI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have he := hf.comp_aestronglyMeasurable (ht.prodMk
    ((hm x.1).prodMk (hm x.2)).aestronglyMeasurable)
  simp only [F,Function.comp_def,Reading.jump] at he ⊢
  with_reducible exact he

theorem frozen_jump_meas (hj : j < endIndex) (hr : Regime C N θ) (X : TangentV) (x : PT) :
    AEStronglyMeasurable (d.frozenJump hj X x) (d.frozenPointLaw (j+1)) :=
  measuring (d.frozenSite (j:=j+1) hj) x
    ((d.frozen_force_meas (k:=j+1) hj X le_rfl).sub
      (d.frozen_force_meas (k:=j+1) hj X (d.level_le hj (Nat.le_succ j) hr)))
end Board
end Gauge
end Critical.Shield.Method.Vary
