import Critical.AnnulusEvenWeight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



open Room
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem jet_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 10 ≤ c ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ X : TangentV, d.JetCap X (Real.exp (c*A)) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  let c := allGain m K*q.setup.loss.K + 10
  have hh := allGain_nn m K
  refine ⟨c,le_add_of_nonneg_left (mul_nonneg hh q.setup.loss.pos.le),?_⟩
  filter_upwards [Method.meshes hp q.setup,Room.weight_128 W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A hp he hC
  intro s w N θ M d hl hg X l hℓ
  have hr : RateProbes s K := by
    intro i hi y j
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hp s.grid i hi y j)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  let a := d.room.self_of_nhds
  have ha := he a d.room hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+allGain m K)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.tangent_size hℓ hg hr z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+allGain m K)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*allGain m K) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  unfold v c
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
