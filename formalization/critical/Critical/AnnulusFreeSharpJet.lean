import Critical.AnnulusFrozenRetention
import Critical.AnnulusEvenExcess
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFreeSharpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem jet_capped_high (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ X : TangentV, ∀ l ≤ s.grid.k, Even.Capped ν₀ 256 (fun z =>
        d.room.self_of_nhds.tangentJet l z (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X))
        (Real.exp ((historyExponent m+10)*A)*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖) := by
  have hh := amplification_nonneg m
  filter_upwards [Room.weight_high (by decide : 0 < 256) W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop basisCharge)] with A he hC
  intro s w N θ M d hl hg X l hℓ
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  let a := d.room.self_of_nhds
  have ha := he a d.room hl
  have h₁ : ∀ᵐ z ∂ν₀, ‖a.tangentJet l z v‖ ≤
      basisCharge * (1+amplification m)^s.grid.k * ‖v‖ * ‖a.firstWeight z‖ := by
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (a.firstWeight_nn z)]
    exact a.capped_tangent hℓ hg hM z v
  have hc := basisCharge_nn
  refine (ha.capped.weighted (by positivity) h₁).mono ?_
  have h₂ : (1+amplification m)^s.grid.k ≤ Real.exp (q.setup.loss.K*A*amplification m) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) s.grid.k).trans ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right s.grid.count hh
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hC h₂ (by positivity) (Real.exp_pos _).le) (norm_nonneg v)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm _ ‖v‖,←Real.exp_add,←Real.exp_add]
  unfold v historyExponent
  ring_nf

theorem current_256 (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) {D E : ℝ}
    (ht : Even.Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) D)
    (hu : Even.Capped ν₀ 256 (d.U hk X (level s N θ j)) E) :
    Even.Capped ν₀ 256 (d.current hj hk X)
      ((4/β^2 / (d.site hj).S)*(kineticCost s*‖forward (r₀) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := s.scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hp := (d.site hj).positive
  refine (ht.sub hu (by decide)).affine (by decide)
    (mul_nonneg (kineticCost_nn s) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  rw [d.current_eq hj hk X z]
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p.bound (restore W z)) v.2.1 (d.force hj hk X z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)) le_rfl) (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem forward_256 (hj : j ≤ endIndex) (X : TangentV) {D : ℝ}
    (ht : Even.Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) D) :
    Even.Capped ν₀ 256 (fun z => (s.scheduled d.fit d.small hj).forwardMap (h₀) (r₀) z X)
      ((4/β^2 / (d.site hj).S)*(kineticCost s*‖forward (r₀) w.2.1.2.1 X‖+D)) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := s.scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hp := (d.site hj).positive
  refine ht.affine (by decide)
    (mul_nonneg (kineticCost_nn s) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p.bound (restore W z)) v.2.1 ((h₀).tangentJet (level s N θ j) z v)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)) le_rfl) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
