import Critical.TransitFrozenIntegral
import Critical.AnnulusFrozenJoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenVectorJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 205000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "r₀" => Real.sqrt τ

private theorem graph_insert_joint (v : Input) (D : Op) :
    Continuous (fun f => insertion v D (Graph.ofSource f)) := by
  let L := (kineticJet v.2.1).comp Graph.ofSource
  have hh (f : UnitTorusL2) : ‖L f‖ ≤ 4*‖kinetic v.2.1‖*‖f‖ := by
    have hu : torusFreeGenerator 1 (Graph.ofSource f) = f := by
      simpa only [bareDomainOperator,Complex.ofReal_one,sub_self,zero_smul,add_zero]
        using Graph.bare_ofSource f
    exact (kineticJet_bound v.2.1 _).trans_eq (by rw [hu])
  have hg : Continuous (fun f => (Graph.ofSource f : UnitTorusL2)) :=
    (bareGreen 1 zero_lt_one).continuous
  exact (L.mkContinuous _ hh).continuous.add (D.continuous.comp hg)


theorem frozen_vector_joint (hj : j < s.grid.k) (v : Input) {D : (ℕ → Ω) → Op}
    (hm : StronglyMeasurable D) :
    Measurable fun p : (ℕ → Ω) × UnitTorus => h.frozenVectorRate j p.1 v (D p.1) p.2 := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Local.joint_derivative (h.frozenStage j) (restore_measurable W)
    (D := fun z => insertion v (D z)) (m.C*(⌊A⌋₊:ℝ)*(r₀)) _
    (s.grid.pos (j+1)) (hd₀) (fun z => h.frozen_sensor hj (restore W z))
    (fun z => Frozen.Reference.relative h hj z h.frozen_above v (D z))
    (fun z => formPrice_nonneg (s.grid.pos (j+1)) (hd₀)
      (div_nonneg q.setup.bound s.startTime_pos.le) v (D z))
    (fun z => graph_insert_joint v (D z)) ?_ ((m.probes (r₀)).measurable i)
  intro f
  have hp : Continuous (fun p : Op => Screen.form (insertion v p) f) :=
    Complex.continuous_re.comp
      ((continuous_const.add (continuous_id.clm_apply continuous_const)).inner continuous_const)
  exact (hp.comp_stronglyMeasurable hm).measurable

end Room
end Gauge
end Critical.Shield.Method.Vary

