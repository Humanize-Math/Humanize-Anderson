import Critical.SpatialRestartFourthPulse
import Critical.SpatialRestartFourthFit
import Critical.SpatialTotalKernelGauge
import Critical.TangentQuarticActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticJointChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}





theorem joint_chain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    JointChain ζ₀ W φ m B := by
  filter_upwards [Spatial.Deep.all_scarce W φ m 2 (by norm_num) family hh hB hc hδ hβ hT,
    uniform_closed W φ m 2 (by norm_num) family hB hT] with l hs hp
  intro J
  obtain ⟨e,he,_⟩ := hp J
  exact Spatial.Deep.soft_joint (hs J)
    (Spatial.Quartic.concentrated he family.profiles (by norm_num) hB ζ₀)

theorem joint_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    Clipping W φ (64*ζ₀.val) B ∧ JointChain ζ₀ W φ m B := by
  refine ⟨?_,joint_chain W φ m hB family hc hT hh hδ hβ⟩
  obtain ⟨T,ht⟩ := hc
  refine ⟨max T 0,fun i hi hg => (ht i (le_trans (le_max_left _ _) hi) hg).trans
    (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by dsimp only [Spatial.Deep.bump]; linarith)
    (le_trans (le_max_right _ _) hi)

end Room
end Gauge
end Critical.Shield.Method.Vary
