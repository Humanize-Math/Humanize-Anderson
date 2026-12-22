import Critical.AnnulusFreeMoveSlope
import Critical.AnnulusFreeUpdateMove
import Critical.TransitFrozenSensor
import Critical.AnnulusFrozenVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance responseMoveRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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

local notation "Op" => UnitTorusOperator
variable {x : UnitTorus} {z z' : ℕ → Ω}

open Shot
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

variable {h : s.Room w}

theorem MovedTape.change_rate (hu : h.MovedTape x z z') (hm : MovingProbes m)
    (hj : j < s.grid.k) (hs : Transports x (h.frozenLayer j z) (h.frozenLayer j z'))
    (v : Input) {D E : Op}
    (hd : ∀ f, E (torusTranslationIsometry x f) = torusTranslationIsometry x (D f))
    (y : UnitTorus) : h.frozenRate j z' v E y = h.frozenRate j z v D (y-x) := by
  let t := s.grid.t (j+1)
  have ht : 0 < t := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := (hd₀)
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hv (u : UnitTorus) : h.frozenVector j z' (u+x) = h.frozenVector j z u := by
    funext i
    unfold frozenVector
    rw [hm _ hr, hs.reading _ ht]
  have ho (u : UnitTorus) : h.frozenOutput j z' (u+x) = h.frozenOutput j z u := by
    have hw (R : ℝ) :
        (m.probes r).run (h.frozenStage j) (decisionMatrix) t R (restore W z') (u+x) =
          (m.probes r).run (h.frozenStage j) (decisionMatrix) t R (restore W z) u := by
      unfold Probes.run
      apply congrArg score
      funext i
      unfold frozenLayer at hs
      rw [hm _ hr,hs.reading _ ht]
    unfold frozenOutput frozenNode
    simp only [Method.rawTest,Probes.choice]
    exact congrArg₂ (decision m.H (δ₀)) (hw _) (hs.rayleigh _ ht _ u)
  have he : Transports x (Frozen.Reference.insertion v D) (Frozen.Reference.insertion v E) := by
    intro f
    have he' : kineticJet v.2.1 (relocate x f) =
        torusTranslationIsometry x (kineticJet v.2.1 f) := by
      apply (torusOperatorFourierBasis 1).repr.injective
      ext k
      rw [kineticJet_repr,Stay.repr_shift,kineticJet_repr,relocate_coe,Stay.repr_shift]
      ring
    simp only [Frozen.Reference.insertion,LinearMap.add_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,Submodule.subtype_apply,he',relocate_coe,hd,map_add]
  have hk := formPrice_nonneg ht hc (div_nonneg q.setup.bound s.startTime_pos.le) v E
  have hq := Frozen.Reference.relative h hj z' h.frozen_above v E
  have hc' (u : UnitTorus) :
      h.frozenVectorRate j z' v E (u+x) = h.frozenVectorRate j z v D u := by
    funext i
    unfold frozenVectorRate
    rw [hm _ hr]
    exact hs.variation he ht hc (h.frozen_sensor hj (restore W z)) (h.frozen_sensor hj
      (restore W z')) hk hq _ _ _
  have hor (u : UnitTorus) : h.frozenOutputRate j z' v E (u+x) = h.frozenOutputRate j z v D u := by
    unfold frozenOutputRate
    rw [hv,hc']
  have hi : m.input W s.grid ⌊A⌋₊ j (restore W z') y =
      m.input W s.grid ⌊A⌋₊ j (restore W z) (y-x) := by
    rw [← m.jitter_data W φ h.data.i s.grid j le_rfl,← m.jitter_data W φ h.data.i s.grid j le_rfl]
    have hn := hu j
    unfold deck at hn
    rw [hn]
    rfl
  simp only [frozenRate,activateRate,ContinuousMap.coe_mk,hi,spread_move hr m.d ho y,
    spread_move hr m.d hor y]

theorem MovedTape.velocity_move (hu : h.MovedTape x z z') (hm : MovingProbes m)
    (hs : ∀ i < j, Transports x (h.frozenLayer i z) (h.frozenLayer i z')) (hj : j ≤ s.grid.k)
    (v : Input) {D E : Op}
    (hd : ∀ f, E (torusTranslationIsometry x f) = torusTranslationIsometry x (D f))
    (f : UnitTorusL2) :
    h.frozenVelocity v z' E j (torusTranslationIsometry x f) =
      torusTranslationIsometry x (h.frozenVelocity v z D j f) := by
  induction j generalizing f with
  | zero => exact hd f
  | succ j ih =>
    rw [frozenVelocity,frozenVelocity]
    have hi := ih (fun i hi => hs i (by omega)) (by omega)
    simp only [ContinuousLinearMap.add_apply,map_add,hi,
      h.update_move (hu.change_rate hm hj (hs j (by omega)) v hi) j f]

end Room
end Gauge
end Critical.Shield.Method.Vary
