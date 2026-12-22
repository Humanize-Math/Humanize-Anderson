import Critical.AnnulusWindow
import Critical.SpatialFourthFeedback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthCrudeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthCrudeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
variable (h) (π : ℕ → H →L[ℝ] RealTorusL2)
open Shot
variable {U V C : ℝ}

theorem jitter_norm (z : ℕ → Ω) (d : H)
    (hc : ‖(h.channels (j+1) (Fin.last (j+1))).lift‖ ≤ U)
    (hp : ‖π (j+1)‖ ≤ 1) (hn : 1 ≤ (⌊A⌋₊:ℝ)) :
    ‖h.jitterSheet π j z d‖ ≤ jitterRate * τ * (U * ‖d‖) := by
  have ht := s.grid.pos (j+1)
  have he := (norm_nonneg (h.channels (j+1) (Fin.last (j+1))).lift).trans hc
  have hm := jitter_nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs]
  refine (h.jitter_direction (j:=j) (π:=π) (z:=z) (d:=d) x).trans ?_
  have hi : (⌊A⌋₊:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hi) hm)
    ?_ (abs_nonneg _) (mul_nonneg hm ht.le)
  let a := (h.channels (j+1) (Fin.last (j+1))).lift (π (j+1) d)
  have hx : |h.bareSpot π (j+1) d x| ≤ ‖a‖ :=
    (Real.norm_eq_abs _).ge.trans (a.val.norm_coe_le_norm x)
  exact hx.trans (((h.channels (j+1) (Fin.last (j+1))).lift.le_opNorm _).trans
    (mul_le_mul hc (((π _).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)) (norm_nonneg _) he))

def motionFactor (m : Method q.setup) (K V U : ℝ) :=
  responseGain m * Board.sensorCost q K * V + jitterRate * U

theorem motionFactor_nn (m : Method q.setup) (K : ℝ) (hv : 0 ≤ V) (hu : 0 ≤ U) :
    0 ≤ motionFactor m K V U :=
  add_nonneg (mul_nonneg (mul_nonneg (responseGain_nonneg _) (Board.sensorCost_nn _ _)) hv)
    (mul_nonneg jitter_nonneg hu)

theorem incidence_norm (hj : j < s.grid.k) (z : ℕ → Ω) (d : H)
    (hc : ‖(h.channels (j+1) (Fin.last (j+1))).lift‖ ≤ U)
    (hp : ‖π (j+1)‖ ≤ 1) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (hf : RateProbes s K) (hv : (motionBudget s:ℝ)*‖h.combined π j‖ ≤ V) :
    ‖h.incidence π j z d‖ ≤ motionFactor m K V U * τ * ‖d‖ := by
  have ht := s.grid.pos (j+1)
  have he := h.frozenNoise_bound π hj.le z
  have hd : ‖h.frozenNoise π j z d‖ ≤ V * ‖d‖ :=
    ((h.frozenNoise π j z).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      (he.trans hv) (norm_nonneg _))
  have hi := (norm_nonneg _).trans hd
  have hm := Board.sensorCost_nn q K
  have hg := responseGain_nonneg m
  have hh : ‖h.frozenRate j z 0 (h.frozenNoise π j z d)‖ ≤
      responseGain m * (Board.sensorCost q K * τ * (V * ‖d‖)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [Real.norm_eq_abs]
    exact h.frozen_local_sensor _ _ _ (by positivity) x fun y _ =>
      h.frozen_kinetic_sensor hj z hf (by simpa [Trajectory.Body.kinetic] using hi) hd y
  refine (norm_add_le _ _).trans ((add_le_add hh (h.jitter_norm π z d hc hp hn)).trans_eq ?_)
  unfold motionFactor
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
