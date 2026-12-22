import Critical.TransitFrozenIntegral
import Critical.TransitFrozenOptions
import Critical.AnnulusFrozenVelocity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenCouplingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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
open scoped ContinuousMap
variable (h : s.Room w)
local notation "Op" => UnitTorusOperator

theorem frozen_response_add (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D U : Op)
    (x : UnitTorus) :
    h.frozenOutputRate j z v (D+U) x =
      h.frozenOutputRate j z v D x + h.frozenOutputRate j z 0 U x := by
  have he : h.frozenVectorRate j z v (D+U) x =
      h.frozenVectorRate j z v D x + h.frozenVectorRate j z 0 U x :=
    funext fun _ => h.frozen_slope_add hj z v D U _ _
  rw [frozenOutputRate,frozenOutputRate,frozenOutputRate,he,map_add,map_add]

theorem frozen_mask_add (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D U : Op) :
    h.frozenRate j z v (D+U) = h.frozenRate j z v D + h.frozenRate j z 0 U := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread r (h.frozenOutputRate j z v (D+U)) =
      m.d.spread r (h.frozenOutputRate j z v D) + m.d.spread r (h.frozenOutputRate j z 0 U) := by
    unfold Density.spread
    simp only [h.frozen_response_add hj z v D U,add_smul]
    exact integral_add (h.frozen_integrable hj z v D) (h.frozen_integrable hj z 0 U)
  rw [frozenRate,frozenRate,frozenRate,he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add]

theorem frozen_jet_follows (z : ℕ → Ω) (v : Input) (i j : ℕ) :
    h.FrozenFollows z v (fun k => h.frozenJet v s.surface k z) i j :=
  fun l _ => h.frozenJet_step v s.surface l z

/-- On an interval without new auxiliary directions, addition of the
transported perturbation preserves the physical tangent recursion. -/
theorem frozen_augmented (hj : j ≤ s.grid.k) (z : ℕ → Ω) (v : Input)
    {i : ℕ} (U : ℕ → Op) (hc : h.FrozenFollows z 0 U i j) :
    h.FrozenFollows z v (fun k => h.frozenJet v s.surface k z + U k) i j := by
  intro l hl
  dsimp only
  rw [h.frozenJet_step,hc l hl,h.frozen_mask_add ((Finset.mem_Ico.mp hl).2.trans_le hj),map_add]
  abel

theorem frozen_short_bound (hj : j < s.grid.k) (hp : RateProbes s K)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (z : ℕ → Ω) (v : Input)
    (U : Op) {c : ℝ} (hC : 0 ≤ c) (x : UnitTorus) :
    c * ‖h.frozenVectorRate j z v (h.frozenJet v s.surface j z + U) x‖ ≤
      Board.sensorCost q K*s.grid.t (j+1)*
      ((1+allGain m K)^j*(c*shortSize s v)*h.width z + ‖c • U‖) :=
  h.frozen_short_sensor hj hp hg z v (fun k => h.frozenJet v s.surface k z)
    rfl (h.frozen_jet_follows z v 0 j) U hC x

end Room

end Gauge
end Critical.Shield.Method.Vary
