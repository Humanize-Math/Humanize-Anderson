import Critical.TransitFrozenSensor
import Mathlib.Topology.Instances.RealVectorSpace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenLinearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

/-- With the decision reference fixed the physical insertion acts linearly
on every Rayleigh test, jointly over the full finite list of probes. -/
def frozenLinear (hj : j < s.grid.k) (hp : RateProbes s K)
    (z : ℕ → Ω) (x : UnitTorus) : Op →L[ℝ] (Fin (m.probes (Real.sqrt τ)).m → ℝ) := by
  let F (V : Op) := h.frozenVectorRate j z 0 V x
  have hh (D U : Op) : F (D+U) = F D + F U := by
    funext a
    exact h.frozen_slope_add hj z 0 D U _ ((m.probes (Real.sqrt τ)).p a x)
  let L : Op →+ (Fin (m.probes (Real.sqrt τ)).m → ℝ) :=
    { toFun := F
      map_zero' := by
        have hz := hh 0 0
        rw [add_zero] at hz
        exact (add_left_cancel ((add_zero _).trans hz)).symm
      map_add' := hh }
  apply L.toRealLinearMap
  apply (AddMonoidHomClass.lipschitz_of_bound L (Board.sensorCost q K * τ) _).continuous
  intro U
  exact h.frozen_kinetic_sensor hj z (v:=0) (D:=U) (η:=‖U‖) hp
    (by simp [Trajectory.Body.kinetic]) le_rfl x

@[simp] theorem frozenLinear_apply (hj : j < s.grid.k) (hp : RateProbes s K)
    (z : ℕ → Ω) (x : UnitTorus) (V : Op) :
    h.frozenLinear hj hp z x V = h.frozenVectorRate j z 0 V x := rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
