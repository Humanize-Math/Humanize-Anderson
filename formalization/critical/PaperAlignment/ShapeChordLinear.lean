import Critical.AnnulusAdd
import Critical.PivotKinetic
import Critical.TransitFrozenIntegral
import Critical.MeterSensorPhysical

/-! Linearity of the actual mask-rate rule in the joint kinetic and
potential directions, including arbitrary signed perturbations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeChordAddFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


variable (h : s.Room w)
local instance chordFrozenMeasurableSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance chordFrozenBorelSpace : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ

include hj in
theorem slope_shift (v w' : Input) (D U : Operator) (r : ℝ)
    (S : Set UnitTorus) (p : UnitTorusL2) :
    h.slope j z (v+r • w') (D+r • U) S p =
      h.slope j z v D S p + r * h.slope j z w' U S p := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hg := h.decision_gap hj z
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let f := (Local.maximizing S p ht hd hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.layer j z) τ S p f :=
    (Local.maximizing S p ht hd hg).choose_spec
  let F (u : Input) (V : Operator) (n : ℕ) :=
    -(Screen.form (kineticJet u.2.1) (f n) + Local.quad V (f n:UnitTorusL2))
  have hs (u : Input) (V : Operator) :
      Tendsto (F u V) atTop (𝓝 (limUnder atTop (F u V))) := by
    have hc := (h.sensor_relative hj z u V).cauchy ht hd hg (formPrice_nonneg ht hd hm _ _) hf
    rw [sensor_split] at hc
    exact hc.tendsto_limUnder
  have hh : F (v+r • w') (D+r • U) = fun n => F v D n + r * F w' U n := by
    funext n
    simp only [F,show (v+r • w').2.1 = v.2.1 + r • w'.2.1 from rfl,Screen.form,kinetic_shift,
      Local.quad,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
      inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul]
    ring
  have he := tendsto_nhds_unique (hs (v+r • w') (D+r • U))
    (((hs v D).add ((hs w' U).const_mul r)).congr (fun n => (congrFun hh n).symm))
  unfold slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg)),sensor_split]
  refine (congrArg (· / τ) he).trans ?_
  rw [add_div,mul_div_assoc]

include hj in
theorem frozen_shift (v w' : Input) (D U : Operator) (r : ℝ) (x : UnitTorus) :
    h.frozenOutputRate j z (v+r • w') (D+r • U) x =
      h.frozenOutputRate j z v D x + r * h.frozenOutputRate j z w' U x := by
  have he : h.vectorRate j z (v+r • w') (D+r • U) x =
      h.vectorRate j z v D x + r • h.vectorRate j z w' U x :=
    funext fun _ => h.slope_shift hj z v w' D U r _ _
  rw [h.vectorRate_sensor hj,h.vectorRate_sensor hj,h.vectorRate_sensor hj] at he
  rw [frozenOutputRate,frozenOutputRate,frozenOutputRate,he,map_add,map_add,map_smul,map_smul]
  rfl

include hj in
theorem mask_shift (v w' : Input) (D U : Operator) (r : ℝ) :
    h.maskRate j z (v+r • w') (D+r • U) =
      h.maskRate j z v D + r • h.maskRate j z w' U := by
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread hr (h.frozenOutputRate j z (v+r • w') (D+r • U)) =
      m.d.spread hr (h.frozenOutputRate j z v D) + r • m.d.spread hr (h.frozenOutputRate j z w' U) := by
    unfold Density.spread
    simp only [h.frozen_shift hj z v w' D U r,add_smul,mul_smul]
    have hi : Integrable (fun y => r • (h.frozenOutputRate j z w' U y • m.d.sectionAt hr y)) volume :=
      (h.frozen_integrable hj z w' U).smul r
    rw [integral_add (h.frozen_integrable hj z v D) hi,
      integral_smul]
  rw [h.rate_sensor hj,h.rate_sensor hj,h.rate_sensor hj,frozenRate,frozenRate,frozenRate,he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    map_add,map_smul]

theorem velocity_shift (hk : j ≤ s.grid.k) (v w' : Input) (D U : Operator) (r : ℝ) :
    h.velocity (v+r • w') z (D+r • U) j =
      h.velocity v z D j + r • h.velocity w' z U j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [velocity,velocity,velocity,ih (Nat.le_of_succ_le hk),h.mask_shift hk,map_add,map_smul,
      smul_add,add_add_add_comm]

end Room
end Gauge
end Critical.Shield.Method.Vary
end