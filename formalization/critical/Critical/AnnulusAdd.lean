import Critical.AnnulusMoveStep
import Critical.TransitEndForm
import Critical.MeterSensorForms

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularAddFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ


include hj in
theorem slope_add (v : Input) (D U : Operator) (S : Set UnitTorus) (p : UnitTorusL2) :
    h.slope j z v (D+U) S p = h.slope j z v D S p + h.slope j z 0 U S p := by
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
  have hh : F v (D+U) = fun n => F v D n + F 0 U n := by
    funext n
    have he (f : UnitTorusDomain) : Screen.form (kineticJet 0) f = 0 := by
      simp only [sensor_zero]
    simp only [F,show (0:Input).2.1 = 0 from rfl,he,Local.quad,ContinuousLinearMap.add_apply,inner_add_left,Complex.add_re]
    ring
  have he := tendsto_nhds_unique (hs v (D+U))
    (((hs v D).add (hs 0 U)).congr (fun n => (congrFun hh n).symm))
  unfold slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hd hg)),sensor_split]
  exact (congrArg (· / τ) he).trans (add_div _ _ _)

include hj in
theorem outputRate_add (v : Input) (D U : Operator) (x : UnitTorus) :
    h.outputRate j z v (D+U) x = h.outputRate j z v D x + h.outputRate j z 0 U x := by
  have he : h.vectorRate j z v (D+U) x = h.vectorRate j z v D x + h.vectorRate j z 0 U x :=
    funext fun _ => h.slope_add hj z v D U _ _
  rw [outputRate,outputRate,outputRate,he,map_add,map_add]

def IntegrableOutput (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : Operator) : Prop :=
  Integrable (fun y => h.outputRate j z v D y • m.d.sectionAt
    (Real.sqrt_pos.mpr (s.grid.pos (j+1))) y) volume

include hj in
theorem maskRate_add (v : Input) (D U : Operator)
    (hv : h.IntegrableOutput j z v D) (hu : h.IntegrableOutput j z 0 U) :
    h.maskRate j z v (D+U) - h.maskRate j z v D = h.maskRate j z 0 U := by
  let r := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have he : m.d.spread r (h.outputRate j z v (D+U)) =
      m.d.spread r (h.outputRate j z v D) + m.d.spread r (h.outputRate j z 0 U) := by
    unfold Density.spread
    simp only [h.outputRate_add hj z v D U,add_smul]
    exact integral_add hv hu
  rw [sub_eq_iff_eq_add',maskRate,maskRate,maskRate]
  rw [he]
  ext x
  simp only [activateRate,ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add]

end Room
end Gauge
end Critical.Shield.Method.Vary
