import Critical.AnnulusFreeCrudeSandwich
import Critical.AnnulusEvenExcess
import Critical.MeterSensorRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "Atom" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator
open Even Board Tangent.Match
variable {x e : State} {r H θ : ℝ} {E F : Set (ℕ → Ω)}

/-- The probability exponent has a factor two to combine the column and
chain exceptional sets before lowering the moment from 256 to 128. -/
theorem crude_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S T : Set α} {Z : α → ℂ}
    (hm : 1 ≤ A) (hh : 0 ≤ H) (hc : 3*sandwichPrice β ≤ Real.exp A)
    (hs : μ.real S ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (ht : μ.real T ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hz : let Y := Real.exp ((historyExponent m+52)*A)*H
          Capped μ 256 Z (sandwichPrice β * (Y + (Y+Y)))) :
    Capped (μ.restrict (S ∪ T)) 128 Z H := by
  let c := frozenExponent q m.H K
  let b := historyExponent m + 52
  let Y := Real.exp (b*A)*H
  have hh' : b+1 ≤ c := by unfold b c; linarith only [frozenExponent_history m K]
  have hc' : 1 ≤ c := by unfold b at hh'; linarith only [hh',historyExponent_nonneg m]
  have hp := zero_lt_one.trans_le hm
  have hw : μ.real (S ∪ T) ≤ Real.exp (-256*(c*A)) := by
    refine (measureReal_union_le _ _).trans ((add_le_add hs ht).trans ?_)
    rw [←two_mul]
    have h₂ : 2 ≤ Real.exp (256*(c*A)) := by
      linarith only [Real.add_one_le_exp (256*(c*A)),one_le_mul_of_one_le_of_one_le hc' hm]
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    unfold c
    congr 1
    ring
  have hu : (μ.real (S ∪ T))^(1/((128:ℕ):ℝ)-1/((256:ℕ):ℝ)) ≤ Real.exp (-(c*A)) := by
    refine (Real.rpow_le_rpow measureReal_nonneg hw (by norm_num)).trans_eq ?_
    rw [←Real.exp_mul]
    congr 1
    push_cast
    ring
  have he : sandwichPrice β * (Y + (Y+Y)) ≤ Real.exp (c*A)*H := by
    calc
      _ = 3*sandwichPrice β * (Real.exp (b*A)*H) := by unfold Y; ring
      _ ≤ Real.exp A * (Real.exp (b*A)*H) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc,←Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by linarith only [mul_le_mul_of_nonneg_right hh' hp.le])) hh
  obtain ⟨f,hf,hz'⟩ := hz
  refine ⟨f, (hf.shorten (by decide : 128 ≤ 256) (by decide) (S ∪ T)).mono ?_,
    ae_mono Measure.restrict_le_self hz'⟩
  refine (mul_le_mul he hu (by positivity) (by positivity)).trans_eq ?_
  rw [mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end Gauge
end Critical.Shield.Method.Vary
