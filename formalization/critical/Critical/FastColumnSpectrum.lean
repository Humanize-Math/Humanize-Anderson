import Critical.FastColumnTest

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnSpectrumSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnSpectrumOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

def point (F G : Ω → E₀) (k : I) (z : Ω) : ℝ :=
  (conj (⟪torusOperatorMode 1 k,F z⟫_ℂ) * ⟪torusOperatorMode 1 k,G z⟫_ℂ).re

def cycle (μ : Measure Ω) (X : Ω → ℝ) (F G : Ω → E₀) (k : I) :=
  cov μ X (point F G k)

omit [MeasurableSpace Ω] in
theorem point_eq (F G : Ω → E₀) (k : I) (z : Ω) :
    point F G k z = quadratic (tone k) (F z) (G z) := by
  rw [point,quadratic,tone,ContinuousLinearMap.smulRight_apply,innerSL_apply,
    inner_smul_right,inner_conj_symm,mul_comm]

namespace FiniteColumn
variable (f : FiniteColumn F) (g : FiniteColumn G)
include f g

theorem point_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hw : Summable w) :
    HasSum (fun k => w k * ∫ z, point F G k z ∂μ)
      (∫ z, quadratic (harmonics w) (F z) (G z) ∂μ) := by
  simpa only [one_mul,point_eq] using
    f.inspect_sum g hw (memLp_const (μ := μ) (p := 2) (1:ℝ))

theorem cycle_sum (hw : Summable w) (hx : MemLp X 2 μ) :
    HasSum (fun k => w k * cycle μ X F G k)
      (cov μ X (fun z => quadratic (harmonics w) (F z) (G z))) := by
  unfold cov
  refine ((f.inspect_sum g hw hx).sub
    ((f.point_sum g μ hw).mul_left (∫ z, X z ∂μ))).congr_fun fun k => ?_
  simp only [cycle,cov,point_eq,mul_sub,mul_left_comm (w k) (∫ z, X z ∂μ)]

end FiniteColumn

theorem finite_test {α : Type*} {f : α → ℝ} {a b : ℝ} (h : HasSum f a)
    (hb : ∀ J : Finset α, |∑ k ∈ J, f k| ≤ b) : |a| ≤ b :=
  le_of_tendsto h.abs (Eventually.of_forall hb)

namespace Secure
variable (h : Secure d t a M)

def column (k : I) : FiniteColumn (vector d t a k) :=
  let e := Envelope.const (Ω := Ω) (torusOperatorMode 1 k)
  let m := Envelope.fixed (Ω := Ω) (f := fun _ => refSum t a k) continuousOn_const
  FiniteColumn.freeze (Envelope.vecSub ((h.frozen.act e).weight m) e)
    (left_mem_Icc.mpr zero_le_one)

include h in
theorem jet_series (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Coordinates.Kinetic) :
    HasSum (fun k => slopeAt t a L k *
      cycle μ (ordinary d t a 0) (vector d t a 0) (vector d t a 0) k)
      (cov μ (ordinary d t a 0) (jetEnergy d t a L)) :=
  (h.column 0).cycle_sum (h.column 0) (slopeAt_sum h.positive h.small L) (h.ordinary_mem 0)

include h in
theorem jet_reduction (hh : ∀ J : Finset I,
      (∑ k ∈ J, 16*‖L‖*cap t k *
        |cycle μ (ordinary d t a 0) (vector d t a 0) (vector d t a 0) k|) ≤ A) :
    |2*cov μ (ordinary d t a 0) (jetEnergy d t a L)| ≤ A := by
  refine finite_test ((h.jet_series μ L).mul_left 2) fun J => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (hh J))
  intro k _
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith only [slopeAt_bound h.positive h.small L k]

end Secure
end Critical.LinearFlow.Meter

