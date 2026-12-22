import Critical.MeterSandwich
import Critical.TangentStartPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartGraphFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartGraphTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)






variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation


variable {F : Ω → Op} {x x' : UnitTorus}

open Shield.Method.Vary Shield.Method.Vary.Gauge.Shot Trajectory.Body

theorem Regular.graph (h : Regular y C) (v : Trajectory.Body) (x : UnitTorus) (z : Ω) :
    y.S*‖kineticJet v (lift y z (Start.input y x))‖ ≤
      8*‖kinetic v‖ * (2*C + y.S*‖y.b.V z (resolved y x z)‖) := by
  let u := lift y z (Start.input y x)
  let L := y.a.L y.s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖y.b.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (y.b.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,y.b.ref.near u]
  have he : y.b.ref.D u = Start.input y x - (y.b.V z (resolved y x z) + L (resolved y x z)) := by
    have he : y.T z u = Start.input y x := (y.inverse z).apply_inverse _
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hs := y.positive
  have hr : ‖L‖ ≤ y.S⁻¹ := by
    unfold L RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hL : y.S*‖L (resolved y x z)‖ ≤ C := by
    calc
      _ ≤ y.S*(y.S⁻¹*‖resolved y x z‖) :=
        mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) hs.le
      _ ≤ _ := by rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul];exact h.actual x z
  have hD : y.S*‖y.b.ref.D u‖ ≤ 2*C+y.S*‖y.b.V z (resolved y x z)‖ := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add le_rfl (norm_add_le _ _))) hs.le).trans ?_
    rw [mul_add,mul_add]
    linarith only [h.input x,hL]
  refine (mul_le_mul_of_nonneg_left ((kineticJet_bound v u).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) hs.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hD
    (by positivity : 0 ≤ 8*‖kinetic v‖))
  ring

def graphPrice (C : ℝ) := C*(8*(2*C+responsePrice C))

theorem Trial.motion (h : Trial P E y F T C γ ℓ) (v : Trajectory.Body) (x x' : UnitTorus) :
    Major P E 128
      (fun z => y.S*‖⟪resolved y x z,kineticJet v (lift y z (Start.input y x'))⟫_ℂ‖)
      (graphPrice C*‖kinetic v‖) := by
  have hc := zero_le_one.trans h.regular.big
  have hd := (Major.fixed (by decide : 0 < 128) (by positivity : 0 ≤ 2*C)).add (h.response x')
  refine ((hd.scale (by positivity : 0 ≤ 8*‖kinetic v‖)).scale hc).mono
    (le_of_eq (by unfold graphPrice;ring)) (.of_forall fun z => ?_)
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) y.positive.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (h.regular.actual x z) (h.regular.graph v x' z)
    (mul_nonneg y.positive.le (norm_nonneg _)) hc

end Critical.Trajectory.FirstContact.Outer.Start
