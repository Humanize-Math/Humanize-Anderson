import Critical.TangentThermalRejected

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalBasisFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (hu : a.S ≤ 1)

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

open Critical.Shield.Alarm

include hu in
theorem marked_vector (hδ : 0 < δ)
    (ht : a.S⁻¹ ≤ Real.exp r^6)
    (hb : 128*64*exists_physicalHeatVector_norm_le_inverse.choose/δ ≤ Real.exp r)
    (z : Z) (x : UnitTorus) :
    ‖a.G z (markedSource a x)‖ ≤ Real.exp r^7 := by
  let t := a.S/2/32
  have hs := a.positive
  have hp : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; linarith
  let K := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ K := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  have hh : ‖physicalHeatVector (L:=1) hp x‖ ≤ K*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hp hr x
  have h₀ : a.S * ‖markedSource a x‖ ≤ 128*(K*t⁻¹) := by
    have hg := ((hat a.a a.positive hu).le_of_opNorm_le
      (hat_norm a.a a.positive hu) (physicalHeatVector hp x)).trans
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [hat_source a hu x,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le] at hg
    exact hg
  refine ((a.G z).le_of_opNorm_le (a.solve z).choose_spec.2 _).trans ?_
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right h₀ hδ.le).trans ?_
  calc
    _ = 128*64*K/δ * a.S⁻¹ := by unfold t; field_simp; ring
    _ ≤ Real.exp r*Real.exp r^6 :=
      mul_le_mul hb ht (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

end Critical.Shield.Method.Vary.Gauge.Shot
