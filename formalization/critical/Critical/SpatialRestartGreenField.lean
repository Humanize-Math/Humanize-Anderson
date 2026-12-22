import Critical.SpatialRestartGreenMinuscule

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

variable {A : ℝ} 

theorem modest (ha : 2 ≤ A) (hf : 1/β ≤ Real.exp A)
    (hs : b.S ≤ 1) (hv : ∀ z, ‖b.b.V z‖ ≤ Real.exp (8*A)) (z : Y) :
    1+b.S*‖b.field z‖ ≤ Real.exp (20*A) := by
  let V := Real.exp (8*A)
  have he : 0 ≤ V := (Real.exp_pos _).le
  have hh : b.S/β ≤ Real.exp A := (div_le_div_of_nonneg_right hs b.pos.le).trans hf
  have hp := b.positive
  have hβ := b.pos
  have hu : ‖b.field z‖ ≤ V+V*(b.S/β)*V := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    exact fun f => b.field_bound he hv f z
  have ht : b.S*‖b.field z‖ ≤ V+V*Real.exp A*V := (mul_le_mul hs hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans
    (by rw [one_mul]; exact add_le_add (le_refl V) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh he) he))
  have h₁ : 1 ≤ Real.exp (17*A) := Real.one_le_exp_iff.mpr (by linarith only [ha])
  have h₂ : V ≤ Real.exp (17*A) := Real.exp_le_exp.mpr (by linarith only [ha])
  have h₃ : V*Real.exp A*V = Real.exp (17*A) := by
    unfold V
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  rw [h₃] at ht
  have h₄ : 3 ≤ Real.exp (3*A) := by linarith only [ha,Real.add_one_le_exp (3*A)]
  calc
    _ ≤ 3*Real.exp (17*A) := by linarith only [h₁,h₂,ht]
    _ ≤ Real.exp (3*A)*Real.exp (17*A) := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf

theorem small_of_insert {z : Y} {x : UnitTorus} {N c θ γ : ℝ}
    (hL : 1 ≤ L) (hl : b.S ≤ a.S) (hs : b.S ≤ 1)
    (hn : 1 ≤ N) (ha : N ≤ A) (hc : 0 ≤ c)
    (hv : 1+b.S*‖b.field z‖ ≤ Real.exp (20*A))
    (hT : ‖a.b.V z-b.b.V z‖ ≤ 2*Real.exp (8*A))
    (ht : pressure b z x θ κ ≤ N^(-1/3:ℝ))
    (hd : 0 ≤ D) (hw : 2*Real.exp (8*A)*D*Real.exp (-(γ*(A/2)^2)) ≤ allowance c A)
    (hi : ‖Reading.inserted a b z x‖ ≤
      a.base*(‖a.b.V z-b.b.V z‖*(D/a.S*Real.exp (-(γ*(A/2)^2))))) :
    Small a b z x θ κ L (N^(-1/3:ℝ)) (allowance c A) := by
  have h₂ := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hT hd) (Real.exp_pos _).le).trans hw
  have hb := b.positive
  have h₀ := a.base_pos
  have hr := hi.trans (tiny_return (norm_nonneg _) h₀.le hL hb
    ((show b.S^2 ≤ b.S by rw [sq]; exact mul_le_of_le_one_left hb.le hs).trans hl) hd h₂ (Real.exp_pos _).le)
  refine ⟨ht,hr,?_⟩
  have hp := zero_le_one.trans hL
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  rw [mul_left_comm,mul_comm (L*_/ _)]
  exact mul_le_mul_of_nonneg_right (allowance_field hc hn ha hv) (by positivity)

end Critical.Shield.Method.Vary.Gauge.Board.Green
