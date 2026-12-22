import Critical.ShortProbeProfile
import Critical.JointOffRough

/-! Conversion from exponential decay of actual kernel readings to the
fixed polynomial weight and the exterior norm. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
variable {A b c C : ℝ} {N : ℝ} {V : UnitTorusOperator}

def factor (c : ℝ) := 36*loss (c/4)^2
theorem factor_nonneg (c : ℝ) : 0 ≤ factor c := by unfold factor; positivity

include hw
theorem weight_bound (hc : 0 < c) (x : UnitTorus) :
    edge c w x 0 ≤ factor c * (weight₁₀ w x * envelope w (c/2) x) := by
  let d := dist x 0/w
  have hd : 0 ≤ d := by unfold d; positivity
  have h₀ : (edge (c/4) w x 0)^2*edge (c/2) w x 0 = edge c w x 0 := by
    unfold Source.edge
    rw [sq,← Real.exp_add,← Real.exp_add]
    ring_nf
  have h₁ : edge (c/4) w x 0 ≤ loss (c/4)*decay w 10 0 x := by
    refine (edge_polynomial (by positivity) hw x 0).trans ?_
    apply mul_le_mul_of_nonneg_left _ (loss_nonneg _)
    change ((1+d)^16)⁻¹ ≤ 1/(1+d)^10
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity : 0 < (1+d)^10)
      (pow_le_pow_right₀ (le_add_of_nonneg_right hd) (by decide : 10 ≤ 16))
  rw [← h₀]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le h₁ 2) (Real.exp_pos _).le).trans_eq ?_
  unfold factor envelope weight₁₀
  rw [neg_mul]
  ring

theorem pointwise (hN : 1 ≤ N) (hc : 0 < c) (hC : 0 ≤ C)
    (h : Middle hw z V N (C*cost N) c) :
    Pointwise hw z V (middleBall N w) N (32*C*loss c) := by
  intro x _ y hy
  have he : cost N ≤ N^(-2/5:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have ht : edge c w x y ≤ loss c*decay w 16 x y := by
    refine (edge_polynomial hc hw x y).trans_eq ?_
    simp only [decay,dist_comm y x,one_div,physicalNonlinearWeight]
  have hh := (h x y hy).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he hC) ht (Real.exp_pos _).le (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < w^4)
  refine hh.trans_eq ?_
  unfold comparison
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {D ξ a : ℝ} {r : Record.Band φ W N D ξ a}
  (y : ShortAt r w) (h₁ : w ≤ 1) {ω : Ω × ℝ}

local notation "d₀" => y.random hw h₁ z

theorem input_bound (hc : 0 < c) (hC : 0 ≤ C)
    (h : Input hw h₁ z ((d₀).V ω) C c) (x : UnitTorus) :
    w^2*‖y.inputValue hw h₁ z ω x‖ ≤ C*factor c*(weight₁₀ w x*envelope w (c/2) x) := by
  rw [mul_assoc]
  exact (h x).trans (mul_le_mul_of_nonneg_left (weight_bound hw hc x) hC)

theorem scalar (hc : 0 < c) (hC : 0 ≤ C)
    (h : Input hw h₁ z ((d₀).V ω) C c) (x : UnitTorus) :
    y.scalarSample hw h₁ z (ω,x) ≤ C*factor c/r.p.g := by
  have hx := weight_pos hw x
  have hg := r.p.g_positive
  have he : envelope w (c/2) x ≤ weight₁₀ w x :=
    mul_le_of_le_one_right hx.le (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
  have ht := input_bound hw z y h₁ hc hC h x
  have ha := Real.sqrt_le_iff.mpr ⟨sq_nonneg w,mass_small hw⟩
  have hf := factor_nonneg c
  have hh := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (ht.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hx.le) (by positivity)))
  unfold scalarSample liftedInput
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  change Real.sqrt _ * (‖y.inputValue hw h₁ z ω x‖ / weight₁₀ w x) / (weight₁₀ w x*r.p.g) ≤ _
  rw [← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) hg]
  exact (mul_le_mul_of_nonneg_right hh hg.le).trans_eq (by ring)

theorem test_size (hc : 0 < c) (hC : 0 ≤ C)
    (h : Input hw h₁ z ((d₀).V ω) C c) :
    y.TestSize hw h₁ z ω (C*factor c) (c/2) := by
  have hf := factor_nonneg c
  have hi := (priced_mem hw (c/2) (quarter w z ((d₀).V ω (d₀).ψ))).integrable_norm_pow
    (p := 2) (by decide)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine (integral_mono_ae hi ((weight_int hw).const_mul ((C*factor c/w^2)^2)) ?_).trans ?_
  · filter_upwards [y.input_ae hw h₁ z ω] with x hx
    have hh := input_bound hw z y h₁ hc hC h x
    have ht := envelope_pos hw (c/2) x
    have hp := weight_pos hw x
    rw [← mul_pow,priced,hx,Real.norm_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    rw [← div_eq_inv_mul,div_mul_eq_mul_div,div_le_div_iff₀ ht (by positivity)]
    linarith only [hh]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mass_small hw) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,div_mul_cancel₀ _ (by positivity)]

end Probe
end Critical.ShortTest.ShortAt
