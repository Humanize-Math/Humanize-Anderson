import Critical.ModulationSteps

/-! No differentiation of an unbounded inverse. A ninth power of
the common bound on the rescaled operators suffices for both brackets. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modInverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modInverseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

variable {R K U : Op} {p t : ℝ}

theorem resolvent (h₁ : (1-K*U)*R = K) (h₂ : R*(1-U*K) = K)
    (hp : 1 ≤ p) (ht : 0 < t) (hr : 0 ≤ r)
    (hk : SmoothAt M K r (p*t)) (hu : SmoothAt M U r (p/t)) (hR : ‖R‖ ≤ p*t) :
    SmoothAt M R r (400*p^9*t) := by
  have hp₀ := zero_lt_one.trans_le hp
  have h₃ : p ≤ p^3 := le_self_pow₀ hp (by decide)
  have h₄ : p ≤ p^7 := le_self_pow₀ hp (by decide)
  have h₅ : p^3 ≤ p^7 := pow_le_pow_right₀ hp (by decide)
  have h₆ : p^5 ≤ p^9 := pow_le_pow_right₀ hp (by decide)
  have h₇ : p ≤ p^9 := le_self_pow₀ hp (by decide)
  have hx : p*t*(p/t) = p^2 := by field_simp; ring
  have hw : ‖(1:Op)+R*U‖ ≤ 2*p^2 := by
    refine (op_sum (show ‖(1:Op)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
      (op_product hR hu.zero)).trans ?_
    rw [hx]
    linarith only [one_le_pow₀ hp (n := 2)]
  have hv := hk.mul hu hr
  rw [hx] at hv
  have hd : ‖bracket M R‖ ≤ r*(10*p^5*t) := by
    rw [step_one M h₁ (inverse_left h₂)]
    refine (op_product hw (op_sum hk.one (op_product hv.one hR))).trans ?_
    linarith only [mul_nonneg (show 0 ≤ 2*p^2*r*t by positivity) (sub_nonneg.mpr h₃)]
  constructor
  · exact hR.trans (mul_le_mul_of_nonneg_right
      (h₇.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) ht.le)
  · exact hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) h₆ (by positivity) (by norm_num)) ht.le) hr)
  rw [step_double M h₁ (inverse_left h₂)]
  have hz := op_product hv.one hd
  refine (op_product hw (op_sum (op_sum hk.two (op_product hv.two hR)) (op_sum hz hz))).trans ?_
  have h : 0 ≤ 2*p^2*r^2*t := by positivity
  linarith only [mul_nonneg h (sub_nonneg.mpr h₄),mul_nonneg h (sub_nonneg.mpr h₅),
    show 0 ≤ p^9*r^2*t by positivity]

end Critical.Trajectory.FirstContact.Outer.Modulation
