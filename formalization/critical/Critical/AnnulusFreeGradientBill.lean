import Critical.AnnulusFreeGradientWeight

noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

private theorem bill_compare {κ' : ℝ} (Q : C(UnitTorus,ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, Q z ≠ 0 →
      Real.exp (-κ*(dist z x/r)) ≤ c * Real.exp (-κ'*(dist z y/r))) :
    weightedEnergy κ r x Q ≤ c * weightedEnergy κ' r y Q := by
  let f : C(UnitTorus,ℝ) := ⟨fun z => Real.exp (-κ*(dist z x/r))*Q z, by fun_prop⟩
  let g : C(UnitTorus,ℝ) := ⟨fun z => Real.exp (-κ'*(dist z y/r))*Q z, by fun_prop⟩
  change Gate.energy f ≤ c*Gate.energy g
  apply le_of_sq_le_sq _ (mul_nonneg hc (Gate.energy_nn _))
  rw [mul_pow,Gate.energy_sq,Gate.energy_sq,← integral_const_mul]
  have hi : Integrable (fun z => (g z)^2) ν :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
  filter_upwards with z
  change (Real.exp _ * Q z)^2 ≤ c^2 * (Real.exp _ * Q z)^2
  by_cases hz : Q z = 0
  · simp [hz]
  rw [mul_pow,mul_pow,← mul_assoc,← mul_pow c]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (h z hz) _) (sq_nonneg _)

@[simp] theorem bill_zero (Q : C(UnitTorus,ℝ)) (r : ℝ) (x : UnitTorus) :
    weightedEnergy 0 r x Q = Gate.energy Q := by
  unfold weightedEnergy
  congr 1
  ext z
  simp

theorem bill_energy (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) (Q : C(UnitTorus,ℝ)) :
    weightedEnergy κ r x Q ≤ Gate.energy Q := by
  have he : weightedEnergy κ r x Q ≤ 1 * weightedEnergy 0 r x Q := by
    refine bill_compare Q zero_le_one fun z _ => ?_
    simpa using Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
        (div_nonneg (dist_nonneg (x:=z) (y:=x)) hr.le))
  simpa using he

theorem bill_change (hk : 0 ≤ κ) (hr : 0 < r) (x y : UnitTorus) (Q : C(UnitTorus,ℝ)) :
    weightedEnergy κ r x Q ≤ Real.exp (-κ*(dist x y/r)) * weightedEnergy (-κ) r y Q := by
  refine bill_compare Q (Real.exp_pos _).le fun z _ => ?_
  rw [← Real.exp_add,Real.exp_le_exp,neg_neg]
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hr.le) hk
  rw [add_div,mul_add] at hl
  linarith only [hl]

theorem bill_supported (hk : 0 ≤ κ) (hr : 0 < r) (x : UnitTorus) (Q : C(UnitTorus,ℝ))
    {R : ℝ} (hs : ∀ z, Q z ≠ 0 → dist z x ≤ R) :
    weightedEnergy (-κ) r x Q ≤ Real.exp (κ*(R/r)) * Gate.energy Q := by
  rw [← bill_zero Q r x]
  refine bill_compare Q (Real.exp_pos _).le fun z hz => ?_
  simp only [neg_neg,neg_zero,zero_mul,Real.exp_zero,mul_one,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hs z hz) hr.le) hk

end Critical.Shield.Spatial.Fourth
