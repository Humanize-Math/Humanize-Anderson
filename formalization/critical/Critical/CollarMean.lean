import Critical.CollarOperator
import Critical.AverageLocal

/-! Average a two-sided bound while keeping the reference solutions,
the threshold and the displacement multiplier fixed. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

theorem cost_form (C x y : ℝ) :
    cost C x y = 4+4*(C+3)+(C+3)^2*(x+y) := by
  unfold cost factor
  ring

theorem mean {D X Y : ℝ → ℝ} {h H : ℝ}
    (ht : 0 < t) (hh : 0 < h) (hd : Continuous D) (hx : Continuous X) (hy : Continuous Y)
    (ax : h⁻¹*(∫ u in Set.Icc (0:ℝ) h, X u) ≤ H)
    (ay : h⁻¹*(∫ u in Set.Icc (0:ℝ) h, Y u) ≤ H)
    (he : ∀ u ∈ Set.Icc (0:ℝ) h, D u ≤ L^2*cost C (X u) (Y u)/t) :
    h⁻¹*(∫ u in Set.Ioc (0:ℝ) h, D u) ≤ L^2*cost C H H/t := by
  have xi : IntegrableOn X (Set.Icc (0:ℝ) h) := hx.continuousOn.integrableOn_Icc
  have yi : IntegrableOn Y (Set.Icc (0:ℝ) h) := hy.continuousOn.integrableOn_Icc
  have xy : IntegrableOn (fun u => X u + Y u) (Set.Icc (0:ℝ) h) := xi.add yi
  let a := 4+4*(C+3)
  let b := (C+3)^2
  have hb : 0 ≤ b := sq_nonneg _
  let M := L^2/t
  have hm : 0 ≤ M := by unfold M; positivity
  have hi : IntegrableOn (fun u => a + b*(X u+Y u)) (Set.Icc (0:ℝ) h) :=
    (continuous_const.add (continuous_const.mul (hx.add hy))).continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun u => M*(a+b*(X u+Y u))) (Set.Icc (0:ℝ) h) := hi.const_mul M
  have h₀ := setIntegral_mono_on hd.continuousOn.integrableOn_Icc hj measurableSet_Icc
    (fun u hu => (he u hu).trans_eq (by rw [cost_form]; exact (div_mul_eq_mul_div ..).symm))
  rw [← integral_Icc_eq_integral_Ioc]
  refine (mul_le_mul_of_nonneg_left h₀ (inv_nonneg.mpr hh.le)).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (xy.const_mul b),
    integral_const_mul,integral_add xi yi,setIntegral_const,Real.volume_real_Icc_of_le hh.le,
    sub_zero,smul_eq_mul,cost_form]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (add_le_add ax ay) hb)) hm).trans_eq
      (div_mul_eq_mul_div ..))
  rw [mul_left_comm h⁻¹ M,mul_add h⁻¹,inv_mul_cancel_left₀ hh.ne',mul_left_comm h⁻¹ b,mul_add h⁻¹]

end Critical.Collar
