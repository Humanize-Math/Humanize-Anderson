import FixedMass.PhysicalNonlinearPointWeightedTail
import FixedMass.PhysicalNonlinearEarlyPointTail
import FixedMass.PhysicalNonlinearLatePointTail

/-! The geometrically summed early estimates and the comparable-scale
late estimates have the common weighted point remainder rate in §5.2. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

private theorem bounded_early_radius_log_four :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 → η^2*(1+|Real.log η|)^4 ≤ B := by
  have h : Tendsto (fun u : ℝ ↦ (1+u)^4*Real.exp (-2*u)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun u : ℝ ↦ u^4*Real.exp (-(2:ℝ)*u)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) 2 (by norm_num)
      simpa only [Real.rpow_natCast] using h
    have hShift : Tendsto (fun u : ℝ ↦ u+1) atTop atTop := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id
    have h₁ := (h₀.comp hShift).const_mul (Real.exp 2)
    rw [mul_zero] at h₁
    refine h₁.congr fun u ↦ ?_
    simp only [Function.comp_apply]
    rw [show -(2:ℝ)*(u+1) = -2*u-2 by ring,sub_eq_add_neg,Real.exp_add]
    have hExp : Real.exp 2*Real.exp (-2) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [show Real.exp 2*((u+1)^4*(Real.exp (-(2:ℝ)*u)*Real.exp (-2))) =
        (Real.exp 2*Real.exp (-2))*((1+u)^4*Real.exp (-2*u)) by rw [add_comm 1 u]; ac_rfl,
      hExp,one_mul]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let B := max 1 ((1+max 0 T)^4)
  refine ⟨B,zero_le_one.trans (le_max_left _ _),?_⟩
  intro η hη hη₁
  let u := -Real.log η
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hη.le hη₁)
  have he : η^2*(1+|Real.log η|)^4 = (1+u)^4*Real.exp (-2*u) := by
    rw [abs_of_nonpos (Real.log_nonpos hη.le hη₁)]
    have hExp : Real.exp (-2*u) = η^2 := by
      rw [show -2*u = ((2:ℕ):ℝ)*Real.log η by dsimp only [u]; norm_num,
        Real.exp_nat_mul,Real.exp_log hη]
    rw [hExp,mul_comm]
  rw [he]
  by_cases huT : T ≤ u
  · exact (hT u huT).le.trans (le_max_left _ _)
  · have hExp : Real.exp (-2*u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hu])
    refine ((mul_le_of_le_one_right (by positivity) hExp).trans ?_).trans (le_max_right _ _)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left ((lt_of_not_ge huT).le.trans (le_max_right _ _)) _) _

theorem early_radius_log_four_le_observation {L η z H : ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hH : ∀ {q : ℝ}, 0 < q → q ≤ 1 → q^2*(1+|Real.log q|)^4 ≤ H) :
    (L*η^2)*(1+|Real.log η|+|Real.log z|)^4 ≤ L*H*(1+|Real.log z|)^4 := by
  have h₁ : |Real.log η| * |Real.log z| ≥ 0 := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hW : 1+|Real.log η|+|Real.log z| ≤ (1+|Real.log η|)*(1+|Real.log z|) := by nlinarith only [h₁]
  calc
    _ ≤ (L*η^2)*((1+|Real.log η|)*(1+|Real.log z|))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW _) (by positivity)
    _ = L*(η^2*(1+|Real.log η|)^4)*(1+|Real.log z|)^4 := by rw [mul_pow]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH hη hη₁) hL) (by positivity)

set_option maxHeartbeats 1300000 in
theorem exists_physicalNonlinearPointSplit_error_budget
    {C D M J₁ J₂ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {L z η : ℝ} {e n k₀ : ℕ},
      1 ≤ L → 0 < z → 0 < η → η ≤ 1 →
      (e:ℝ)+1 ≤ J₁*(1+Real.log L) → (n:ℝ)+1 ≤ J₂ →
      C*((e+1)*M^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀)+η^2*z^2*(1+|Real.log η|+|Real.log z|)^4) +
        ((n:ℝ)+1)*D*z^2 ≤
      A*z*((1+Real.log L)^(2*k₀+1)/Real.sqrt L+z*(1+|Real.log z|)^4) := by
  obtain ⟨H,hH,hBound⟩ := bounded_early_radius_log_four
  let A := C*J₁*M^4+C*H+J₂*D
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro L z η e n k₀ hL hz hη hη₁ hEarly hLate
  let w := 1+Real.log L
  let g := Real.sqrt L
  let v := (1+|Real.log z|)^4
  have hw : 1 ≤ w := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hv : 1 ≤ v := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have ha : 0 ≤ z*(w^(2*k₀+1)/g) := mul_nonneg hz.le (div_nonneg (pow_nonneg (zero_le_one.trans hw) _) hg)
  have hb : 0 ≤ z^2*v := mul_nonneg (sq_nonneg _) (zero_le_one.trans hv)
  have hEarly' : (e:ℝ)+1 ≤ J₁*w := hEarly
  have h₁ : C*((e+1)*M^4*(z/g)*w^(2*k₀)) ≤ (C*J₁*M^4)*(z*(w^(2*k₀+1)/g)) := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEarly' (by positivity))
        (div_nonneg hz.le hg)) (pow_nonneg (zero_le_one.trans hw) _)) hC).trans_eq ?_
    rw [show w^(2*k₀+1) = w^(2*k₀)*w from pow_succ _ _]
    generalize w^(2*k₀) = w'
    ring
  have h₂ : C*(η^2*z^2*(1+|Real.log η|+|Real.log z|)^4) ≤ C*H*(z^2*v) := by
    have h := early_radius_log_four_le_observation (z := z) (sq_nonneg z) hη hη₁ hBound
    rw [mul_comm (z^2) (η^2)] at h
    exact (mul_le_mul_of_nonneg_left h hC).trans_eq (by dsimp only [v]; ring)
  have h₃ : ((n:ℝ)+1)*D*z^2 ≤ (J₂*D)*(z^2*v) := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLate hD) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hv) (mul_nonneg hJ₂ hD))
  change C*((e+1)*M^4*(z/g)*w^(2*k₀)+η^2*z^2*(1+|Real.log η|+|Real.log z|)^4)+
    ((n:ℝ)+1)*D*z^2 ≤ A*z*(w^(2*k₀+1)/g+z*v)
  rw [mul_add C]
  calc
    _ ≤ (C*J₁*M^4)*(z*(w^(2*k₀+1)/g))+(C*H+J₂*D)*(z^2*v) := by
      exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by rw [add_assoc,← add_mul])
    _ ≤ A*(z*(w^(2*k₀+1)/g))+A*(z^2*v) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (show C*J₁*M^4 ≤ A by dsimp only [A]; linarith [mul_nonneg hC hH,mul_nonneg hJ₂ hD]) ha)
        (mul_le_mul_of_nonneg_right (show C*H+J₂*D ≤ A by
          dsimp only [A]
          linarith only [mul_nonneg (mul_nonneg hC hJ₁) (pow_nonneg hM 4)]) hb)
    _ = _ := by ring

theorem exists_physicalNonlinearPointSplit_literal_error_budget
    {C D M J J₁ J₂ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {L z η : ℝ} {e n k₀ : ℕ},
      1 ≤ L → 0 < z → 0 < η → η ≤ 1 →
      (e:ℝ)+1 ≤ J₁*(1+Real.log L) → (n:ℝ)+1 ≤ J₂ →
      2*C*((e+1)*(M*(1+Real.log L))^4*(z/Real.sqrt L)*(1+Real.log L)^(2*k₀) +
        J*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4) +
        ((n:ℝ)+1)*D*z^2 ≤
      A*z*((1+Real.log L)^(2*k₀+5)/Real.sqrt L+z*(1+|Real.log z|)^4) := by
  let C₀ := 2*C*max 1 J
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨A,hA,h⟩ := exists_physicalNonlinearPointSplit_error_budget hC₀ hD hM hJ₁ hJ₂
  refine ⟨A,hA,?_⟩
  intro L z η e n k₀ hL hz hη hη₁ hEarly hLate
  let w := 1+Real.log L
  let X := (e+1)*M^4*(z/Real.sqrt L)*w^(2*(k₀+2))
  let Y := η^2*z^2*(1+|Real.log η|+|Real.log z|)^4
  have hw : 0 ≤ w := add_nonneg zero_le_one (Real.log_nonneg hL)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hExact : (e+1)*(M*w)^4*(z/Real.sqrt L)*w^(2*k₀) = X := by
    dsimp only [X]
    rw [mul_pow,show 2*(k₀+2) = 2*k₀+4 by omega,pow_add]
    generalize w^(2*k₀) = r'
    generalize w^4 = q'
    ring
  change 2*C*((e+1)*(M*w)^4*(z/Real.sqrt L)*w^(2*k₀)+J*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4)+
    ((n:ℝ)+1)*D*z^2 ≤ A*z*(w^(2*k₀+5)/Real.sqrt L+z*(1+|Real.log z|)^4)
  rw [hExact,show J*z^2*η^2*(1+|Real.log η|+|Real.log z|)^4 = J*Y by dsimp only [Y]; ac_rfl]
  have hXY : X+J*Y ≤ max 1 J*(X+Y) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hX (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
  exact (add_le_add_right ((mul_le_mul_of_nonneg_left hXY (by positivity)).trans_eq (mul_assoc _ _ _).symm) _).trans
    (by simpa only [X,Y,w,show 2*(k₀+2)+1 = 2*k₀+5 by omega] using h (k₀ := k₀+2) hL hz hη hη₁ hEarly hLate)

end FixedMass
