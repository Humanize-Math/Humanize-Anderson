import FixedMass.PhysicalRoughWeight
import FixedMass.PhysicalHeatFirstDifference

/-! The weighted (L^1) mean at an earlier scale gives the weighted
pointwise mean after a positive additional heat time. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem continuous_uvScaledRelativeWeight (b : ℝ) (p : ℕ) :
    Continuous (fun x : UnitTorus ↦ uvScaledRelativeWeight b p x) :=
  (continuous_const.add ((continuous_id.dist continuous_const).div_const b)).pow p

set_option maxHeartbeats 1300000 in
theorem exists_integral_physicalRelativeMean_weight16_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {b C H : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hH : 0 ≤ H)
      (M : UnitTorus → ℂ) (hM : Continuous M)
      (hDecay : ∀ x, ‖M x‖ ≤ C*b⁻¹^6*Real.exp (-γ*(dist x 0/b))),
      b^2*(∫ x, uvScaledRelativeWeight b 16 x*‖M x‖) ≤
        (1+H)^8*(b^2*(∫ x, uvScaledRelativeWeight b 8 x*‖M x‖))+C*B*Real.exp (-(γ/2)*H) := by
  obtain ⟨B,hB,hInt⟩ := exists_unitHaar_lintegral_weight_exp_distance_le (half_pos hγ) 16
  refine ⟨B,hB,?_⟩
  intro b C H hb hC hH M hM hDecay
  let ν : Measure UnitTorus := volume
  let A (p : ℕ) (x : UnitTorus) := uvScaledRelativeWeight b p x*‖M x‖
  let E (x : UnitTorus) := uvScaledRelativeWeight b 16 x*Real.exp (-(γ/2)*(dist x 0/b))
  have hA (p : ℕ) : Integrable (A p) ν :=
    ((continuous_uvScaledRelativeWeight b p).mul hM.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE : Integrable E ν :=
    ((continuous_uvScaledRelativeWeight b 16).mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.dist continuous_const).div_const b)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hE₀ (x : UnitTorus) : 0 ≤ E x := mul_nonneg
    (zero_le_one.trans (uvScaledRelativeWeight_one_le hb _ _)) (Real.exp_nonneg _)
  have hEI : (∫ x, E x ∂ν) ≤ B*b^4 := by
    have h := hInt hb
    rw [← ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ hE₀)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  let K := C*b⁻¹^6*Real.exp (-(γ/2)*H)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hP (x : UnitTorus) : A 16 x ≤ (1+H)^8*A 8 x+K*E x := by
    by_cases h : dist x 0/b ≤ H
    · have hW : uvScaledRelativeWeight b 16 x ≤ (1+H)^8*uvScaledRelativeWeight b 8 x := by
        unfold uvScaledRelativeWeight
        rw [show (16:ℕ) = 8+8 by decide,pow_add _ 8 8]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_left h 1) 8) (by positivity)
      exact ((mul_le_mul_of_nonneg_right hW (norm_nonneg _)).trans_eq (by dsimp only [A]; rw [mul_assoc])).trans
        (le_add_of_nonneg_right (mul_nonneg hK (hE₀ x)))
    · have hExp : Real.exp (-γ*(dist x 0/b)) ≤ Real.exp (-(γ/2)*H)*Real.exp (-(γ/2)*(dist x 0/b)) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ γ/2 by positivity)]
      have h := mul_le_mul_of_nonneg_left ((hDecay x).trans
        (mul_le_mul_of_nonneg_left hExp (by positivity))) (zero_le_one.trans (uvScaledRelativeWeight_one_le hb 16 x))
      exact (h.trans_eq (by dsimp only [K,E]; ac_rfl)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg
          (zero_le_one.trans (uvScaledRelativeWeight_one_le hb 8 x)) (norm_nonneg _))))
  have hBound := integral_mono (hA 16) (((hA 8).const_mul ((1+H)^8)).add (hE.const_mul K)) hP
  change (∫ x, A 16 x ∂ν) ≤ ∫ x, (1+H)^8*A 8 x+K*E x ∂ν at hBound
  rw [integral_add ((hA 8).const_mul ((1+H)^8)) (hE.const_mul K),integral_const_mul,integral_const_mul] at hBound
  change b^2*(∫ x, A 16 x ∂ν) ≤ (1+H)^8*(b^2*(∫ x, A 8 x ∂ν))+C*B*Real.exp (-(γ/2)*H)
  calc
    _ ≤ b^2*((1+H)^8*(∫ x, A 8 x ∂ν)+K*(B*b^4)) :=
      mul_le_mul_of_nonneg_left (hBound.trans (add_le_add_left (mul_le_mul_of_nonneg_left hEI hK) _)) (sq_nonneg _)
    _ = _ := by
      dsimp only [K]
      generalize (1+H)^8 = T
      generalize Real.exp (-(γ/2)*H) = S
      field_simp [hb.ne']
      <;> ring

set_option maxHeartbeats 1400000 in
theorem exists_physicalRelativeMean_weighted_heatConvolution_le
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {b r t : ℝ} [Fact (0 < (1:ℝ)/r)] (hb : 0 < b) (hr : 0 < r), b ≤ r →
      2*Real.sqrt T ≤ 1/r → t ∈ Icc τ T →
      ∀ (M : UnitTorus → ℂ) (hM : Continuous M) (y : UnitTorus),
      r^6*uvScaledRelativeWeight r 16 y*
        ‖∫ x : UnitTorus, (compactTorusHeat4 1 (r^2*t) (y-x):ℂ)*M x‖ ≤
          B*(r/b)^2*(b^2*(∫ x, uvScaledRelativeWeight b 16 x*‖M x‖)) := by
  obtain ⟨B,hB,hHeat⟩ := exists_weighted_coarsePeriodic_heat_le hτ hT 16
  refine ⟨B,hB,?_⟩
  intro b r t _ hb hr hbr hPer ht M hM y
  let Q (x : UnitTorus) := compactTorusHeat4 1 (r^2*t) x
  let W (x : UnitTorus) := uvScaledRelativeWeight r 16 x
  have hQ (x : UnitTorus) : 0 ≤ Q x := periodHeat4Real_nonneg _ _ _
  have hWt (x : UnitTorus) : 0 ≤ W x := zero_le_one.trans (uvScaledRelativeWeight_one_le hr 16 x)
  have hW (x : UnitTorus) : W x ≤ uvScaledRelativeWeight b 16 x := by
    unfold W uvScaledRelativeWeight
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left
      (div_le_div_of_nonneg_left dist_nonneg hb hbr) 1) 16
  have hBd (x : UnitTorus) : W x*Q x ≤ B*r⁻¹^4 := by
    let e := torusUVDilation 1 r
    let X := e.symm x
    have hEq : ‖x‖/r = ‖X‖ := by
      rw [← dist_zero_right,← dist_zero_right,← e.apply_symm_apply x,
        show (0:UnitTorus) = e 0 from torusUVDilation_zero.symm,
        torusUVDilation_dist (L := 1) hr,mul_div_cancel_left₀ _ hr.ne']
    have hQ' : Q x = r⁻¹^4*compactTorusHeat4 (1/r) t X := by
      change compactTorusHeat4 1 (r^2*t) x = _
      rw [← e.apply_symm_apply x,torusUVDilation_heat hr]
    rw [show W x = (1+‖x‖/r)^16 by simp only [W,uvScaledRelativeWeight,dist_zero_right],hEq,hQ']
    exact (show (1+‖X‖)^16*(r⁻¹^4*compactTorusHeat4 (1/r) t X) =
      r⁻¹^4*((1+‖X‖)^16*compactTorusHeat4 (1/r) t X) by ac_rfl).trans_le
        ((mul_le_mul_of_nonneg_left (hHeat hPer ht X) (by positivity)).trans_eq (mul_comm _ _))
  have hP (x : UnitTorus) :
      W y*‖(Q (y-x):ℂ)*M x‖ ≤ (B*r⁻¹^4)*(uvScaledRelativeWeight b 16 x*‖M x‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hQ _)]
    have hW' : W y ≤ W (y-x)*W x := by
      have h := uvScaledRelativeWeight_add_le hr 16 (y-x) x
      simpa only [sub_add_cancel] using h
    calc
      _ ≤ (W (y-x)*W x)*(Q (y-x)*‖M x‖) :=
        mul_le_mul_of_nonneg_right hW' (mul_nonneg (hQ _) (norm_nonneg _))
      _ = (W (y-x)*Q (y-x))*(W x*‖M x‖) := by ac_rfl
      _ ≤ _ := mul_le_mul (hBd _) (mul_le_mul_of_nonneg_right (hW _) (norm_nonneg _))
        (mul_nonneg (hWt _) (norm_nonneg _)) (by positivity)
  have hQi : Continuous Q := uvCompactTorusHeat4_continuous (mul_pos (sq_pos_of_pos hr) (hτ.trans_le ht.1))
  have hC : Continuous (fun x : UnitTorus ↦ (Q (y-x):ℂ)*M x) :=
    (Complex.continuous_ofReal.comp (hQi.comp (continuous_const.sub continuous_id))).mul hM
  have hInt : Integrable (fun x : UnitTorus ↦ (Q (y-x):ℂ)*M x) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt' : Integrable (fun x : UnitTorus ↦ uvScaledRelativeWeight b 16 x*‖M x‖) :=
    ((continuous_uvScaledRelativeWeight b 16).mul hM.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hInt.norm.const_mul (W y)) (hInt'.const_mul (B*r⁻¹^4)) hP
  rw [integral_const_mul,integral_const_mul] at h
  change r^6*W y*‖∫ x : UnitTorus, (Q (y-x):ℂ)*M x‖ ≤ _
  calc
    _ = r^6*(W y*‖∫ x : UnitTorus, (Q (y-x):ℂ)*M x‖) := by ring
    _ ≤ r^6*(W y*∫ x : UnitTorus, ‖(Q (y-x):ℂ)*M x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hWt _)) (by positivity)
    _ ≤ r^6*((B*r⁻¹^4)*(∫ x, uvScaledRelativeWeight b 16 x*‖M x‖)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [hr.ne',hb.ne'] <;> ring

end FixedMass
