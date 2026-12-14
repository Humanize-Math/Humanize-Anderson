import FixedMass.CoreStripFiniteToLimit

/-! A uniformly bounded scaled variance gives a quadratic MGF bound even
when the tests vary and their diagonal masses do not converge. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem eventually_normalized_log_mgf_of_coarse_mesh_upper_variance
    {I : Type*} {l : Filter I} (L z fullVar logMoment : I → ℝ)
    {θ colours A T : ℝ} (p : ℕ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hColour : 0 ≤ colours)
    (hL : Tendsto L l atTop) (hz : ∀ᶠ i in l, z i ≠ 0)
    (hVar : ∀ᶠ i in l, L i * fullVar i ≤ T)
    (hFinite : ∀ᶠ i in l, ∃ E S V : ℝ,
      0 ≤ V ∧ 0 ≤ E ∧ E ≤ (L i)^(-20 : ℝ) ∧
      0 ≤ S ∧ S ≤ A*(1+Real.log (L i))^p*(L i)^(-3 : ℝ) ∧
      |Real.sqrt (fullVar i)-Real.sqrt V| ≤ Real.sqrt S+E ∧
      logMoment i ≤ (θ*L i*z i)^2/2*Real.exp ((L i)⁻¹) *
        ((1-2/Real.sqrt (L i))⁻¹*V+(colours*Real.sqrt (L i))*S+Real.sqrt (L i)*E^2)) :
    ∀ᶠ i in l, logMoment i/(L i*(z i)^2) ≤
      θ^2/2*Real.exp 1*(2*(Real.sqrt T+1)^2+colours+1) := by
  have hS := ((tendsto_coarse_logPower_mul_rpow p (show (1:ℝ)/4 ≤ 1 by norm_num)).comp hL).const_mul A
  have hE := (tendsto_rpow_neg_atTop (show (0:ℝ) < 19 by norm_num)).comp hL
  filter_upwards [hL (eventually_ge_atTop (16:ℝ)),hz,hVar,hFinite,
    hS.eventually (Iio_mem_nhds (show A*0 < 1 by simp)),
    hE.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hBig hz₀ hVar₀ hF hStrip hErr
  obtain ⟨E,S,V,hV,hE₀,hE₁,hS₀,hS₁,hStd,hM⟩ := hF
  let l₀ := L i
  have hl₁ : 1 ≤ l₀ := (by norm_num : (1:ℝ) ≤ 16).trans hBig
  have hl : 0 < l₀ := zero_lt_one.trans_le hl₁
  have hlS : Real.sqrt l₀ ≤ l₀ := (Real.sqrt_le_iff).2 ⟨hl.le,le_self_pow₀ hl₁ (by decide)⟩
  have hSBound : l₀^2*S ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hS₁ (sq_nonneg l₀)
    have hEq : l₀^2*(A*(1+Real.log l₀)^p*l₀^(-3:ℝ)) = A*((1+Real.log l₀)^p*l₀^(-1:ℝ)) := by
      rw [show l₀^2 = l₀^(2:ℝ) by simp,show l₀^(2:ℝ)*(A*(1+Real.log l₀)^p*l₀^(-3:ℝ)) =
        A*((1+Real.log l₀)^p*(l₀^(2:ℝ)*l₀^(-3:ℝ))) by ring,← Real.rpow_add hl]
      norm_num
    exact (h.trans_eq hEq).trans (show A*((1+Real.log l₀)^p*l₀^(-1:ℝ)) ≤ 1 from hStrip.le)
  have hEBound : l₀*E ≤ 1/2 := by
    have hEq : l₀*l₀^(-20:ℝ) = l₀^(-19:ℝ) := by
      calc
        _ = l₀^(1:ℝ)*l₀^(-20:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hl]; norm_num
    exact ((mul_le_mul_of_nonneg_left hE₁ hl.le).trans_eq hEq).trans
      (show l₀^(-19:ℝ) ≤ 1/2 from hErr.le)
  have hLS : l₀*S ≤ 1/4 := by
    have h₄ : (4:ℝ) ≤ l₀ := (by norm_num : (4:ℝ) ≤ 16).trans hBig
    have h : 4*(l₀*S) ≤ l₀^2*S :=
      (mul_le_mul_of_nonneg_right h₄ (mul_nonneg hl.le hS₀)).trans_eq (by ring)
    linarith only [h,hSBound]
  have hSqrtS : Real.sqrt l₀*Real.sqrt S ≤ 1/2 := by
    rw [← Real.sqrt_mul hl.le]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by simpa only [show (1/2:ℝ)^2 = 1/4 by norm_num] using hLS⟩
  have hSqrtE : Real.sqrt l₀*E ≤ 1/2 := (mul_le_mul_of_nonneg_right hlS hE₀).trans hEBound
  have hCore : l₀*V ≤ (Real.sqrt T+1)^2 := by
    have hR : Real.sqrt V ≤ Real.sqrt (fullVar i)+(Real.sqrt S+E) := by
      linarith only [(abs_le.mp hStd).1]
    have h : Real.sqrt (l₀*V) ≤ Real.sqrt T+1 := by
      rw [Real.sqrt_mul hl.le]
      refine (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans ?_
      rw [mul_add,mul_add,← Real.sqrt_mul hl.le]
      linarith only [Real.sqrt_le_sqrt hVar₀,hSqrtS,hSqrtE]
    exact (Real.sq_sqrt (mul_nonneg hl.le hV)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hCoeff : (1-2/Real.sqrt l₀)⁻¹ ≤ 2 := by
    have h₄ : 4 ≤ Real.sqrt l₀ := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 4) hl.le).2
      (by simpa only [show (4:ℝ)^2 = 16 by norm_num] using hBig)
    have hSqrtL : 0 < Real.sqrt l₀ := Real.sqrt_pos.mpr hl
    have hHalf : 2/Real.sqrt l₀ ≤ 1/2 := (div_le_iff₀ hSqrtL).2 (by linarith only [h₄])
    have hDen : 0 < 1-2/Real.sqrt l₀ := by linarith only [hHalf]
    rw [← one_div]
    exact (div_le_iff₀ hDen).2 (by linarith only [hHalf])
  have hLog : Real.exp l₀⁻¹ ≤ Real.exp 1 := Real.exp_le_exp.mpr
    (by simpa only [one_div,inv_one] using (one_div_le_one_div_of_le zero_lt_one hl₁))
  have hByS : l₀*((colours*Real.sqrt l₀)*S) ≤ colours := by
    calc
      _ = colours*(Real.sqrt l₀*(l₀*S)) := by ring
      _ ≤ colours*(l₀*(l₀*S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hlS (mul_nonneg hl.le hS₀)) hColour
      _ = colours*(l₀^2*S) := by ring
      _ ≤ colours*1 := mul_le_mul_of_nonneg_left hSBound hColour
      _ = _ := mul_one _
  have hByE : l₀*(Real.sqrt l₀*E^2) ≤ 1 := by
    calc
      _ = Real.sqrt l₀*(l₀*E^2) := by ring
      _ ≤ l₀*(l₀*E^2) := mul_le_mul_of_nonneg_right hlS (by positivity)
      _ = (l₀*E)^2 := by ring
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hl.le hE₀) hEBound 2
      _ ≤ _ := by norm_num
  have hByV : l₀*((1-2/Real.sqrt l₀)⁻¹*V) ≤ 2*(Real.sqrt T+1)^2 := by
    rw [mul_left_comm]
    exact mul_le_mul hCoeff hCore (mul_nonneg hl.le hV) (by norm_num)
  have hSum : l₀*((1-2/Real.sqrt l₀)⁻¹*V+(colours*Real.sqrt l₀)*S+Real.sqrt l₀*E^2) ≤
      2*(Real.sqrt T+1)^2+colours+1 := by rw [mul_add,mul_add]; exact add_le_add (add_le_add hByV hByS) hByE
  have hz' : 0 < l₀*(z i)^2 := by
    rw [← sq_abs]
    exact mul_pos hl (sq_pos_of_pos (abs_pos.mpr hz₀))
  refine (div_le_div_of_nonneg_right hM hz'.le).trans ?_
  calc
    _ = θ^2/2*(Real.exp l₀⁻¹*(l₀*((1-2/Real.sqrt l₀)⁻¹*V+
        (colours*Real.sqrt l₀)*S+Real.sqrt l₀*E^2))) := by
      change (θ*l₀*z i)^2/2*Real.exp l₀⁻¹*((1-2/Real.sqrt l₀)⁻¹*V+
        (colours*Real.sqrt l₀)*S+Real.sqrt l₀*E^2)/(l₀*(z i)^2) = _
      field_simp [hl.ne',hz₀] <;> ring
    _ ≤ θ^2/2*(Real.exp 1*(2*(Real.sqrt T+1)^2+colours+1)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hSum (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hLog (by positivity))) (by positivity)
    _ = _ := by ring

end FixedMass
