import FixedMass.PhysicalCoarsePointTensorShift
import FixedMass.PhysicalNonlinearPointTest

/-! The diagonal-restricted heat test in unit-torus coordinates, with
its exact physical scaling and diagonal mass. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def physicalClippedPointHeatTensor {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (y : UnitTorus) : C(UnitTorus × UnitTorus,ℝ) :=
  let F := unitTorusRealHeatBump (mul_pos (sq_pos_of_pos hr) hs) 0
  let G := unitTorusRealHeatBump (mul_pos (sq_pos_of_pos hr) ht) y
  ⟨fun z ↦ r^6*(1+‖y‖/r)^16*F z.1*G z.2*max 0 (min 1 (2-dist z.1 z.2/r)),
    ((continuous_const.mul (F.continuous.comp continuous_fst)).mul (G.continuous.comp continuous_snd)).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub (continuous_dist.div_const r))))⟩

set_option maxHeartbeats 850000 in
theorem physicalClippedPointHeatTensor_dilation {r s t : ℝ}
    [Fact (0 < (1:ℝ)/r)] (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (y u v : UnitTorus) :
    let e := torusUVDilation 1 r
    physicalClippedPointHeatTensor hr hs ht y (u,v) =
      r⁻¹^2*coarseClippedPointHeatTensor hs ht (e.symm y) (e.symm u,e.symm v) := by
  intro e
  let Y := e.symm y
  let U := e.symm u
  let V := e.symm v
  have hY : e Y = y := e.apply_symm_apply _
  have hU : e U = u := e.apply_symm_apply _
  have hV : e V = v := e.apply_symm_apply _
  have hn : ‖y‖/r = ‖Y‖ := by rw [← hY,norm_torusUVDilation_unit hr,mul_div_cancel_left₀ _ hr.ne']
  have hd : dist u v/r = dist U V := by rw [← hU,← hV,torusUVDilation_dist (L := 1) hr,mul_div_cancel_left₀ _ hr.ne']
  have hF : compactTorusHeat4 1 (r^2*s) (-u) = r⁻¹^4*compactTorusHeat4 (1/r) s (-U) := by
    rw [← hU,← zero_sub (e U),show (0:UnitTorus) = e 0 from
      torusUVDilation_zero.symm,← torusUVDilation_sub,torusUVDilation_heat hr,zero_sub]
  have hG : compactTorusHeat4 1 (r^2*t) (y-v) = r⁻¹^4*compactTorusHeat4 (1/r) t (Y-V) := by
    rw [← hY,← hV,← torusUVDilation_sub,torusUVDilation_heat hr]
  change r^6*(1+‖y‖/r)^16*compactTorusHeat4 1 (r^2*s) (0-u)*compactTorusHeat4 1 (r^2*t) (y-v)*
    max 0 (min 1 (2-dist u v/r)) =
      r⁻¹^2*((1+‖Y‖)^16*compactTorusHeat4 (1/r) s (-U)*compactTorusHeat4 (1/r) t (Y-V)*
        coarsePointDiagonalCutoff U V)
  rw [zero_sub,hF,hG,hn,hd,coarsePointDiagonalCutoff]
  have hR : r^6*(r⁻¹^4*r⁻¹^4) = r⁻¹^2 := by field_simp [hr.ne'] <;> ring
  linear_combination ((1+‖Y‖)^16*compactTorusHeat4 (1/r) s (-U)*
    compactTorusHeat4 (1/r) t (Y-V)*max 0 (min 1 (2-dist U V))) * hR

set_option maxHeartbeats 1300000 in
theorem exists_physicalClippedPointHeatTensor_bounds {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B C D : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r), 2*Real.sqrt (4*T) ≤ 1/r →
      ∀ (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T) (y : UnitTorus),
      let ψ := physicalClippedPointHeatTensor hr (hτ.trans_le hs.1) (hτ.trans_le ht.1) y
      (∀ a b, ‖ψ (a,b)‖ ≤ (B/r^2)*coarsePolynomialWeight r a) ∧
      (∀ a b a' b', dist a a' ≤ r → dist b b' ≤ r →
        |ψ (a',b')-ψ (a,b)| ≤ (C/r^2)*coarsePolynomialWeight r a*(dist a a'/r+dist b b'/r)) ∧
      (∫ a : UnitTorus, ψ (a,a)^2) ≤ D := by
  obtain ⟨B,hB,hBounds⟩ := exists_coarseClippedPointHeatTensor_weighted_bound hτ hT
  obtain ⟨C,hC,hShift⟩ := exists_coarseClippedPointHeatTensor_weighted_shift hτ hT
  obtain ⟨D,hD,hDiag⟩ := exists_coarseClippedPointHeatTensor_diagonal_sq_le hτ hT
  refine ⟨B,C,D,hB,hC,hD,?_⟩
  intro r s t _ hr hL hs ht y ψ
  let e := torusUVDilation 1 r
  let ψ' := coarseClippedPointHeatTensor (hτ.trans_le hs.1) (hτ.trans_le ht.1) (e.symm y)
  have hL₀ : 2*Real.sqrt T ≤ 1/r := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith only [hT] : T ≤ 4*T)) (by norm_num)).trans hL
  have hW (a : UnitTorus) : coarsePolynomialWeight r a = ((1+‖e.symm a‖^2)^6)⁻¹ := by
    have h := norm_torusUVDilation_unit hr (e.symm a)
    change ‖e (e.symm a)‖ = r*‖e.symm a‖ at h
    rw [e.apply_symm_apply] at h
    rw [coarsePolynomialWeight,h,mul_div_cancel_left₀ _ hr.ne']
  have hEq (u v : UnitTorus) : ψ (u,v) = r⁻¹^2*ψ' (e.symm u,e.symm v) :=
    physicalClippedPointHeatTensor_dilation hr (hτ.trans_le hs.1) (hτ.trans_le ht.1) y u v
  have hD₀ (a b : UnitTorus) : dist (e.symm a) (e.symm b) = dist a b/r := by
    apply (eq_div_iff hr.ne').2
    rw [mul_comm,← torusUVDilation_dist (L := 1) hr (e.symm a) (e.symm b)]
    change dist (e (e.symm a)) (e (e.symm b)) = dist a b
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have hR₀ : r⁻¹^2*B = B/r^2 := by rw [inv_pow,div_eq_mul_inv,mul_comm]
  have hR₁ : r⁻¹^2*C = C/r^2 := by rw [inv_pow,div_eq_mul_inv,mul_comm]
  refine ⟨?_,?_,?_⟩
  · intro a b
    rw [hEq,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹^2)]
    exact (mul_le_mul_of_nonneg_left (hBounds hL₀ hs ht (e.symm y) (e.symm a) (e.symm b)) (by positivity)).trans_eq
      (by rw [← mul_assoc,hR₀,hW])
  · intro a b a' b' ha hb
    have h := hShift hL hs ht (e.symm y) (e.symm a) (e.symm b) (e.symm a') (e.symm b')
      (by rw [hD₀]; exact (div_le_one hr).2 ha) (by rw [hD₀]; exact (div_le_one hr).2 hb)
    have hWp : ((1+‖e.symm a‖^2)^6) ≤ (1+‖e.symm a‖)^12 := by
      rw [show (12:ℕ) = 2*6 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [norm_nonneg (e.symm a)]) _
    have hZ : |ψ' (e.symm a',e.symm b')-ψ' (e.symm a,e.symm b)| ≤
        C*(dist a a'/r+dist b b'/r)*coarsePolynomialWeight r a := by
      rw [hW,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right hWp (abs_nonneg _)).trans (by simpa only [ψ',hD₀] using h)
    rw [hEq,hEq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r⁻¹^2)]
    exact (mul_le_mul_of_nonneg_left hZ (by positivity)).trans_eq (by rw [← hR₁]; ring)
  · have hInt : StronglyMeasurable (fun u : UnitTorus ↦ ψ (u,u)^2) :=
      ((ψ.continuous.comp (continuous_id.prodMk continuous_id)).pow 2).stronglyMeasurable
    rw [torusUVDilation_haarIntegral (L := 1) hr hInt]
    have hEqDiag (a : PAMTorus (1/r)) : (ψ (e a,e a))^2 = (r⁻¹^4)*(ψ' (a,a))^2 := by
      rw [hEq,e.symm_apply_apply,mul_pow,← pow_mul]
    change r^4*(∫ a : PAMTorus (1/r), (ψ (e a,e a))^2) ≤ D
    simp_rw [hEqDiag]
    rw [integral_const_mul,← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]
    exact hDiag hL₀ hs ht (e.symm y)

end FixedMass
