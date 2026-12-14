import FixedMass.PhysicalCoarsePointTensor

/-! The diagonal restriction also gives spatially weighted first
differences for the actual point heat tensor. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

theorem abs_coarsePointDiagonalCutoff_sub_le {L : ℝ} [Fact (0 < L)] (u v u' v' : PAMTorus L) :
    |coarsePointDiagonalCutoff u' v' - coarsePointDiagonalCutoff u v| ≤ dist u u'+dist v v' := by
  have h0 := abs_max_sub_max_le_max (0:ℝ) (min 1 (2-dist u' v')) 0 (min 1 (2-dist u v))
  have h1 := abs_min_sub_min_le_max (1:ℝ) (2-dist u' v') 1 (2-dist u v)
  simp only [sub_self,abs_zero] at h0 h1
  have h2 : |(2-dist u' v')-(2-dist u v)| ≤ dist u u'+dist v v' := by
    rw [show (2-dist u' v')-(2-dist u v) = dist u v-dist u' v' by ring]
    simpa only [Real.dist_eq] using dist_dist_dist_le u v u' v'
  have hN : 0 ≤ dist u u'+dist v v' := add_nonneg dist_nonneg dist_nonneg
  have hNear := h1.trans (max_le hN h2)
  exact h0.trans (max_le hN hNear)

set_option maxHeartbeats 1500000 in
theorem exists_coarseClippedPointHeatTensor_weighted_shift {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L s t : ℝ} [Fact (0 < L)] (hL : 2*Real.sqrt (4*T) ≤ L)
      (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T) (y u v u' v' : PAMTorus L),
      dist u u' ≤ 1 → dist v v' ≤ 1 →
      let ψ := coarseClippedPointHeatTensor (hτ.trans_le hs.1) (hτ.trans_le ht.1) y
      (1+‖u‖)^12*|ψ (u',v')-ψ (u,v)| ≤ B*(dist u u'+dist v v') := by
  obtain ⟨A,hA,hHeat⟩ := exists_weighted_coarsePeriodic_heat_le hτ hT 28
  obtain ⟨C,hC,hShift⟩ := exists_weighted_coarsePeriodic_heat_firstDifference_le hτ hT 28
  let D := C*((2:ℝ)^28*A)+A*C+A^2
  let B := (5:ℝ)^16*D
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro L s t _ hL hs ht y u v u' v' hdu hdv ψ
  let U := 1+‖u‖
  let V := 1+‖y-v‖
  let δu := dist u u'
  let δv := dist v v'
  let S := compactTorusHeat4 L s (-u)
  let S' := compactTorusHeat4 L s (-u')
  let T₀ := compactTorusHeat4 L t (y-v)
  let T₁ := compactTorusHeat4 L t (y-v')
  let χ := coarsePointDiagonalCutoff u v
  let χ' := coarsePointDiagonalCutoff u' v'
  have hS : 0 ≤ S := periodHeat4Real_nonneg _ _ _
  have hS' : 0 ≤ S' := periodHeat4Real_nonneg _ _ _
  have hT₀ : 0 ≤ T₀ := periodHeat4Real_nonneg _ _ _
  have hT₁ : 0 ≤ T₁ := periodHeat4Real_nonneg _ _ _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hδu : 0 ≤ δu := dist_nonneg
  have hδv : 0 ≤ δv := dist_nonneg
  have hχ : 0 ≤ χ := coarsePointDiagonalCutoff_nonneg u v
  have hχ' : 0 ≤ χ' := coarsePointDiagonalCutoff_nonneg u' v'
  have hχ₁ : χ ≤ 1 := coarsePointDiagonalCutoff_le_one u v
  have hχ₁' : χ' ≤ 1 := coarsePointDiagonalCutoff_le_one u' v'
  have hL₀ : 2*Real.sqrt T ≤ L := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith only [hT] : T ≤ 4*T)) (by norm_num)).trans hL
  have hHS : U^28*S ≤ A := by simpa only [U,S,norm_neg] using hHeat hL₀ hs (-u)
  have hHT₀ : V^28*T₀ ≤ A := hHeat hL₀ ht (y-v)
  have hHT₁ : V^28*T₁ ≤ (2:ℝ)^28*A := by
    have hVdiff : ‖y-v‖ ≤ ‖y-v'‖+1 := by
      have h := norm_add_le (y-v') (v'-v)
      rw [show y-v'+(v'-v) = y-v by abel] at h
      have hN : ‖v'-v‖ ≤ 1 := by rw [← dist_eq_norm,dist_comm]; exact hdv
      exact h.trans (add_le_add_left hN _)
    have hp : V^28 ≤ (2:ℝ)^28*(1+‖y-v'‖)^28 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hV (by dsimp only [V]; linarith only [hVdiff,norm_nonneg (y-v')]) _
    refine (mul_le_mul_of_nonneg_right hp hT₁).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hHeat hL₀ ht (y-v')) (by positivity)
  have hDS : U^28*|S'-S| ≤ C*δu := by
    have h := hShift hL hs (-u) (-u') (by simpa only [dist_neg_neg] using hdu)
    simpa only [U,S,S',δu,norm_neg,dist_neg_neg] using h
  have hDT : V^28*|T₁-T₀| ≤ C*δv := by
    have heq : dist (y-v) (y-v') = dist v v' := by
      rw [dist_eq_norm,show y-v-(y-v') = v'-v by abel,← dist_eq_norm,dist_comm v' v]
    have h := hShift hL ht (y-v) (y-v') (by simpa only [heq] using hdv)
    simpa only [V,T₁,T₀,δv,heq] using h
  have hχD : |χ'-χ| ≤ δu+δv := abs_coarsePointDiagonalCutoff_sub_le u v u' v'
  have hProd : U^28*V^28*|S'*T₁-S*T₀| ≤ (C*((2:ℝ)^28*A))*δu+(A*C)*δv := by
    rw [show S'*T₁-S*T₀ = (S'-S)*T₁+S*(T₁-T₀) by ring]
    have h := mul_le_mul_of_nonneg_left (abs_add ((S'-S)*T₁) (S*(T₁-T₀))) (by positivity : 0 ≤ U^28*V^28)
    rw [abs_mul,abs_mul,abs_of_nonneg hT₁,abs_of_nonneg hS] at h
    refine h.trans ((le_of_eq ?_).trans (add_le_add (mul_le_mul hDS hHT₁ (by positivity) (by positivity))
      (mul_le_mul hHS hDT (by positivity) hA)) |>.trans_eq ?_)
    · rw [mul_add]
      congr 1 <;> ac_rfl
    · ring
  have hCl : U^28*V^28*|S'*T₁*χ'-S*T₀*χ| ≤ D*(δu+δv) := by
    rw [show S'*T₁*χ'-S*T₀*χ = (S'*T₁-S*T₀)*χ'+S*T₀*(χ'-χ) by ring]
    have h := mul_le_mul_of_nonneg_left (abs_add ((S'*T₁-S*T₀)*χ') (S*T₀*(χ'-χ))) (by positivity : 0 ≤ U^28*V^28)
    rw [abs_mul,abs_mul,abs_of_nonneg hχ',abs_of_nonneg (mul_nonneg hS hT₀)] at h
    have hV' := (mul_le_mul hHS hHT₀ (by positivity) hA)
    have hCoeff :
        (C*((2:ℝ)^28*A))*δu+(A*C)*δv+A^2*(δu+δv) ≤ D*(δu+δv) := by
      dsimp only [D]
      nlinarith only [mul_nonneg hδu (mul_nonneg hA hC),
        mul_nonneg hδv (mul_nonneg hC (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^28) hA))]
    calc
      _ ≤ U^28*V^28*(|S'*T₁-S*T₀| * χ'+S*T₀*|χ'-χ|) := h
      _ = (U^28*V^28*|S'*T₁-S*T₀|)*χ'+(U^28*S*(V^28*T₀))*|χ'-χ| := by
        rw [mul_add]
        congr 1 <;> ac_rfl
      _ ≤ (C*((2:ℝ)^28*A))*δu+(A*C)*δv+A^2*(δu+δv) :=
        add_le_add ((mul_le_of_le_one_right (by positivity) hχ₁').trans hProd)
          (mul_le_mul (by simpa only [pow_two A] using hV') hχD (abs_nonneg _) (sq_nonneg _))
      _ ≤ _ := hCoeff
  by_cases hFar : 2 ≤ dist u v ∧ 2 ≤ dist u' v'
  · have hχ₀ : χ = 0 := coarsePointDiagonalCutoff_eq_zero hFar.1
    have hχ₀' : χ' = 0 := coarsePointDiagonalCutoff_eq_zero hFar.2
    change U^12*|(1+‖y‖)^16*S'*T₁*χ'-(1+‖y‖)^16*S*T₀*χ| ≤ B*(δu+δv)
    rw [hχ₀,hχ₀',mul_zero,mul_zero,sub_self,abs_zero,mul_zero]
    positivity
  have hNear : dist u v ≤ 4 := by
    by_cases h : 2 ≤ dist u v
    · have h' : dist u' v' < 2 := lt_of_not_ge (fun hv ↦ hFar ⟨h,hv⟩)
      have hTriangle := (dist_triangle u u' v).trans
        (add_le_add_left (dist_triangle u' v' v) _)
      rw [dist_comm v' v] at hTriangle
      linarith only [hTriangle,h',hdu,hdv]
    · linarith only [lt_of_not_ge h]
  have hY : (1+‖y‖)^16 ≤ (5:ℝ)^16*U^16*V^16 := by
    rw [← mul_pow,← mul_pow]
    have h := one_add_norm_le_three_factor_of_nearDiagonal u v y (by norm_num : (0:ℝ) ≤ 4) hNear
    exact pow_le_pow_left₀ (by positivity) (by simpa only [U,V,show (1:ℝ)+4=5 by norm_num] using h) _
  change U^12*|(1+‖y‖)^16*S'*T₁*χ'-(1+‖y‖)^16*S*T₀*χ| ≤ B*(δu+δv)
  rw [show (1+‖y‖)^16*S'*T₁*χ'-(1+‖y‖)^16*S*T₀*χ =
      (1+‖y‖)^16*(S'*T₁*χ'-S*T₀*χ) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+‖y‖)^16)]
  calc
    _ ≤ U^12*((5:ℝ)^16*U^16*V^16*|S'*T₁*χ'-S*T₀*χ|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY (abs_nonneg _)) (by positivity)
    _ ≤ (U^12*((5:ℝ)^16*U^16*V^16*|S'*T₁*χ'-S*T₀*χ|))*V^12 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    _ = (5:ℝ)^16*((U^12*U^16)*(V^16*V^12)*|S'*T₁*χ'-S*T₀*χ|) := by
      generalize U^12 = P
      generalize U^16 = Q
      generalize V^12 = R
      generalize V^16 = VPow
      ring
    _ = (5:ℝ)^16*(U^28*V^28*|S'*T₁*χ'-S*T₀*χ|) := by
      rw [← pow_add U 12 16,← pow_add V 16 12]
    _ ≤ B*(δu+δv) := (mul_le_mul_of_nonneg_left hCl (by positivity)).trans_eq (by dsimp only [B]; ring)

end FixedMass
