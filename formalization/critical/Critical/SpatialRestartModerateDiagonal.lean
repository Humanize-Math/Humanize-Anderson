import Critical.JointPointClip
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance moderateDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 660000


namespace Point

variable {L C H M A D r s t t' ρ : ℝ} {Z : Type} [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {V : Z → UnitTorusOperator}

/-- The diagonal controls the leading variance, with exponential slack
in the displacement of the heat centres. -/
theorem weighted_diagonal :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r s : ℝ}, 0 < r → r ≤ 1 →
      s ∈ Icc (1/32:ℝ) (1/16) → ∀ y : UnitTorus, ∀ (hr : 0 < r) (hs : 0 < s),
        Kernel.datum (physicalClippedPointHeatTensor hr hs hs y) ≤ B*Real.exp (-(‖y‖/r)) := by
  obtain ⟨B,hB,h⟩ := exists_coarsePeriodic_heatPair_diagonal_sq_gaussian_le
    (by norm_num : (0:ℝ) < 1/32) (by norm_num : (0:ℝ) < 1/16)
  refine ⟨B*Real.exp 300,by positivity,?_⟩
  intro r s hr hu hs y _ h₀
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have hL : 2*Real.sqrt (1/16:ℝ) ≤ 1/r := by
    have hh : Real.sqrt (1/16:ℝ) ≤ 1/2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (show 2*Real.sqrt (1/16:ℝ) ≤ 1 by linarith).trans
      ((le_div_iff₀ hr).mpr (by simpa only [one_mul] using hu))
  let ψ := physicalClippedPointHeatTensor hr h₀ h₀ y
  let e := torusUVDilation 1 r
  let w := e.symm y
  let ψ' := coarseClippedPointHeatTensor h₀ h₀ w
  have hEq (u v : UnitTorus) : ψ (u,v) = r⁻¹^2*ψ' (e.symm u,e.symm v) :=
    physicalClippedPointHeatTensor_dilation hr h₀ h₀ y u v
  have hInt : StronglyMeasurable (fun u : UnitTorus ↦ ψ (u,u)^2) :=
    ((ψ.continuous.comp (continuous_id.prodMk continuous_id)).pow 2).stronglyMeasurable
  change (∫ x, ψ (x,x)^2) ≤ _
  rw [torusUVDilation_haarIntegral (L := 1) hr hInt]
  have hEqDiag (a : PAMTorus (1/r)) : (ψ (e a,e a))^2 = (r⁻¹^4)*(ψ' (a,a))^2 := by
    rw [hEq,e.symm_apply_apply,mul_pow,← pow_mul]
  change r^4*(∫ a : PAMTorus (1/r), (ψ (e a,e a))^2) ≤ _
  simp_rw [hEqDiag]
  rw [integral_const_mul,← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]
  have h₁ := h hL hs hs 0 w
  simp only [dist_zero_left,sub_zero] at h₁
  have hp (u : PAMTorus (1/r)) : (ψ' (u,u))^2 =
      (1+‖w‖)^32*(compactTorusHeat4 (1/r) s u*compactTorusHeat4 (1/r) s (u-w))^2 := by
    change ((1+‖w‖)^16*compactTorusHeat4 (1/r) s (-u)*compactTorusHeat4 (1/r) s (w-u)*
      coarsePointDiagonalCutoff u u)^2 = _
    rw [coarsePointDiagonalCutoff_self,mul_one,show w-u = -(u-w) by abel,
      compactTorusHeat4_even,compactTorusHeat4_even,show (32:ℕ) = 16*2 by decide,pow_mul]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  have hn : ‖y‖/r = ‖w‖ := by
    have hd := norm_torusUVDilation_unit hr w
    change ‖e w‖ = r*‖w‖ at hd
    rw [show e w = y from e.apply_symm_apply _] at hd
    rw [hd,mul_div_cancel_left₀ _ hr.ne']
  have hb : (1+‖w‖)^32 ≤ (Real.exp ‖w‖)^32 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp ‖w‖]) _
  rw [hn]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,mul_left_comm,mul_assoc B (Real.exp 300),← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  norm_num
  nlinarith only [sq_nonneg (‖w‖-33/2)]

end Point
end Critical.Shield.Alarm
