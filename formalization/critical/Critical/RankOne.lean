import Critical.Residues

/-! Spectral projections in the two-variable H⁻⁹⁴ norm, §1.2. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal InnerProductSpace FixedMass NNReal ComplexConjugate
namespace Critical.Elliptic
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def rank (u : UnitTorusL2) : UnitTorusOperator := (innerSL ℂ u).smulRight u

theorem rank_apply (u f : UnitTorusL2) : rank u f = ⟪u,f⟫_ℂ • u := rfl

theorem rank_bound (u : UnitTorusL2) : ‖rank u‖ ≤ ‖u‖^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun f => ?_
  rw [rank_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm u f) (norm_nonneg u)).trans_eq (by ring)

def decay (k : Grid 4) := ((1 + frequency k) ^ (22 : ℕ))⁻¹

theorem freq_nonneg (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem factor44 (k : Mode) : factor 44 k = ((energy k)^22)⁻¹ := by
  have he := zero_lt_one.trans_le (energy_ge k)
  rw [factor, Real.rpow_neg he.le, show (44:ℝ) = ((44:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.sqrt_inv, show (44:ℕ) = 22*2 by decide,
    pow_mul, Real.sqrt_sq (by positivity)]

theorem weight_bound (k : Mode) : factor 94 k ≤ factor 5 k * (decay k.2 * decay k.1) := by
  have hk := freq_nonneg k.1
  have hl := freq_nonneg k.2
  have hp := factor_pos 44 k
  have h₁ : factor 44 k ≤ decay k.1 := by
    rw [factor44,decay]
    exact (inv_le_inv₀ (by have := energy_ge k; positivity) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (show 1 + frequency k.1 ≤ energy k by unfold energy; linarith) 22)
  have h₂ : factor 44 k ≤ decay k.2 := by
    rw [factor44,decay]
    exact (inv_le_inv₀ (by have := energy_ge k; positivity) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (show 1 + frequency k.2 ≤ energy k by unfold energy; linarith) 22)
  rw [show (94:ℝ) = 1+(5+(44+44)) by norm_num, factor_add, factor_add 5, factor_add 44]
  refine (mul_le_of_le_one_left (mul_nonneg (factor_pos _ _).le (mul_nonneg hp.le hp.le))
    (factor_le (by norm_num) _)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ hp.le (hp.le.trans h₂)) (factor_pos _ _).le

def Smoothed (u v : UnitTorusL2) :=
  ∀ k, ‖⟪torusOperatorMode 1 k,v⟫_ℂ‖ = decay k * ‖⟪torusOperatorMode 1 k,u⟫_ℂ‖

def residue (u : UnitTorusL2) : Fourier := to94 (kernel16 (rank u))

theorem residue_bound {u v : UnitTorusL2} (h : Smoothed u v) :
    ‖residue u‖ ≤ ‖torusOperatorKernelH5 (L:=1) le_rfl (rank v)‖ := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum hp]
  refine ((lp.memℓp _).summable hp).tsum_le_tsum (fun k => ?_) ((lp.memℓp _).summable hp)
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
  rw [residue, kernel94_apply, torusOperatorKernelH5_apply]
  change ‖(factor 94 k:ℂ) * _‖ ≤ ‖(factor 5 k:ℂ) * torusOperatorKernelCoeff (rank v) k.1 k.2‖
  simp only [torusOperatorKernelCoeff,rank_apply,inner_smul_right,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (factor_pos _ _).le]
  rw [norm_inner_symm u, norm_inner_symm v, h, h]
  apply (mul_le_mul_of_nonneg_right (weight_bound k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
  ring

theorem uniform_residue :
    ∃ D : ℝ, 0 < D ∧ ∀ u v, Smoothed u v → ‖residue u‖ ≤ (D * ‖v‖)^2 := by
  obtain ⟨C,hC,h⟩ := torusOperatorKernelH5_norm_le
  refine ⟨C+1,by linarith,fun u v hs => ?_⟩
  have hb := (residue_bound hs).trans (h 1 le_rfl (rank v))
  rw [one_pow,mul_one] at hb
  rw [mul_pow]
  exact hb.trans (mul_le_mul (by nlinarith) (rank_bound v) (norm_nonneg _) (sq_nonneg _))

end Critical.Elliptic
