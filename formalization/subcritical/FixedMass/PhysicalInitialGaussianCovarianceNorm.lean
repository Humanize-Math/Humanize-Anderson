import FixedMass.PhysicalInitialGaussianCovarianceDecay
import FixedMass.PhysicalPureNoiseCovarianceMass
import FixedMass.CumulantCrudeGeometry
import FixedMass.CumulantNormAlgebra

/-! The leading microscopic Gaussian covariance has an ordinary
weighted norm of order g squared. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass InnerProductSpace Classical

noncomputable section
namespace FixedMass

local instance physicalInitialGaussianCovarianceNormUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem UnitTorusMollifier.exists_initialGaussianCovariance_point_bound
    (φ : UnitTorusMollifier) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε : ℝ} (hε : 0 < ε)
      (ht₁ : α*(c*ε)^2 ≤ 1) (g : ℝ) (e : Fin 2 × Bool ≃ Fin 4),
      let r := c*ε
      let hτ := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let V (ω : Ω) := torusMultiplication ((g:ℂ) • φ.sample W ε ω)
      ∀ z : Fin 3 → UnitTorus,
        ‖physicalRelativeCumulant P hτ (fun _ : Fin 2 ↦ V) e z‖ ≤
          C*g^2/(r^6)^2 * Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
  let H := φ.radius/(c*Real.sqrt α)
  have hH : 0 ≤ H := div_nonneg φ.radius_nonneg (by positivity)
  obtain ⟨C,hC,hTest⟩ := φ.exists_heatNoiseTest_inner_exp_bounds hH
  refine ⟨C*α⁻¹^6,(4*Real.sqrt α)⁻¹,by positivity,by positivity,?_⟩
  intro Ω _ P _ W ε hε ht₁ g e r hτ V z
  let τ := α*r^2
  let a := Fin.cons 0 z ∘ e
  let x (i : Fin 2) := a (i,false)
  let y (i : Fin 2) := a (i,true)
  let f (i : Fin 2) : RealTorusL2 := ∫ u, unitHeatNoiseTest hτ (x i) (y i) u • φ.test hε u
  have hr : 0 < r := mul_pos hc hε
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrt : Real.sqrt τ = Real.sqrt α*r := by
    change Real.sqrt (α*r^2) = _
    rw [Real.sqrt_mul hα.le,Real.sqrt_sq hr.le]
  have hReach : ε*φ.radius ≤ H*Real.sqrt τ := by
    rw [hsqrt]
    dsimp only [H,r]
    exact le_of_eq (by field_simp [hc.ne',(Real.sqrt_pos.mpr hα).ne']; ring)
  have hPoint := hTest hε hτ ht₁ hReach x y
  let D := max (dist (x 0) (y 0)/Real.sqrt τ)
    (max (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ))
  have hAll : ‖⟪f 0,f 1⟫_ℝ‖ ≤ C*τ⁻¹^6*Real.exp (-D) := by
    rcases max_cases (dist (x 0) (y 0)/Real.sqrt τ)
        (max (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ)) with h | h
    · simpa only [D,h.1] using hPoint.2 0
    · rcases max_cases (dist (x 1) (y 1)/Real.sqrt τ) (dist (x 0) (x 1)/Real.sqrt τ) with h' | h'
      · simpa only [D,h.1,h'.1] using hPoint.2 1
      · simpa only [D,h.1,h'.1] using hPoint.1
  have h₀ : dist (x 0) (y 0) ≤ D*Real.sqrt τ := (div_le_iff₀ hs).mp (le_max_left _ _)
  have h₁ : dist (x 1) (y 1) ≤ D*Real.sqrt τ :=
    (div_le_iff₀ hs).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : dist (x 0) (x 1) ≤ D*Real.sqrt τ :=
    (div_le_iff₀ hs).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hD₀ : 0 ≤ D*Real.sqrt τ := dist_nonneg.trans h₀
  have hA (p : Fin 2 × Bool) : dist (a p) (x 0) ≤ 2*(D*Real.sqrt τ) := by
    rcases p with ⟨i,j⟩
    fin_cases i <;> cases j
    · change dist (x 0) (x 0) ≤ _
      rw [dist_self]
      linarith
    · change dist (y 0) (x 0) ≤ _
      rw [dist_comm]
      linarith
    · change dist (x 1) (x 0) ≤ _
      rw [dist_comm]
      linarith
    · change dist (y 1) (x 0) ≤ _
      have h := dist_triangle (y 1) (x 1) (x 0)
      rw [dist_comm (y 1) (x 1),dist_comm (x 1) (x 0)] at h
      linarith only [h,h₁,h₂]
  let w : Fin 4 → UnitTorus := Fin.cons 0 z
  have hDiam : uvVertexDiameter w ≤ 4*(D*Real.sqrt τ) := by
    unfold uvVertexDiameter
    apply Finset.sup'_le
    intro p _
    have h := dist_triangle (w p.1) (x 0) (w p.2)
    rw [dist_comm (x 0) (w p.2)] at h
    have hF (i : Fin 4) : dist (w i) (x 0) ≤ 2*(D*Real.sqrt τ) := by
      have h' := hA (e.symm i)
      simpa only [w,a,comp_apply,Equiv.apply_symm_apply] using h'
    change dist (w p.1) (w p.2) ≤ _
    linarith only [h,hF p.1,hF p.2]
  have hRate : (4*Real.sqrt α)⁻¹*(uvVertexDiameter (Fin.cons 0 z)/r) ≤ D := by
    rw [inv_mul_eq_div,div_div]
    have hp : 0 < r*(4*Real.sqrt α) := by positivity
    apply (div_le_iff₀ hp).2
    rw [hsqrt] at hDiam
    exact hDiam.trans_eq (by ring)
  have hSlot (i : Fin 2) :
      (fun ω ↦ physicalHeatSmoothedKernel hτ (V ω) (x i,y i)) =ᵐ[P]
        fun ω ↦ ((g*W.evaluate (f i) ω : ℝ) : ℂ) := by
    filter_upwards [ae_physicalHeatSmoothed_microscopicNoise_eq_evaluate W φ hε hτ g (x i) (y i)] with ω hω
    have hReal : ((physicalHeatSmoothedKernel hτ (V ω) (x i,y i)).re : ℂ) =
        physicalHeatSmoothedKernel hτ (V ω) (x i,y i) := by
      change ((physicalHeatSmoothedKernel hτ (torusMultiplication ((g:ℂ) • φ.sample W ε ω))
        (x i,y i)).re : ℂ) = _
      rw [physicalHeatSmoothedKernel_microscopicNoise_real W φ ε hτ g (x i) (y i) ω]
      simp only [Complex.ofReal_re]
    exact hReal.symm.trans (congrArg Complex.ofReal hω)
  have hMean (i : Fin 2) : (∫ ω, ((g*W.evaluate (f i) ω : ℝ) : ℂ) ∂P) = 0 := by
    simp only [integral_complex_ofReal,integral_const_mul,whiteNoise_terminalMean_eq_zero W,mul_zero,Complex.ofReal_zero]
  have hCov : physicalRelativeCumulant P hτ (fun _ : Fin 2 ↦ V) e z =
      ((g^2*⟪f 0,f 1⟫_ℝ : ℝ) : ℂ) := by
    unfold physicalRelativeCumulant physicalHeatCumulant
    rw [uvOrderedCumulant_congr_ae _ _ hSlot,uvOrderedCumulant_two,hMean,hMean,zero_mul,sub_zero]
    have hMul (ω : Ω) : ((g*W.evaluate (f 0) ω : ℝ):ℂ)*((g*W.evaluate (f 1) ω : ℝ):ℂ) =
        ((g^2*(W.evaluate (f 0) ω*W.evaluate (f 1) ω) : ℝ):ℂ) := by push_cast; ring
    simp_rw [hMul,integral_complex_ofReal,integral_const_mul,W.integral_noise_product]
  rw [hCov,Complex.norm_real,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hAll (sq_nonneg _)).trans ?_
  have hScale : g^2*(C*τ⁻¹^6) = C*α⁻¹^6*g^2/(r^6)^2 := by
    dsimp only [τ]
    field_simp [hα.ne',hr.ne']
    <;> ring
  rw [← mul_assoc,hScale]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRate)) (by positivity)

end FixedMass
