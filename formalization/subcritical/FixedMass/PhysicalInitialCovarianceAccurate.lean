import FixedMass.PhysicalInitialCumulantNear
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.PhysicalInitialCovarianceComparison
import FixedMass.PhysicalInitialGaussianCovarianceNorm

/-! The leading and remainder bounds for the actual microscopic covariance profile. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
private theorem UnitTorusMollifier.exists_initialCovariance_nearError_bound (φ : UnitTorusMollifier)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (e : Fin 2 × Bool ≃ Fin 4) {S : ℝ} (hS : 0 ≤ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      let g := coupling strength ε
      let Z (ω : Ω) := torusMultiplication ((g:ℂ) • φ.sample W ε ω)
      let Fg := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ Z) e
      ∀ z : Fin 3 → UnitTorus,
        ‖physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e z-Fg z‖ ≤ (M*g^3)/(r^6)^2 := by
  obtain ⟨M,hM,hNear⟩ := φ.exists_initialCumulant_near_error_le hm hδ hδsmall hα hc hB hS (Fin 2) (by simp)
  refine ⟨M,hM,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime r ht U K V g
  have hr : 0 < r := mul_pos hc hε
  let F := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e
  intro Z Fg
  intro z
  let a : Fin 2 × Bool → UnitTorus := Fin.cons 0 z ∘ e
  let X (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (a (i,false),a (i,true))
  let Y (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht
    (torusMultiplication (rawPotential strength ε (φ.sample W ε ω))) (a (i,false),a (i,true))
  let Z' (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht (Z ω) (a (i,false),a (i,true))
  have hY : Y = Z' := by
    funext i ω
    change physicalHeatSmoothedKernel ht (torusMultiplication (rawPotential strength ε (φ.sample W ε ω))) _ =
      physicalHeatSmoothedKernel ht (torusMultiplication ((g:ℂ) • φ.sample W ε ω)) _
    rw [φ.rawPotential_sample_eq_smul W strength ε ω]
  have h : ‖uvOrderedCumulant P X-uvOrderedCumulant P Y‖ ≤ M*(r⁻¹^6)^2*g^3 := by
    have hh := hNear W hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime
      (fun i ↦ a (i,false)) (fun i ↦ a (i,true))
    change ‖uvOrderedCumulant P X-uvOrderedCumulant P Y‖ ≤ _ at hh
    simpa only [Fintype.card_fin] using hh
  rw [hY] at h
  change ‖uvOrderedCumulant P X-uvOrderedCumulant P Z'‖ ≤ _
  refine h.trans_eq ?_
  rw [inv_pow,inv_pow,div_eq_mul_inv]
  ring

set_option maxHeartbeats 2300000 in
private theorem UnitTorusMollifier.exists_initialCovariance_far_bound (φ : UnitTorusMollifier)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (e : Fin 2 × Bool ≃ Fin 4) :
    ∃ D γ : ℝ, 0 ≤ D ∧ 0 < γ ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      ∀ z : Fin 3 → UnitTorus, ‖physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e z‖ ≤
        (D/(r^6)^2)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
  have hA : 0 ≤ φ.radius/c := div_nonneg φ.radius_nonneg hc.le
  obtain ⟨B',γ,hB',hγ,hFar⟩ := exists_physicalRelativeScreenedCumulant_global_decay
    (P := P) hm (show 0 < 3*δ by positivity) hα hA e
  refine ⟨B',γ,hB',hγ,?_⟩
  intro W ε strength counterterm hε hSize hTerm hr₁ hπ hTime r ht U K V
  have hr : 0 < r := mul_pos hc hε
  let F := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) e
  let L := logCutoff ε
  let q : Fin 0 → ScreeningRadius := Fin.elim0
  let μ := physicalScreeningProductLaw P L q
  let U' := physicalScreeningOnProduct m hm U q
  let V' (ω : Ω × (Fin 0 → UnitTorusCandidate)) := effectivePotential K (U'.operator ω)
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hGap' : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr (3*δ) (U'.operator ω) :=
    .of_forall fun ω ↦ by
      rw [show U'.operator ω = U.operator ω.1 from physicalScreeningOnProduct_empty_operator hm U q ω]
      exact hGap ω.1
  have hReach : screeningScheduleInputReach q + ε*φ.radius ≤ (φ.radius/c)*r := by
    rw [show screeningScheduleInputReach q = 0 by simp [screeningScheduleInputReach],zero_add]
    exact le_of_eq (by dsimp only [r]; field_simp [hc.ne']; ring)
  intro z
  have h := hFar φ W hB.le hε hr hr₁ hπ hTime strength counterterm L q hReach
    (fun _ ↦ false) z hGap'
  have hnorm : ‖physicalRelativeCumulant μ ht (fun _ ↦ V') e z‖ ≤
      B'*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))/(r^6)^2 := by
    simpa only [Bool.false_eq_true,if_false,Finset.prod_const,Finset.card_univ,Fintype.card_fin,neg_mul] using h
  have hEq : physicalRelativeCumulant μ ht (fun _ ↦ V') e z = F z :=
    physicalRelativeCumulant_empty_schedule_eq hm hr ht U L q e z
  change ‖F z‖ ≤ _
  rw [← hEq]
  exact hnorm.trans_eq (by ring)

set_option maxHeartbeats 2300000 in
theorem UnitTorusMollifier.exists_initialCovariance_weighted_le (φ : UnitTorusMollifier)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (e : Fin 2 × Bool ≃ Fin 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {S : ℝ}, 0 ≤ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      let g := coupling strength ε
      ordinaryCumulantNorm 2 r (physicalRelativeCumulant P ht (fun _ ↦ V) e) ≤
        A*g^2+C*(1-Real.log g)^20*g^3 := by
  obtain ⟨B',γ,hB',hγ,hFar⟩ := φ.exists_initialCovariance_far_bound (P := P) hm hδ hδsmall hα hc hB e
  obtain ⟨G,η,hG,hη,hGaussian⟩ := φ.exists_initialGaussianCovariance_point_bound hα hc
  let d := min γ η
  have hd : 0 < d := lt_min hγ hη
  obtain ⟨A,D,hA₀,hD,hNorm⟩ := exists_initialCovarianceNorm_of_gaussian_comparison hd
  refine ⟨A*G,mul_nonneg hA₀ hG,?_⟩
  intro S hS
  obtain ⟨M,hM,hNear⟩ := φ.exists_initialCovariance_nearError_bound (P := P) hm hδ hδsmall hα hc hB e hS
  refine ⟨D*(M+B'+G),by positivity,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime r ht U K V g
  have hr : 0 < r := mul_pos hc hε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let F := physicalRelativeCumulant P ht (fun _ ↦ V) e
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hFm : Measurable F := measurable_physicalRelativeCumulant P ht (fun _ ↦ V) e
    (fun _ ↦ hV)
  let Z (ω : Ω) := torusMultiplication ((g:ℂ) • φ.sample W ε ω)
  let Fg := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ Z) e
  have hZ (f : UnitTorusL2) : Measurable (fun ω ↦ Z ω f) := by
    have hScalar : Continuous (fun v : C(UnitTorus, ℂ) ↦ (g : ℂ) • v) :=
      continuous_const.smul continuous_id
    have hMeas := (torusMultiplicationCLM.continuous.measurable.comp hScalar.measurable).comp
      (φ.measurable_sample W ε)
    exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.measurable.comp hMeas
  have hGm : Measurable Fg :=
    measurable_physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ Z) e (fun _ ↦ hZ)
  have hNear' := hNear W hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime
  have hFar' := hFar W (strength := strength) hε hSize hTerm hr₁ hπ hTime
  have hRate (z : Fin 3 → UnitTorus) {a : ℝ} (ha : d ≤ a) :
      Real.exp (-(a*(uvVertexDiameter (Fin.cons 0 z)/r))) ≤
        Real.exp (-(d*(uvVertexDiameter (Fin.cons 0 z)/r))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha (div_nonneg (uvVertexDiameter_nonneg _) hr.le)))
  have ht₁ : α*(c*ε)^2 ≤ 1 := by linarith only [hTime]
  have hFg (z : Fin 3 → UnitTorus) : ‖Fg z‖ ≤ G*g^2/(r^6)^2*
      Real.exp (-(d*(uvVertexDiameter (Fin.cons 0 z)/r))) :=
    (hGaussian W hε ht₁ g e z).trans (mul_le_mul_of_nonneg_left (hRate z (min_le_right _ _)) (by positivity))
  have hF (z : Fin 3 → UnitTorus) : ‖F z‖ ≤ B'/(r^6)^2*
      Real.exp (-(d*(uvVertexDiameter (Fin.cons 0 z)/r))) :=
    (hFar' z).trans (mul_le_mul_of_nonneg_left (hRate z (min_le_left _ _)) (by positivity))
  have h := hNorm hr hg hg₁ hG hB' hM F Fg hFm hGm hF hFg hNear'
  exact h.trans_eq (by ring)

end FixedMass
