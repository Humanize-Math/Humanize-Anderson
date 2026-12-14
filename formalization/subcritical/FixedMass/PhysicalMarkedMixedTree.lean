import FixedMass.PhysicalMarkedTreeMass
import PAM4D.TaggedUpwardSmoothing
import PAM4D.TaggedThirdRawDuhamelBounded

/-! The two attachments of the ordinary diagonal covariance to the
marked mean, in the three relative coordinates of the actual mixed pair. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedUpwardMass (m α r : ℝ) (F : (Fin 3 → UnitTorus) → ℂ) : ℂ :=
  ∫ z, physicalResidualConnector m α (r^2) (z 0-z 1)*F z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedUpwardMass_smoothed_exact {α r : ℝ} (hα : 0 < α) (hα' : α < 1/2)
    (hr : 0 < r) (m : ℝ) (μ : Measure (Fin 3 → UnitTorus)) [SFinite μ]
    {f : (Fin 3 → UnitTorus) → ℂ} (hf : Integrable f μ) :
    physicalMarkedMixedUpwardMass m α r (compactRelativeMeasureSmoothing4 1 (α*r^2) μ f) =
      ∫ w, taggedSingletonHeat4 (r^2) (m:ℂ) (w 0-w 1)*f w ∂μ := by
  let t := α*r^2
  let θ := (1-2*α)*r^2
  let Z := Fin 3 → UnitTorus
  let H (d : UnitTorus) : ℂ := compactTorusHeat4 1 θ d
  let D (z : Z) : ℂ := compactDiagonalProfile4 1 t z
  let c : ℂ := (2*r^2 : ℝ) * Complex.exp (-m * (r^2 : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hθ : 0 < θ := by dsimp [θ]; exact mul_pos (by linarith) (by positivity)
  let G (q : Z × Z) := H (q.1 0-q.1 1) * (D (q.1-q.2) * f q.2)
  have hD : Measurable D := Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable 1 t)
  have hH : Continuous H := Complex.continuous_ofReal.comp (uvCompactTorusHeat4_continuous hθ)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := 3) 1 ht
  obtain ⟨C,hC⟩ := (isCompact_range hH.norm).bddAbove
  have hC' (d : UnitTorus) : ‖H d‖ ≤ C := hC (Set.mem_range_self d)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  have hF : Integrable (fun z : Z × Z => f z.2) ((volume : Measure Z).prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℂ)).mul_prod hf
  have hG : Integrable G ((volume : Measure Z).prod μ) := by
    refine (hF.norm.const_mul (C*B)).mono' ?_ (.of_forall fun q => ?_)
    · have hHd : Measurable (fun z : Z × Z => H (z.1 0 - z.1 1)) := hH.measurable.comp
        (((measurable_pi_apply 0).comp measurable_fst).sub ((measurable_pi_apply 1).comp measurable_fst))
      exact hHd.aestronglyMeasurable.mul
        ((hD.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    · simp only [G, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hC' _) (hB _) (norm_nonneg _) hC₀) (norm_nonneg _)
  have hPair (w : Z) : (∫ z : Z, H (z 0-z 1) * D (z-w)) =
      (compactTorusHeat4 1 (r^2) (w 0-w 1) : ℂ) := by
    have h := compactDiagonalProfile4_heat_difference01 (n := 1) ht hθ w
    rw [show θ+2*t = r^2 by dsimp [θ,t]; ring] at h
    simpa only [H,D, ← Complex.ofReal_mul, integral_complex_ofReal] using congrArg Complex.ofReal h
  unfold physicalMarkedMixedUpwardMass compactRelativeMeasureSmoothing4
  simp_rw [physicalResidualConnector_eq_tagged]
  unfold taggedMixed22Head4
  change (∫ z : Z, c * H (z 0-z 1) * (∫ w, D (z-w) * f w ∂μ)) = _
  simp_rw [mul_assoc, integral_const_mul]
  have hExpand (z : Z) : H (z 0-z 1) * (∫ w, D (z-w) * f w ∂μ) = ∫ w, G (z,w) ∂μ :=
    (integral_const_mul _ _).symm
  simp_rw [hExpand]
  rw [integral_integral_swap hG, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change c * (∫ z : Z, H (z 0-z 1) * (D (z-w) * f w)) = _
  simp_rw [← mul_assoc, integral_mul_const, hPair]
  unfold taggedSingletonHeat4
  dsimp only [c]
  ring

def physicalMarkedMixedPlacement (markedFirst attachLeft : Bool) (d : UnitTorus) : Fin 3 → UnitTorus :=
  if markedFirst then
    if attachLeft then ![d,0,0] else ![d,d,d]
  else
    if attachLeft then ![0,0,d] else ![0,d,0]

theorem measurable_physicalMarkedMixedPlacement (markedFirst attachLeft : Bool) :
    Measurable (physicalMarkedMixedPlacement markedFirst attachLeft) := by
  apply measurable_pi_lambda
  intro i
  cases markedFirst <;> cases attachLeft <;> fin_cases i <;>
    first | exact measurable_id | exact measurable_const

def physicalMarkedMixedRaw (τ : ℝ) (markedFirst attachLeft : Bool) : Measure (Fin 3 → UnitTorus) :=
  ((volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (taggedFreePropagator4 1 τ d))).map
    (physicalMarkedMixedPlacement markedFirst attachLeft)

theorem physicalMarkedMixedRaw_isFiniteMeasure (τ : ℝ) (markedFirst attachLeft : Bool) :
    IsFiniteMeasure (physicalMarkedMixedRaw τ markedFirst attachLeft) := by
  let k := taggedFreePropagator4 1 τ
  let μ := (volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (k d))
  have hK (d : UnitTorus) : ENNReal.ofReal (k d) = ‖k d‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (taggedFreePropagator4_real_nonneg _ _ _)]
  letI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (k d)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [hK]
    exact hasFiniteIntegral_iff_enorm.mp (taggedFreePropagator4_integrable 1 τ).hasFiniteIntegral⟩
  change IsFiniteMeasure (μ.map (physicalMarkedMixedPlacement markedFirst attachLeft))
  infer_instance

def physicalMarkedMixedTreeProfile (α r : ℝ) (markedFirst : Bool) (z : Fin 3 → UnitTorus) : ℂ :=
  compactRelativeMeasureSmoothing4 1 (α*r^2) (physicalMarkedMixedRaw (r^2) markedFirst false) (fun _ => 1) z+
    compactRelativeMeasureSmoothing4 1 (α*r^2) (physicalMarkedMixedRaw (r^2) markedFirst true) (fun _ => 1) z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedRaw_mass_each {τ : ℝ} (hτ : 0 < τ) (m : ℝ) (markedFirst attachLeft : Bool) :
    (∫ w, taggedSingletonHeat4 τ (m:ℂ) (w 0-w 1) ∂physicalMarkedMixedRaw τ markedFirst attachLeft) =
      (Real.exp (-(m*τ)) : ℂ)*((if markedFirst = attachLeft then taggedHeatI 1 τ else taggedHeatJ 1 τ : ℝ) : ℂ) := by
  let k := taggedFreePropagator4 1 τ
  let G := physicalMarkedMixedPlacement markedFirst attachLeft
  let μ := (volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (k d))
  let H (d : UnitTorus) := 2*τ*compactTorusHeat4 1 τ d
  let P (w : Fin 3 → UnitTorus) := taggedSingletonHeat4 τ (m:ℂ) (w 0-w 1)
  have hk : Measurable k := taggedFreePropagator4_measurable 1 τ
  have hk₀ (d : UnitTorus) : 0 ≤ k d := taggedFreePropagator4_real_nonneg _ _ _
  have hH : Continuous H := continuous_const.mul (uvCompactTorusHeat4_continuous hτ)
  have hP (w : Fin 3 → UnitTorus) : P w = (Real.exp (-(m*τ)) : ℂ)*(H (w 0-w 1) : ℂ) := by
    dsimp only [P,H,taggedSingletonHeat4]
    rw [Complex.ofReal_exp]
    push_cast
    ring
  have hPm : Measurable P := by
    rw [funext hP]
    exact (Complex.continuous_ofReal.measurable.comp
      (hH.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))).const_mul _
  change (∫ w,P w ∂μ.map G) = _
  rw [integral_map (measurable_physicalMarkedMixedPlacement markedFirst attachLeft).aemeasurable hPm.aestronglyMeasurable]
  change (∫ d,P (G d) ∂(volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (k d))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hk₀ _),hP,Complex.real_smul]
  have hI : (∫ d,k d*H d) = taggedHeatI 1 τ := by
    simp_rw [H,mul_left_comm (k _) (2*τ),integral_const_mul,k,taggedFreePropagator4_heat_pair 1 hτ,taggedHeatI]
  have hJ : H 0*(∫ d,k d) = taggedHeatJ 1 τ := by
    have h0 : torusProjection4 1 0 = 0 := by ext j; simp [torusProjection4]
    have hH₀ : compactTorusHeat4 1 τ 0 = periodHeat4Real 1 τ 0 := by
      rw [← h0,compactTorusHeat4_projection]
    simp only [H,k,taggedFreePropagator4_mass 1 hτ.le,taggedHeatJ,hH₀]
    ring
  have hCalc (d : UnitTorus) : H (G d 0-G d 1) = if markedFirst = attachLeft then H d else H 0 := by
    cases markedFirst <;> cases attachLeft <;>
      simp [physicalMarkedMixedPlacement,G,H,compactTorusHeat4_even]
  calc
    _ = (Real.exp (-(m*τ)) : ℂ)*((∫ d,k d*(if markedFirst = attachLeft then H d else H 0) : ℝ):ℂ) := by
      rw [← integral_complex_ofReal,← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun d => ?_
      change (k d:ℂ)*((Real.exp (-(m*τ)) : ℂ)*(H (G d 0-G d 1):ℂ)) =
        (Real.exp (-(m*τ)) : ℂ)*((k d*(if markedFirst = attachLeft then H d else H 0):ℝ):ℂ)
      rw [hCalc,Complex.ofReal_mul]
      ring
    _ = _ := by
      by_cases h : markedFirst = attachLeft
      · simp only [if_pos h,hI]
      · simp only [if_neg h]
        rw [integral_mul_const,mul_comm (∫ d,k d),hJ]

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedTreeProfile_mass {α r : ℝ} (hα : 0 < α) (hα' : α < 1/2)
    (hr : 0 < r) (m : ℝ) (markedFirst : Bool) :
    physicalMarkedMixedUpwardMass m α r (physicalMarkedMixedTreeProfile α r markedFirst) =
      (Real.exp (-(m*r^2))*(taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2)) : ℝ) := by
  let τ := r^2
  have hτ : 0 < τ := sq_pos_of_pos hr
  let F (b : Bool) := compactRelativeMeasureSmoothing4 1 (α*r^2) (physicalMarkedMixedRaw (r^2) markedFirst b) (fun _ => 1)
  let H (z : Fin 3 → UnitTorus) := physicalResidualConnector m α (r^2) (z 0-z 1)
  have hH : Continuous H := by
    unfold H physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' hτ)).comp
        ((continuous_apply 0).sub (continuous_apply 1))))
  have hFI (b : Bool) : Integrable (fun z => H z*F b z) := by
    letI := physicalMarkedMixedRaw_isFiniteMeasure (r^2) markedFirst b
    have hF : Continuous (F b) := compactRelativeMeasureSmoothing4_continuous_constant
      (mul_pos hα hτ) (physicalMarkedMixedRaw (r^2) markedFirst b)
    exact (hH.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEach (b : Bool) : physicalMarkedMixedUpwardMass m α r (F b) =
      (Real.exp (-(m*τ)) : ℂ)*((if markedFirst = b then taggedHeatI 1 τ else taggedHeatJ 1 τ : ℝ) : ℂ) := by
    letI := physicalMarkedMixedRaw_isFiniteMeasure (r^2) markedFirst b
    have h := physicalMarkedMixedUpwardMass_smoothed_exact hα hα' hr m
      (physicalMarkedMixedRaw (r^2) markedFirst b) (integrable_const (1:ℂ))
    simpa only [F,mul_one] using h.trans (by simpa only [mul_one] using physicalMarkedMixedRaw_mass_each hτ m markedFirst b)
  unfold physicalMarkedMixedUpwardMass physicalMarkedMixedTreeProfile
  simp_rw [mul_add]
  rw [integral_add (hFI false) (hFI true)]
  change physicalMarkedMixedUpwardMass m α r (F false)+physicalMarkedMixedUpwardMass m α r (F true) = _
  rw [hEach false,hEach true]
  dsimp only [τ]
  simp only [Complex.ofReal_mul,Complex.ofReal_add]
  cases markedFirst <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] <;> ring

end FixedMass

