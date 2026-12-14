import FixedMass.PhysicalInitialTruncationError
import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.NonlinearDirectMomentTail
import FixedMass.CoreStripCellAssembly

/-! The centered initial clamp error at a comparable observation
radius, with the exact two heat factors. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem UnitTorusMollifier.exists_measure_initialComparableTruncationPoint_le
    (φ : UnitTorusMollifier) {A α c J strength : ℝ} (hA : 0 < A) (hα : 0 < α) (hc : 0 < c)
    (hJ : 0 < J) (hstrength : 0 < strength) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε R z : ℝ} (hε : 0 < ε) (hε₁ : ε < 1),
      ε*(2*(φ.radius+3)) < 1 → ∀ (hR : 0 < R), α*R^2 ≤ 1 → R ≤ 2*(c*ε) →
      0 < z → 1 ≤ logCutoff ε*z^2 → ∀ x y : UnitTorus,
        let t := α*R^2
        let Y (ω : Ω) := R^6*∫ u : UnitTorus, compactTorusHeat4 1 t (x-u)*compactTorusHeat4 1 t (y-u)*
          physicalInitialTruncationError φ W A strength ε ω u
        P.real {ω | B*z^2 < |centeredKernelStatistic P Y ω|} ≤ Real.exp (-(J*logCutoff ε*z^2)) := by
  obtain ⟨C,hC,hMom⟩ := φ.exists_integral_physicalInitialTruncationError_pow_le hA hc
  obtain ⟨T,hT,hHeat⟩ := periodHeat4Real_uniform
  let D := 8*T/α^2*C*strength^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨Real.exp 1*(1+D*(J+1))+D,by positivity,?_⟩
  intro Ω _ P _ W ε R z hε hε₁ hClear hR hTime hRatio hz hzL x y t Y
  let r := c*ε
  let L := logCutoff ε
  let g := coupling strength ε
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hg : g^2 = strength^2/L := by
    change (strength/Real.sqrt L)^2 = _
    rw [div_pow,Real.sq_sqrt hL.le]
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hR)
  let ν := physicalHeatProbeMeasure t x
  letI : IsProbabilityMeasure ν := physicalHeatProbeMeasure_isProbability ht x
  let H (u : UnitTorus) := (R^6/r^2)*compactTorusHeat4 1 t (y-u)
  let F (ω : Ω) (u : UnitTorus) := H u*(r^2*physicalInitialTruncationError φ W A strength ε ω u)
  have hH₀ (u : UnitTorus) : 0 ≤ H u :=
    mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  have hH (u : UnitTorus) : H u ≤ 8*T/α^2 := by
    have h := hHeat (L := 1) zero_lt_one ht (torusRepresentative4 1 (y-u))
    rw [← compactTorusHeat4_projection,torusProjection4_representative] at h
    have htInv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 hTime
    have hSq : 1 ≤ t⁻¹^2 := one_le_pow₀ htInv
    have h' : compactTorusHeat4 1 t (y-u) ≤ (2*T)*t⁻¹^2 := by
      simp only [inv_one,one_pow] at h
      calc
        _ ≤ T*(t⁻¹^2+1) := h
        _ ≤ T*(t⁻¹^2+t⁻¹^2) := mul_le_mul_of_nonneg_left (add_le_add_left hSq _) hT
        _ = _ := by ring
    have hRr : R^2/r^2 ≤ 4 := (div_le_iff₀ (by dsimp only [r]; positivity)).2
      ((pow_le_pow_left₀ hR.le hRatio 2).trans_eq (by dsimp only [r]; ring))
    refine (mul_le_mul_of_nonneg_left h' (show 0 ≤ R^6/r^2 by positivity)).trans ?_
    have hEq : R^6/r^2*(2*T*t⁻¹^2) = (R^2/r^2)*(2*T/α^2) := by
      dsimp only [t]
      field_simp [hR.ne',hα.ne']
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right hRr (by positivity)).trans_eq (by ring)
  have hF : Measurable (uncurry F) := by
    have hHM : Measurable H := (((compactTorusHeat4_measurable 1 t).comp
      (measurable_const.sub measurable_id)).const_mul _)
    exact (hHM.comp measurable_snd).mul
      ((measurable_physicalInitialTruncationError φ W A strength ε).const_mul (r^2))
  have hRep (ω : Ω) : Y ω = ∫ u, F ω u ∂ν := by
    have hDensity : Measurable (fun u : UnitTorus ↦ ENNReal.ofReal (compactTorusHeat4 1 t (x-u))) :=
      ((compactTorusHeat4_measurable 1 t).comp (measurable_const.sub measurable_id)).ennreal_ofReal
    have hNon (u : UnitTorus) : 0 ≤ compactTorusHeat4 1 t (x-u) := periodHeat4Real_nonneg _ _ _
    change _ = ∫ u, F ω u ∂(volume : Measure UnitTorus).withDensity
      (fun u ↦ ENNReal.ofReal (compactTorusHeat4 1 t (x-u)))
    rw [integral_withDensity_eq_integral_toReal_smul hDensity
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (F ω)]
    change R^6*∫ u : UnitTorus, _ = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    change R^6*(compactTorusHeat4 1 t (x-u)*compactTorusHeat4 1 t (y-u)*
      physicalInitialTruncationError φ W A strength ε ω u) =
        (ENNReal.ofReal (compactTorusHeat4 1 t (x-u))).toReal • F ω u
    rw [ENNReal.toReal_ofReal (hNon u),smul_eq_mul]
    dsimp only [H,F]
    have hr : r ≠ 0 := (mul_pos hc hε).ne'
    field_simp [hr]
    ring
  have hM (p : ℕ) (hp : 0 < p) :
      Integrable (fun ω ↦ |Y ω|^p) P ∧ (∫ ω, |Y ω|^p ∂P) ≤ (D*(p:ℝ)/L)^p := by
    refine (show Integrable (fun ω ↦ |∫ u, F ω u ∂ν|^p) P ∧
      (∫ ω, |∫ u, F ω u ∂ν|^p ∂P) ≤ (D*(p:ℝ)/L)^p from ?_).imp
        (fun h ↦ by simpa only [hRep] using h) (fun h ↦ by simpa only [hRep] using h)
    have h := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments P ν F hF
      (B := D*(p:ℝ)/L) (by positivity) hp ?_
    · simpa only [measureReal_univ_eq_one,one_mul] using h
    · intro u
      obtain ⟨hI,hLe⟩ := hMom W hε hClear u p
      have hEq (ω : Ω) :
          |F ω u|^p = H u^p*|r^2*physicalInitialTruncationError φ W A strength ε ω u|^p := by
        dsimp only [F]
        rw [abs_mul,abs_of_nonneg (hH₀ u),mul_pow]
      simp_rw [hEq]
      refine ⟨hI.const_mul _,?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul (pow_le_pow_left₀ (hH₀ u) (hH u) p) hLe
        (integral_nonneg (fun _ ↦ by positivity)) (by positivity)).trans_eq ?_
      rw [← mul_pow]
      congr 1
      change (8*T/α^2)*(C*g^2*(p:ℝ)) = _
      rw [hg]
      dsimp only [D]
      ring
  have h := measure_centered_abs_gt_le_of_linear_pow_moments (μ := P) Y hL hz hJ hzL
    (S₀ := 0) (S := 0) le_rfl hD le_rfl (by simp) (fun p hp ↦ by simpa only [zero_add] using hM p hp)
  simpa only [add_zero] using h

end FixedMass
