import FixedMass.PhysicalCoarseTensorTest
import PAM4D.TorusUVDilation

/-! Exact Haar factors in the physical/rescaled pairing of v9, §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {r : ℝ} [Fact (0 < (1 : ℝ)/r)]

def unitCoarseDilatedTest (f : C(PAMTorus (1/r), ℝ)) : C(UnitTorus, ℝ) :=
  ⟨fun x ↦ f ((torusUVDilation 1 r).symm x),f.continuous.comp (torusUVDilation 1 r).symm.continuous⟩

def unitCoarseDilatedPairTest (ψ : C(PAMTorus (1/r) × PAMTorus (1/r), ℝ)) : C(UnitTorus × UnitTorus, ℝ) :=
  ⟨fun p ↦ r⁻¹ ^ 2 * ψ ((torusUVDilation 1 r).symm p.1,(torusUVDilation 1 r).symm p.2),
    continuous_const.mul (ψ.continuous.comp
      (((torusUVDilation 1 r).symm.continuous.comp continuous_fst).prodMk
        ((torusUVDilation 1 r).symm.continuous.comp continuous_snd)))⟩

theorem norm_unitCoarseDilatedTest (f : C(PAMTorus (1/r), ℝ)) : ‖unitCoarseDilatedTest f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ ↦ f.norm_coe_le_norm _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro x
    have h := (unitCoarseDilatedTest f).norm_coe_le_norm (torusUVDilation 1 r x)
    simpa only [unitCoarseDilatedTest,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply] using h

theorem integral_norm_unitCoarseDilatedTest (hr : 0 < r) (f : C(PAMTorus (1/r), ℝ)) :
    (∫ x, ‖unitCoarseDilatedTest f x‖) = r^4 * ∫ z, ‖f z‖ := by
  have h := torusUVDilation_haarIntegral (L := 1) hr (unitCoarseDilatedTest f).continuous.norm.stronglyMeasurable
  simpa only [unitCoarseDilatedTest,ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,smul_eq_mul] using h

theorem lipschitz_unitCoarseDilatedTest (hr : 0 < r) (f : C(PAMTorus (1/r), ℝ)) {K : ℝ≥0}
    (hK : LipschitzWith K f) :
    LipschitzWith ⟨(K : ℝ)/r,div_nonneg K.coe_nonneg hr.le⟩ (unitCoarseDilatedTest f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let e := torusUVDilation 1 r
  have hDist : dist (e.symm x) (e.symm y) = dist x y / r := by
    apply (eq_div_iff hr.ne').2
    have h := torusUVDilation_dist (L := 1) hr (e.symm x) (e.symm y)
    rw [show torusUVDilation 1 r = e from rfl,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,mul_comm] at h
    exact h.symm
  refine (hK.dist_le_mul (e.symm x) (e.symm y)).trans_eq ?_
  rw [hDist]
  change (K : ℝ) * (dist x y / r) = ((K : ℝ)/r) * dist x y
  ring

theorem integral_sq_unitCoarseDilatedPair_diagonal (hr : 0 < r)
    (ψ : C(PAMTorus (1/r) × PAMTorus (1/r), ℝ)) :
    (∫ x : UnitTorus, unitCoarseDilatedPairTest ψ (x,x)^2) =
      ∫ x : PAMTorus (1/r), ψ (x,x)^2 := by
  let e := torusUVDilation 1 r
  let W (p : UnitTorus) := unitCoarseDilatedPairTest ψ (p,p)^2
  have hWC : Continuous W := ((unitCoarseDilatedPairTest ψ).continuous.comp
    (continuous_id.prodMk continuous_id)).pow 2
  have h := torusUVDilation_haarIntegral (L := 1) hr hWC.stronglyMeasurable
  change (∫ x, W x) = r^4 * ∫ x, W (e x) at h
  change (∫ x, W x) = _
  rw [h]
  simp only [W,unitCoarseDilatedPairTest,ContinuousMap.coe_mk,e,Homeomorph.symm_apply_apply,mul_pow,← pow_mul]
  rw [integral_const_mul,← mul_assoc]
  field_simp [hr.ne']

set_option maxHeartbeats 850000 in
theorem integral_unitCoarseDilatedPairTest_kernel (hr : 0 < r)
    (ψ : C(PAMTorus (1/r) × PAMTorus (1/r), ℝ)) (K : C(UnitTorus × UnitTorus, ℝ)) :
    (∫ p, unitCoarseDilatedPairTest ψ p * K p ∂(volume : Measure UnitTorus).prod volume) =
      ∫ p, ψ p * (r^6 * K (torusUVDilation 1 r p.1, torusUVDilation 1 r p.2))
        ∂(volume : Measure (PAMTorus (1/r))).prod volume := by
  let e := torusUVDilation 1 r
  let μ : Measure (PAMTorus (1/r)) := volume
  let ν : Measure UnitTorus := volume
  let c := ENNReal.ofReal (r^4)
  let G (p : UnitTorus × UnitTorus) := unitCoarseDilatedPairTest ψ p * K p
  let e' : PAMTorus (1/r) ≃ᵐ UnitTorus := ⟨e.toEquiv,e.continuous.measurable,e.symm.continuous.measurable⟩
  have hP : MeasurePreserving (e'.prodCongr e') ((c • μ).prod (c • μ)) (ν.prod ν) :=
    (torusUVDilation_measurePreserving (L := 1) hr).prod (torusUVDilation_measurePreserving (L := 1) hr)
  have h := hP.integral_comp' G
  change (∫ p, G (e p.1,e p.2) ∂(c • μ).prod (c • μ)) = _ at h
  letI : IsFiniteMeasure (c • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hPP : (c • μ).prod (c • μ) = (c*c) • μ.prod μ := by
    ext S hS
    rw [Measure.prod_apply hS,lintegral_smul_measure,Measure.smul_apply,Measure.prod_apply hS]
    simp_rw [Measure.smul_apply,smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS),mul_assoc]
  rw [hPP] at h
  dsimp only [c] at h
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at h
  have hG (p : PAMTorus (1/r) × PAMTorus (1/r)) : G (e p.1,e p.2) = r⁻¹^2 * (ψ p * K (e p.1,e p.2)) := by
    simp only [G,unitCoarseDilatedPairTest,ContinuousMap.coe_mk,e,Homeomorph.symm_apply_apply,Prod.mk.eta,mul_assoc]
  simp_rw [hG] at h
  rw [integral_const_mul,← mul_assoc] at h
  rw [← h]
  have hrCoeff : r^4*r^4*r⁻¹^2 = r^6 := by field_simp [hr.ne']; ring
  rw [hrCoeff,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ by change r^6*(ψ p*K (e p.1,e p.2)) = _; ring)

end FixedMass
