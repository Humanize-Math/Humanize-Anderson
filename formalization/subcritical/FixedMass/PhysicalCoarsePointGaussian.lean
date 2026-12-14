import FixedMass.PhysicalCoarseGaussianTestBound
import FixedMass.PhysicalNonlinearPointTest
import FixedMass.PhysicalPointChernoff
import FixedMass.PhysicalContourGaussianTail
import FixedMass.PhysicalScreeningEmptySchedule

/-! Weighted point tests of the exact microscopic Gaussian linear
contribution on the full marked screening space. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integrable_exp_microscopicGaussianPairing
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) (ψ : C(UnitTorus, ℝ)) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s*microscopicGaussianPairing φ W ε g ψ ω)) P := by
  let F := ∫ x, ψ x • φ.test hε x
  have hLaw : MeasurePreserving (W.evaluate F) P (gaussianReal 0 (‖F‖^2).toNNReal) :=
    ⟨W.measurable_evaluate F,whiteNoise_eval_gaussianLaw W F⟩
  have hInt := (centeredGaussian_hasSubgaussianMGF (‖F‖^2).toNNReal).integrable_exp_mul (s*g)
  refine ((hLaw.integrable_comp hInt.aestronglyMeasurable).2 hInt).congr ?_
  filter_upwards [ae_integral_mollified_actual_noise_test W φ hε ψ] with ω hω
  simp only [comp_apply,microscopicGaussianPairing,hω,F,mul_assoc]

set_option maxHeartbeats 1300000 in
theorem physicalWeightedGaussianPoint_diagonal_dilation {r α : ℝ} [Fact (0 < (1:ℝ)/r)]
    (hr : 0 < r) (hα : 0 < α) (x y : UnitTorus) :
    let e := torusUVDilation 1 r
    let a (_ : Fin 1) := (1+dist (e.symm x) (e.symm y))^16
    let f (_ : Fin 1) := coarsePeriodicGaussianTest hα (e.symm x)
    let k (_ : Fin 1) := coarsePeriodicGaussianTest hα (e.symm y)
    let t := mul_pos hα (sq_pos_of_pos hr)
    diagonalTensorTest (fun j ↦ r⁻¹^2*a j)
      (fun j ↦ unitCoarseDilatedTest (f j)) (fun j ↦ unitCoarseDilatedTest (k j)) =
    diagonalTensorTest (fun _ : Fin 1 ↦ r^6*(1+dist x y/r)^16)
      (fun _ ↦ unitTorusRealHeatBump t x) (fun _ ↦ unitTorusRealHeatBump t y) := by
  intro e a f k t
  ext u
  have hDist : dist (e.symm x) (e.symm y) = dist x y/r := by
    apply (eq_div_iff hr.ne').2
    rw [mul_comm,← torusUVDilation_dist (L := 1) hr]
    change dist (e (e.symm x)) (e (e.symm y)) = dist x y
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have hH (z : UnitTorus) :
      compactTorusHeat4 1 (α*r^2) (z-u) =
        r⁻¹^4*compactTorusHeat4 (1/r) α (e.symm u-e.symm z) := by
    rw [mul_comm α,← e.apply_symm_apply z,← e.apply_symm_apply u,← torusUVDilation_sub,
      torusUVDilation_heat hr,show e.symm z-e.symm u = -(e.symm u-e.symm z) by abel,
      compactTorusHeat4_even,e.symm_apply_apply,e.symm_apply_apply]
  simp only [diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk,Fin.sum_univ_one]
  change r⁻¹^2*(1+dist (e.symm x) (e.symm y))^16*
      compactTorusHeat4 (1/r) α (e.symm u-e.symm x)*compactTorusHeat4 (1/r) α (e.symm u-e.symm y) =
    r^6*(1+dist x y/r)^16*compactTorusHeat4 1 (α*r^2) (x-u)*compactTorusHeat4 1 (α*r^2) (y-u)
  rw [hDist,hH x,hH y]
  have hR : r^6*(r⁻¹^4*r⁻¹^4) = r⁻¹^2 := by field_simp [hr.ne'] <;> ring
  rw [← hR]
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem exists_measure_physicalWeightedGaussianLinearPoint_tail
    {α strength : ℝ} (hα : 0 < α) :
    ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r ε z : ℝ} (hr : 0 < r), 2*Real.sqrt α ≤ 1/r → 0 < ε → ε < 1 → 0 < z →
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius) (x y : UnitTorus),
      let L := logCutoff ε
      let μ := physicalScreeningProductLaw P L q
      let t := mul_pos hα (sq_pos_of_pos hr)
      let ψ := diagonalTensorTest (fun _ : Fin 1 ↦ r^6*(1+dist x y/r)^16)
        (fun _ ↦ unitTorusRealHeatBump t x) (fun _ ↦ unitTorusRealHeatBump t y)
      let Z (p : Ω × (Fin n → UnitTorusCandidate)) :=
        microscopicGaussianPairing φ W ε (coupling strength ε) ψ p.1
      μ.real {ω | z/4 < |Z ω|} ≤ 2*Real.exp (-(c*L*z^2)) := by
  obtain ⟨B,hB,hMGF⟩ := exists_normalized_microscopicGaussianPairing_weighted_heatPair_log_mgf_le hα hα
  let K := strength^2*B/2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let θ := 1/(16*(1+K))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  refine ⟨θ/16,by positivity,?_⟩
  intro Ω _ P _ φ W r ε z hr hPer hε hε₁ hz n q x y L μ t ψ Z
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let e := torusUVDilation 1 r
  let Y := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
  have hI (a : ℝ) : Integrable (fun ω ↦ Real.exp (a*Y ω)) P :=
    integrable_exp_microscopicGaussianPairing φ W hε (coupling strength ε) ψ a
  have hLaw := measurePreserving_physicalScreeningProductLaw_fst P L q
  have hInt (a : ℝ) : Integrable (fun ω ↦ Real.exp (a*Z ω)) μ :=
    (hLaw.integrable_comp (hI a).aestronglyMeasurable).2 (hI a)
  have hM (a : ℝ) : mgf Z μ a = mgf Y P a := by
    change (∫ ω, Real.exp (a*Y ω.1) ∂μ) = ∫ ω, Real.exp (a*Y ω) ∂P
    calc
      _ = ∫ ω, Real.exp (a*Y ω) ∂Measure.map Prod.fst μ :=
        (integral_map hLaw.measurable.aemeasurable
          (by rw [hLaw.map_eq]; exact (hI a).aestronglyMeasurable)).symm
      _ = _ := by rw [hLaw.map_eq]
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hMGF' (a : ℝ) : Real.log (mgf Z μ (a*L*z)) ≤ (K*a^2)*(L*z^2) := by
    rw [hM,← div_le_iff₀ (mul_pos hL (sq_pos_of_pos hz))]
    have h := hMGF φ W hr hPer hε hε₁ hz
      (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩) (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩)
      a strength (e.symm x) (e.symm y)
    dsimp only at h
    rw [physicalWeightedGaussianPoint_diagonal_dilation hr hα x y] at h
    exact h.trans_eq (by dsimp only [K]; ring)
  apply (measureReal_mono (s₂ := {ω | z/8 ≤ |Z ω|}) ?_).trans
  · exact (measureReal_abs_ge_point_of_two_cgf Z hK hL hz hInt (hMGF' θ) (hMGF' (-θ))).trans_eq
      (by congr 2; ring)
  · intro ω hω
    change z/4 < |Z ω| at hω
    change z/8 ≤ |Z ω|
    linarith only [hω,hz]

end FixedMass
