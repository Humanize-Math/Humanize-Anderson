import FixedMass.PhysicalCoarsePointCovarianceTest
import FixedMass.PhysicalCoarseLinearLimit
import FixedMass.PhysicalPointChernoff
import FixedMass.PhysicalHeatKernelMagnitude

/-! Weighted point-test concentration for the actual screened field
at the mesoscopic cutoff, with the same constant-mode covariance mass. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integrable_and_exp_centered_physicalFullKernelCellPairing
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {B : ℝ}
    (hBound : ∀ᵐ ω ∂μ, ∀ u v : UnitTorus, ‖physicalHeatSmoothedKernel ht (V ω) (u,v)‖ ≤ B) :
    Integrable (physicalFullKernelCellPairing ht V ψ univ) μ ∧
      ∀ s, Integrable (fun ω ↦ Real.exp (s*centeredKernelStatistic μ
        (physicalFullKernelCellPairing ht V ψ univ) ω)) μ := by
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  let F := physicalFullKernelCellPairing ht V ψ univ
  let c := ∫ ω, F ω ∂μ
  have hF : Measurable F := measurable_physicalFullKernelCellPairing ht V hV ψ univ
  have hFbound : ∀ᵐ ω ∂μ, |F ω| ≤ ‖ψ‖*B := by
    filter_upwards [hBound] with ω hω
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun z ↦ ψ z*(physicalHeatSmoothedKernel ht (V ω) z).re)
      (C := ‖ψ‖*B) (ae_of_all _ fun z ↦ by
        rw [norm_mul,Real.norm_eq_abs ((physicalHeatSmoothedKernel ht (V ω) z).re)]
        exact mul_le_mul (ψ.norm_coe_le_norm z) ((Complex.abs_re_le_norm _).trans (hω z.1 z.2))
          (abs_nonneg _) (norm_nonneg _))
    simpa only [F,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,
      Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h
  refine ⟨(integrable_const (‖ψ‖*B)).mono' hF.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hFbound),?_⟩
  intro s
  refine integrable_exp_mul_of_ae_abs_bound (B := ‖ψ‖*B+|c|) (hF.sub_const c).aemeasurable ?_ s
  filter_upwards [hFbound] with ω hω
  exact (abs_sub _ _).trans (add_le_add_right hω _)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_measure_physicalClippedPointHeatTensor_tail_uniform
    {mass δ α strength H C₀ τ T : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hτ : 0 < τ) (hT : 0 < T) (hk₀ : 1 ≤ k₀) :
    ∃ c > 0, ∀
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (hPeriod : ∀ᶠ i in l, 2*Real.sqrt (4*T) ≤ 1/r i)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
      ∀ {c₀ : ℝ} (_ : 0 < c₀)
      (s t : I → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hTime : ∀ᶠ i in l, s i ∈ Icc τ T ∧ t i ∈ Icc τ T)
      (y : I → UnitTorus),
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let hαt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (hαt i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (μ i) (X i) (X i)‖ ≤ C₀) →
    ∀ᶠ i in l,
      let ψ := physicalClippedPointHeatTensor (hr i) (hs i) (ht i) (y i)
      let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hαt i) (V i) ψ univ)
      (μ i).real {ω | z i/8 ≤ |Z ω|} ≤ 2*Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨A,D,hA,hD,hψ⟩ := exists_physicalClippedPointHeatTensor_covariance_test hτ hT
  let K := Real.exp 1*(2*(Real.sqrt (D*C₀+1)+1)^2+(Fintype.card CoarseColour:ℝ)+1)/2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let θ := 1/(16*(1+K))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  refine ⟨θ/16,by positivity,?_⟩
  intro Ω _ P _ I l φ W L r ε B C z hL₀ hL hr hB hScales hPeriod N q
  intro c₀ hc₀ s t hs ht hTime y ρ hρ μ U V hαt X hReach hGap hRough hCov
  let ψ (i : I) := physicalClippedPointHeatTensor (hr i) (hs i) (ht i) (y i)
  let Z (i : I) := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hαt i) (V i) (ψ i) univ)
  have hTest : ∀ᶠ i in l, (∀ a b, ‖ψ i (a,b)‖ ≤ (A/(r i)^2)*coarsePolynomialWeight (r i) a) ∧
      ‖ψ i‖ ≤ A/(r i)^2 ∧
      (∀ ζ : Fin 3 → UnitTorus,
        (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ i) univ x ζ - ψ i (x,x)^2|) ≤
          (A/r i)*uvVertexDiameter (Fin.cons 0 ζ)) ∧ (∫ x : UnitTorus, ψ i (x,x)^2) ≤ D := by
    filter_upwards [hPeriod,hTime] with i hPer hT'
    letI : Fact (0 < (1:ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
    exact hψ (hr i) hPer hT'.1 hT'.2 (y i)
  have hMGF (a : ℝ) : ∀ᶠ i in l,
      Real.log (mgf (Z i) (μ i) (a*L i*z i)) / (L i*(z i)^2) ≤ K*a^2 := by
    have h := (physical_coarse_linear_mgf_analysis hMass hδ hα hc₀ hstrength hA hH hk₀
      φ W L r ε B C z hL₀ hL hr hB hScales N q ψ (hTest.mono (fun _ hi ↦
        ⟨hi.1,hi.2.1,hi.2.2.1⟩)) a hReach hGap hRough).2 hC₀ hD hCov
          (hTest.mono (fun _ hi ↦ hi.2.2.2))
    refine h.mono (fun i hi ↦ hi.trans_eq ?_)
    dsimp only [K]
    ring
  obtain ⟨M,hM,hMag⟩ := exists_physicalHeatKernel_magnitude hMass hδ hα
  have hRatio := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hL
  have hPi := (hRatio.const_mul (2*Real.pi)).eventually_le_const
    (by rw [mul_zero]; norm_num : (2*Real.pi)*0 < 1)
  have hSmall := ((hRatio.pow 2).const_mul (4*α)).eventually_le_const
    (by rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; norm_num : (4*α)*0^2 < 1)
  filter_upwards [hMGF θ,hMGF (-θ),hScales,hGap,hPi,hSmall,
    hRatio.eventually_le_const (show (0:ℝ) < 1 from zero_lt_one)] with i hiPos hiNeg hi hiGap hiPi hiSmall hiRatio
  letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P (L i) (q i)
  have hρ' : ρ i ≤ (L i)^(-20:ℝ) :=
    mul_le_of_le_one_right (Real.rpow_nonneg (hL₀ i).le _) hi.1
  have hI : ∀ w, Integrable (fun ω ↦ Real.exp (w*Z i ω)) (μ i) := by
    refine (integrable_and_exp_centered_physicalFullKernelCellPairing (hαt i) (V i)
      (fun f ↦ ((U i).measurable_effectiveAction mass ((ρ i)^2) hMass (pow_pos (hρ i) 2) f).fst)
      (ψ i) (B := M*(ρ i)⁻¹^6) ?_).2
    filter_upwards [hiGap] with ω hω
    have hπρ := (mul_le_mul_of_nonneg_left hρ' (by positivity : 0 ≤ 2*Real.pi)).trans hiPi
    have hStep : 4*(α*(ρ i)^2) ≤ 1 := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ i).le hρ' 2)
        (show 0 ≤ 4*α by positivity)).trans hiSmall
    intro u v
    exact (hMag (hρ i) (hρ'.trans hiRatio) hπρ hStep (U i) ω hω u v).1
  have hz : 0 < z i := hi.2.2.1
  have hScale : 0 < L i*(z i)^2 := mul_pos (hL₀ i) (sq_pos_of_pos hz)
  have h := measureReal_abs_ge_point_of_two_cgf (Z i) hK (hL₀ i) hz hI
    ((div_le_iff₀ hScale).mp hiPos) ((div_le_iff₀ hScale).mp hiNeg)
  exact h.trans_eq (by congr 2; ring)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_measure_physicalClippedPointHeatTensor_tail
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {mass δ α strength H C₀ τ T : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hτ : 0 < τ) (hT : 0 < T) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (hPeriod : ∀ᶠ i in l, 2*Real.sqrt (4*T) ≤ 1/r i)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius) :
    ∃ c > 0, ∀ {c₀ : ℝ} (_ : 0 < c₀)
      (s t : I → ℝ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
      (hTime : ∀ᶠ i in l, s i ∈ Icc τ T ∧ t i ∈ Icc τ T)
      (y : I → UnitTorus),
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let hαt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (hαt i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (μ i) (X i) (X i)‖ ≤ C₀) →
    ∀ᶠ i in l,
      let ψ := physicalClippedPointHeatTensor (hr i) (hs i) (ht i) (y i)
      let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hαt i) (V i) ψ univ)
      (μ i).real {ω | z i/8 ≤ |Z ω|} ≤ 2*Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨c,hc,h⟩ := exists_eventually_measure_physicalClippedPointHeatTensor_tail_uniform
    hMass hδ hα hstrength hH hC₀ hτ hT hk₀
  exact ⟨c,hc,h φ W L r ε B C z hL₀ hL hr hB hScales hPeriod N q⟩

end FixedMass
