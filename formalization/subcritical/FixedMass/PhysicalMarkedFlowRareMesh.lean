import FixedMass.PhysicalMarkedFlowRareRegional
import FixedMass.RareMarkedRegionalRate
import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.PhysicalInitialQuadraticPairing

/-! The continuous marked increment on the actual Gaussian–Poisson
prefix. The spatial weights have bounded mass and square mass of order
four in the radius ratio. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedFlowRareMeshFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalMarkedFlowPairing_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)] [Fact (0 < (1 : ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H n₀ τ : ℝ}, 0 < H → 1 ≤ n₀ → 0 ≤ τ →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let Z := centeredKernelStatistic μ (physicalMarkedFlowCellPairing hm hρ hα U ψ univ)
      μ.real {ω | B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*(ρ/r)^2*Real.sqrt (τ/L)) < |Z ω|} ≤
        2*D*n₀^4*Real.exp (-τ) := by
  obtain ⟨B₀,γ,D,hB₀,hγ,hD,hReg⟩ := exists_regional_physicalMarkedFlow_rare_cells (P := P)
    hm hδ hα hα' hc hA hz₁ hT
  obtain ⟨D₀,hD₀,hW⟩ := exists_coarseMeshWeight_scaled_sums_le
  let V₁ := Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))
  let J := Real.sqrt (1+(3:ℝ)^6*D₀)
  let B := 1+8*B₀*D₀+B₀*D₀+D*B₀*V₁*J
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hV₁ : 0 ≤ V₁ := Real.sqrt_nonneg _
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,γ,D,hB,hγ,hD,?_⟩
  intro N n hN φ W Binit ε r ρ L z₀ _ _ hBinit hε hr hρ hL hz₀ hzUpper hρr hHalf hπ hTime
    hNlo hNhi strength C₀ q hReach μ U hGap ht K V hTail ψ H n₀ τ hH hn₀ hτ hψ Z
  let I := Fin 4 → Fin N
  let qRel := ρ/r
  let S := unitCoarseGridSource N
  let w (i : I) := H*qRel^4*coarseMeshWeight N r i
  let raw (i : I) := physicalMarkedFlowCellPairing hm hρ hα U ψ (S i)
  let X (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := raw i ω/w i
  have hq : 0 < qRel := div_pos hρ hr
  have hw (i : I) : 0 < w i := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  obtain ⟨C,colour,Y,hC,hY,hInd,hMean,hError,hMom,hXI⟩ :=
    hReg hN φ W hBinit hε hr hρ hL hz₀ hzUpper hρr hHalf hπ hTime hNlo hNhi strength C₀ q hReach hGap hTail
      ψ hH hn₀ hψ
  let M := B₀/Real.sqrt L
  let σ := H*J*qRel^2
  let e := B₀*Real.exp (-(γ*n₀))
  have hM : 0 < M := div_pos hB₀ (Real.sqrt_pos.mpr hL)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  obtain ⟨hSum,hVar⟩ := hW hN hr hρ hρr hNlo hNhi
  have hW₁ : (∑ i, |w i|) ≤ H*D₀ := by
    have hAbs (i : I) := abs_of_pos (hw i)
    calc
      _ = ∑ i,w i := Finset.sum_congr rfl fun i _ => hAbs i
      _ = H*(qRel^4*(∑ i : I,coarseMeshWeight N r i)) := by simp only [w,Finset.mul_sum,mul_assoc]
      _ ≤ H*D₀ := mul_le_mul_of_nonneg_left hSum hH.le
  have hW₂ : (∑ i,(w i)^2) ≤ σ^2 := by
    have hJ₂ : J^2 = 1+(3:ℝ)^6*D₀ := Real.sq_sqrt (by positivity)
    have hPow (i : I) : (w i)^2 = (H^2*qRel^8)*(coarseMeshWeight N r i)^2 := by dsimp only [w]; ring
    calc
      _ = (H^2*qRel^8)*(∑ i : I, (coarseMeshWeight N r i)^2) := by simp only [hPow,Finset.mul_sum]
      _ = (H^2*qRel^4)*(qRel^4*(∑ i : I, (coarseMeshWeight N r i)^2)) := by ring
      _ ≤ (H^2*qRel^4)*((3:ℝ)^6*D₀) := mul_le_mul_of_nonneg_left hVar (by positivity)
      _ ≤ (H^2*qRel^4)*J^2 :=
        mul_le_mul_of_nonneg_left (by rw [hJ₂]; exact le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by dsimp only [σ]; ring
  have hRare := rare_marked_approx_cells_tail_of_colour (P := μ) colour X Y hY hInd
    (mul_nonneg hB₀.le hz₀) hM he hσ hτ hMom hMean hError w hw hW₂
  have hRawI (i : I) : Integrable (raw i) μ := ((hXI i).const_mul (w i)).congr
    (ae_of_all _ fun ω => mul_div_cancel₀ _ (hw i).ne')
  let F (p : (UnitTorus × UnitTorus) × (Ω × (Fin n → UnitTorusCandidate))) :=
    physicalMarkedFlowKernel ht m ρ α (V p.2) (effectiveMarked K (U.operator p.2)) p.1.1 p.1.2
  have hSplit : (fun ω => ∑ i, raw i ω) =ᵐ[μ] physicalMarkedFlowCellPairing hm hρ hα U ψ univ := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN
    filter_upwards [hGap] with ω hω
    exact sum_physicalKernelSourceCellPairing_eq_full F ψ S
      (measurableSet_unitCoarseGridSource N) hDis hCover ω
      (continuous_physicalMarkedFlowKernel_of_gap hm hδ hρ hα hα' U ω hω)
  have hSumI : (∫ ω, physicalMarkedFlowCellPairing hm hρ hα U ψ univ ω ∂μ) = ∑ i, ∫ ω,raw i ω ∂μ := by
    rw [← integral_congr_ae hSplit,integral_finset_sum _ (fun i _ => hRawI i)]
  have hXraw (i : I) (ω) : w i*X i ω = raw i ω := mul_div_cancel₀ _ (hw i).ne'
  have hWeighted : (fun ω => ∑ i, w i*(X i ω-(∫ x,X i x ∂μ))) =ᵐ[μ] Z := by
    filter_upwards [hSplit] with ω hω
    simp only [mul_sub,Finset.sum_sub_distrib,hXraw,← integral_const_mul]
    simp only [hXraw,centeredKernelStatistic,Z,hSumI]
    rw [hω]
  have hSqrt : Real.sqrt τ/Real.sqrt L = Real.sqrt (τ/L) := (Real.sqrt_div hτ _).symm
  have hMass := mul_le_mul_of_nonneg_left hW₁ (show 0 ≤ 8*(B₀*z₀)+e by positivity)
  have hGauss : (C:ℝ)*(M*V₁*σ*Real.sqrt τ) ≤ (D*B₀*V₁*J)*H*(n₀^4*qRel^2*Real.sqrt (τ/L)) := by
    refine (mul_le_mul_of_nonneg_right hC (show 0 ≤ M*V₁*σ*Real.sqrt τ by positivity)).trans_eq ?_
    dsimp only [M,σ]
    rw [← hSqrt]
    ring
  have hCoef₁ : 8*B₀*D₀ ≤ B := by dsimp only [B]; linarith only [mul_nonneg hB₀.le hD₀,show 0 ≤ D*B₀*V₁*J by positivity]
  have hCoef₂ : B₀*D₀ ≤ B := by dsimp only [B]; linarith only [mul_nonneg hB₀.le hD₀,show 0 ≤ D*B₀*V₁*J by positivity]
  have hCoef₃ : D*B₀*V₁*J ≤ B := by dsimp only [B]; linarith only [mul_nonneg hB₀.le hD₀]
  have hThreshold : (8*(B₀*z₀)+e)*(∑ i, |w i|)+((Fintype.card (Fin C):ℕ):ℝ)*(M*V₁*σ*Real.sqrt τ) ≤
      B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*qRel^2*Real.sqrt (τ/L)) := by
    rw [Fintype.card_fin]
    refine (add_le_add hMass hGauss).trans ?_
    have h₀ := mul_le_mul_of_nonneg_right hCoef₁ (show 0 ≤ H*z₀ by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hCoef₂ (show 0 ≤ H*Real.exp (-(γ*n₀)) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hCoef₃ (show 0 ≤ H*(n₀^4*qRel^2*Real.sqrt (τ/L)) by positivity)
    calc
      _ = (8*B₀*D₀)*(H*z₀)+(B₀*D₀)*(H*Real.exp (-(γ*n₀)))+
          (D*B₀*V₁*J)*(H*(n₀^4*qRel^2*Real.sqrt (τ/L))) := by dsimp only [e]; ring
      _ ≤ _ := (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)
  have hSub : {ω | B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*qRel^2*Real.sqrt (τ/L)) < |Z ω|}
      ≤ᵐ[μ] {ω | (8*(B₀*z₀)+e)*(∑ i, |w i|)+((Fintype.card (Fin C):ℕ):ℝ)*(M*V₁*σ*Real.sqrt τ) <
        |∑ i,w i*(X i ω-(∫ x,X i x ∂μ))|} := by
    filter_upwards [hWeighted] with ω hω hEvent
    change _ < |Z ω| at hEvent
    change _ < |∑ i,w i*(X i ω-(∫ x,X i x ∂μ))|
    rw [hω]
    exact hThreshold.trans_lt hEvent
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSub)).trans (hRare.trans ?_)
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2))
    (Real.exp_nonneg _)).trans_eq (by ring)

end FixedMass
