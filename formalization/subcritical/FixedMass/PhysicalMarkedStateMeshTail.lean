import FixedMass.PhysicalMarkedStateMesh

/-! Bounded regional marked cells obey the starting-scale concentration
bound without a high-moment estimate on the marked operator. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedStateMeshTailUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_measure_physicalMarkedStatePairing_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hT : 0 ≤ T) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L : ℝ} [Fact (0 < (1:ℝ)/ρ)] [Fact (0 < (1:ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H n₀ τ : ℝ}, 0 < H → 1 ≤ n₀ → 0 ≤ τ →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let Z := centeredKernelStatistic μ (physicalMarkedStateCellPairing hm hρ hα U ψ univ)
      μ.real {ω | B*H*(Real.exp (-(γ*n₀))+n₀^4*(ρ/r)^2*Real.sqrt τ) < |Z ω|} ≤
        2*D*n₀^4*Real.exp (-τ) := by
  obtain ⟨M,γ,D,hM,hγ,hD,hReg⟩ := exists_regional_physicalMarkedState_cells (P := P) hm hδ hα hT
  obtain ⟨D₀,hD₀,hW⟩ := exists_coarseMeshWeight_scaled_sums_le
  let V := Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))
  let J := Real.sqrt (1+(3:ℝ)^6*D₀)
  let B := 1+M*D₀+D*M*V*J
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,γ,D,hB,hγ,hD,?_⟩
  intro N n hN φ W Binit ε r ρ L _ _ hBinit hε hr hρ hρr hHalf hπ hTime hNlo hNhi
    strength C₀ q hReach μ U hGap ψ H n₀ τ hH hn₀ hτ hψ Z
  let I := Fin 4 → Fin N
  let qRel := ρ/r
  let S := unitCoarseGridSource N
  let w (i : I) := H*qRel^4*coarseMeshWeight N r i
  let raw (i : I) := physicalMarkedStateCellPairing hm hρ hα U ψ (S i)
  let X (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := raw i ω/w i
  have hq : 0 < qRel := div_pos hρ hr
  have hw (i : I) : 0 < w i := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  obtain ⟨C,colour,Y,hC,hY,hInd,hMean,hError,hBound,hXI⟩ :=
    hReg hN φ W hBinit hε hr hρ hρr hHalf hπ hTime hNlo hNhi strength C₀ q hReach hGap ψ hH hn₀ hψ
  let e := M*Real.exp (-(γ*n₀))
  let σ := H*J*qRel^2
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hσ : 0 < σ := mul_pos (mul_pos hH hJ) (sq_pos_of_pos hq)
  have hMom (i : I) (p : ℕ) (hp : 0 < p) : eLpNorm (Y i) p μ ≤ ENNReal.ofReal (0+M*Real.sqrt p) := by
    have h := eLpNorm_le_of_ae_bound (p := (p:ℝ≥0∞)) (μ := μ) (hBound i)
    rw [measure_univ,ENNReal.one_rpow,one_mul] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp₁ : 1 ≤ Real.sqrt (p:ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ p from hp))
    simpa only [zero_add,mul_one] using mul_le_mul_of_nonneg_left hp₁ hM.le
  obtain ⟨hSum,hVar⟩ := hW hN hr hρ hρr hNlo hNhi
  have hW₁ : (∑ i, |w i|) ≤ H*D₀ := by
    calc
      _ = ∑ i,w i := Finset.sum_congr rfl fun i _ => abs_of_pos (hw i)
      _ = H*(qRel^4*(∑ i : I,coarseMeshWeight N r i)) := by simp only [w,Finset.mul_sum,mul_assoc]
      _ ≤ H*D₀ := mul_le_mul_of_nonneg_left hSum hH.le
  have hW₂ : (∑ i,(w i)^2) ≤ σ^2 := by
    have hJ₂ : J^2 = 1+(3:ℝ)^6*D₀ := Real.sq_sqrt (by positivity)
    have hPow (i : I) : (w i)^2 = (H^2*qRel^8)*(coarseMeshWeight N r i)^2 := by dsimp only [w]; ring
    calc
      _ = (H^2*qRel^8)*(∑ i : I,(coarseMeshWeight N r i)^2) := by simp only [hPow,Finset.mul_sum]
      _ = (H^2*qRel^4)*(qRel^4*(∑ i : I,(coarseMeshWeight N r i)^2)) := by ring
      _ ≤ (H^2*qRel^4)*((3:ℝ)^6*D₀) := mul_le_mul_of_nonneg_left hVar (by positivity)
      _ ≤ (H^2*qRel^4)*(1+(3:ℝ)^6*D₀) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by dsimp only [σ]; rw [mul_pow,mul_pow,hJ₂]; ring
  have hRare := rare_marked_approx_cells_tail_of_colour (P := μ) colour X Y hY hInd
    (le_rfl : (0:ℝ) ≤ 0) hM he hσ hτ hMom hMean hError w hw hW₂
  have hRawI (i : I) : Integrable (raw i) μ := ((hXI i).const_mul (w i)).congr
    (ae_of_all _ fun ω => mul_div_cancel₀ _ (hw i).ne')
  have hSplit (ω : Ω × (Fin n → UnitTorusCandidate)) :
      (∑ i,raw i ω) = physicalMarkedStateCellPairing hm hρ hα U ψ univ ω := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let F (p : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked K (U.operator p)
    simpa only [raw,physicalMarkedStateCellPairing,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
      using sum_physicalFullKernelCellPairing_partition ht F ψ S (measurableSet_unitCoarseGridSource N) hDis hCover ω
  have hSumI : (∫ ω,physicalMarkedStateCellPairing hm hρ hα U ψ univ ω ∂μ) = ∑ i,∫ ω,raw i ω ∂μ := by
    rw [← integral_congr_ae (ae_of_all μ hSplit),integral_finset_sum _ (fun i _ => hRawI i)]
  have hXraw (i : I) (ω) : w i*X i ω = raw i ω := mul_div_cancel₀ _ (hw i).ne'
  have hWeighted (ω : Ω × (Fin n → UnitTorusCandidate)) :
      (∑ i,w i*(X i ω-(∫ x,X i x ∂μ))) = Z ω := by
    simp only [mul_sub,Finset.sum_sub_distrib,hXraw,← integral_const_mul]
    simp only [hXraw,centeredKernelStatistic,Z,hSumI,hSplit]
  have hThreshold : (8*0+e)*(∑ i, |w i|)+((Fintype.card (Fin C):ℕ):ℝ)*(M*V*σ*Real.sqrt τ) ≤
      B*H*(Real.exp (-(γ*n₀))+n₀^4*qRel^2*Real.sqrt τ) := by
    rw [mul_zero,zero_add,Fintype.card_fin]
    have hMass := mul_le_mul_of_nonneg_left hW₁ he
    have hGauss := mul_le_mul_of_nonneg_right hC (show 0 ≤ M*V*σ*Real.sqrt τ by positivity)
    have h₁ : M*D₀ ≤ B := by dsimp only [B]; linarith only [show 0 ≤ D*M*V*J by positivity]
    have h₂ : D*M*V*J ≤ B := by dsimp only [B]; linarith only [show 0 ≤ M*D₀ by positivity]
    refine (add_le_add hMass hGauss).trans ?_
    calc
      _ = (M*D₀)*(H*Real.exp (-(γ*n₀)))+(D*M*V*J)*(H*(n₀^4*qRel^2*Real.sqrt τ)) := by
        dsimp only [e,σ]; ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans_eq (by ring)
  refine (measureReal_mono (fun ω hω => ?_)).trans (hRare.trans ?_)
  · change _ < |Z ω| at hω
    change _ < |∑ i,w i*(X i ω-(∫ x,X i x ∂μ))|
    rw [hWeighted]
    exact hThreshold.trans_lt hω
  · rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 2))
      (Real.exp_nonneg _)).trans_eq (by ring)

end FixedMass
