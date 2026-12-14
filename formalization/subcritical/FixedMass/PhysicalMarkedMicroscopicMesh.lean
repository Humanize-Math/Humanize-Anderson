import FixedMass.PhysicalMarkedStateMeshTail
import FixedMass.PhysicalMarkedInitialGaussianCells
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.RareMarkedRegionalShift

/-! At the empty physical schedule, regional concentration uses the
Gaussian marked fluctuation around the deterministic identity kernel. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedMicroscopicMeshFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalMarkedStateCellPairing_sub_identity
    {Ω : Type*} [MeasurableSpace Ω] {m ρ α : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) :
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let ht := mul_pos hα (sq_pos_of_pos hρ)
    physicalMarkedStateCellPairing hm hρ hα U ψ S ω -
      physicalFullKernelCellPairing ht (fun _ : Unit => (1:UnitTorusOperator)) ψ S () =
      physicalKernelSourceCellPairing (fun p : (UnitTorus × UnitTorus) × Ω =>
        (physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator p.2)-1) p.1).re) ψ S ω := by
  intro K ht
  let A := effectiveMarked K (U.operator ω)
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  have hI (J : UnitTorusOperator) : IntegrableOn
      (fun p => ψ p*(physicalHeatSmoothedKernel ht J p).re) (S ×ˢ univ) ν := by
    have hCont : Continuous (fun p => ψ p*(physicalHeatSmoothedKernel ht J p).re) :=
      ψ.continuous.mul (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht J))
    exact (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  change (∫ p in S ×ˢ univ, ψ p*(physicalHeatSmoothedKernel ht A p).re ∂ν)-
    (∫ p in S ×ˢ univ, ψ p*(physicalHeatSmoothedKernel ht (1:UnitTorusOperator) p).re ∂ν) = _
  rw [← integral_sub (hI A) (hI 1)]
  exact integral_congr_ae (ae_of_all _ fun p => by
    change ψ p*(physicalHeatSmoothedKernel ht A p).re-ψ p*(physicalHeatSmoothedKernel ht 1 p).re =
      ψ p*(physicalHeatSmoothedKernel ht (A-1) p).re
    rw [physicalHeatSmoothedKernel_sub_operator,Complex.sub_re,mul_sub])

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 3500 in
theorem UnitTorusMollifier.exists_measure_physicalMarkedMicroscopicStatePairing_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) {m δ α c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧ ∀ {N : ℕ}, 0 < N →
      ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r L strength C₀ : ℝ} [Fact (0 < (1:ℝ)/(c*ε))] [Fact (0 < (1:ℝ)/r)]
      (hBi : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hStrength : 0 < strength),
      ε < 1 → ε*(2*(φ.radius+3)) < 1 → Binit*c^2 ≤ 1/8 → |C₀| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ r → c*ε ≤ 1/2 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      (c*ε)/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ c*ε →
      ∀ (q : Fin 0 → ScreeningRadius) (ψ : C(UnitTorus × UnitTorus, ℝ)) {H n₀ τ : ℝ},
      0 < H → 1 ≤ n₀ → 0 ≤ τ →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBi strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      let Z := centeredKernelStatistic μ (physicalMarkedStateCellPairing hm (mul_pos hc hε) hα U ψ univ)
      let β := coupling strength ε+(c*ε)^2*|C₀|
      μ.real {ω | B*H*(Real.exp (-(γ*n₀))+n₀^4*((c*ε)/r)^2*β*Real.sqrt τ) < |Z ω|} ≤
        2*D*n₀^4*Real.exp (-τ) := by
  let T := φ.radius/c
  have hT : 0 ≤ T := div_nonneg φ.radius_nonneg hc.le
  obtain ⟨M,γ,D,hM,hγ,hD,hReg⟩ := exists_regional_physicalMarkedState_cells (P := P) hm hδ hα hT
  obtain ⟨A,hA,hMoment⟩ := φ.exists_integral_initialMarkedSourceCell_gaussian_pow_le hm hδ hδsmall hα hc
  obtain ⟨D₀,hD₀,hW⟩ := exists_coarseMeshWeight_scaled_sums_le
  let V := Real.sqrt (2*(rareMarkedCellVariance 1 : ℝ))
  let K₀ := Real.sqrt (1+(3:ℝ)^6*D₀)
  let B := 1+9*M*D₀+D*(1+A)*V*K₀
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,γ,D,hB,hγ,hD,?_⟩
  intro N hN W Binit ε r L strength C₀ _ _ hBi hε hr hStrength hε₁ hClear hSize hTerm hρr hHalf hπ hTime
    hNlo hNhi q ψ H n₀ τ hH hn₀ hτ hψ μ U Z β
  let ρ := c*ε
  have hρ : 0 < ρ := mul_pos hc hε
  let init := clampedScreeningInitial hBi strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let I := Fin 4 → Fin N
  let qRel := ρ/r
  let S := unitCoarseGridSource N
  let w (i : I) := H*qRel^4*coarseMeshWeight N r i
  let raw (i : I) := physicalMarkedStateCellPairing hm hρ hα U ψ (S i)
  let X (i : I) (ω : Ω × (Fin 0 → UnitTorusCandidate)) := raw i ω/w i
  let d (i : I) := physicalFullKernelCellPairing ht (fun _ : Unit => (1:UnitTorusOperator)) ψ (S i) ()/w i
  have hq : 0 < qRel := div_pos hρ hr
  have hw (i : I) : 0 < w i := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hReach : screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ := by
    dsimp only [screeningScheduleInputReach,T,ρ]
    have hSum : (∑ i : Fin 0,(q i).inputReach) = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [hSum,zero_add]
    exact (show ε*φ.radius = (φ.radius/c)*(c*ε) by
      rw [← mul_assoc,div_mul_cancel₀ _ hc.ne',mul_comm]).le
  have hGap (ω : Ω × (Fin 0 → UnitTorusCandidate)) : physicalScreeningGapAt m hm hρ δ (U.operator ω) := by
    change physicalScreeningGapAt m hm hρ δ ((physicalScreeningOnProduct m hm init q).operator ω)
    rw [physicalScreeningOnProduct_empty_operator,clampedScreeningInitial_operator_eq]
    exact physicalScreeningGapAt_between hm hρ hρ hδ le_rfl
      (le_mul_of_one_le_left (sq_nonneg ρ) (by linarith only [hδ])) _
      (physicalScreeningGapAt_of_initial_clamp hm hBi hε hc hδsmall hSize hTerm (φ.sample W ε ω.1))
  obtain ⟨C,colour,Y,hC,hY,hInd,hMean,hError,hBound,hXI⟩ :=
    hReg hN φ W hBi hε hr hρ hρr hHalf hπ hTime hNlo hNhi strength C₀ q hReach (.of_forall hGap) ψ hH hn₀ hψ
  let e := M*Real.exp (-(γ*n₀))
  let σ := H*K₀*qRel^2
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hβ : 0 < β := add_pos_of_pos_of_nonneg
    (div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))) (by positivity)
  have hMβ : 0 < (1+A)*β := by positivity
  have hXm (i : I) : Measurable (X i) :=
    (measurable_physicalMarkedStateCellPairing hm hρ hα U ψ (S i)).div_const _
  have hYI (i : I) : Integrable (Y i) μ := (integrable_const M).mono' (hY i).aestronglyMeasurable (hBound i)
  let K' (p : (UnitTorus × UnitTorus) × Ω) :=
    (physicalInitialMarkedCorrectionKernel hm hρ ht init p).re
  have hKm : Measurable K' := Complex.continuous_re.measurable.comp
    (measurable_physicalInitialMarkedCorrectionKernel hm hρ ht init)
  let w₀ := coarseMeshWeight N r
  let Q (i : I) (ω : Ω) := physicalKernelSourceCellPairing K' ψ (S i) ω/(qRel^4*w₀ i)
  have hQm (i : I) : Measurable (Q i) :=
    (measurable_physicalKernelSourceCellPairing K' hKm ψ (S i)).div_const _
  have hBase (i : I) (p : ℕ) (hp : 0 < p) :
      eLpNorm (Q i) p P ≤ ENNReal.ofReal (A*H*β*Real.sqrt p) := by
    have hS (i : I) : S i ⊆ Metric.closedBall (unitCoarseGridCentre N i) (ρ/2) :=
      (unitCoarseGridSource_subset_ball hN i).trans (Metric.closedBall_subset_closedBall
        (div_le_div_of_nonneg_right hNhi (by norm_num)))
    have hVol (i : I) : (volume : Measure UnitTorus).real (S i) ≤ ρ^4 := by
      have h := unitTorus_measureReal_closedBall_le (unitCoarseGridCentre N i) (show 0 ≤ ρ/2 by positivity)
      exact (measureReal_mono (hS i)).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
    have hw' : 0 < w₀ i := by dsimp only [w₀,coarseMeshWeight,coarsePolynomialWeight]; positivity
    have hTime' : 2*(α*ρ^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (mul_nonneg hα.le (sq_nonneg _))).trans hTime
    obtain ⟨hI,hMo⟩ := hMoment W hBi hε hStrength hε₁ hClear hSize hTerm (hHalf.trans (by norm_num)) hπ
      hTime' hr ψ (S i)
      (measurableSet_unitCoarseGridSource N i) (hVol i) hH.le hw'
      (fun x hx y => (hψ x y).trans (mul_le_mul_of_nonneg_left
        (coarsePolynomialWeight_le_coarseMeshWeight hN hr (hNhi.trans hρr) i hx) (by positivity))) p
    rw [← eLpNorm_norm]
    exact (eLpNorm_nonneg_nat_le_iff P (fun ω => norm_nonneg (Q i ω)) (by positivity) hp
      (by simpa only [Real.norm_eq_abs,abs_abs] using hI)).2
      (by simpa only [Real.norm_eq_abs,abs_abs] using hMo)
  have hShift (i : I) : (fun ω => X i ω-d i) = (fun ω => H⁻¹*Q i ω) ∘ Prod.fst := by
    funext ω
    have h := physicalMarkedStateCellPairing_sub_identity hm hρ hα U ψ (S i) ω
    dsimp only [X,d]
    rw [← sub_div,h]
    have hEq : physicalKernelSourceCellPairing
        (fun p : (UnitTorus × UnitTorus) × (Ω × (Fin 0 → UnitTorusCandidate)) =>
          (physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator p.2)-1) p.1).re) ψ (S i) ω =
        physicalKernelSourceCellPairing K' ψ (S i) ω.1 := by
      unfold physicalKernelSourceCellPairing
      exact integral_congr_ae (ae_of_all _ fun p => by
        dsimp only [K',physicalInitialMarkedCorrectionKernel]
        rw [show U.operator ω = init.operator ω.1 from physicalScreeningOnProduct_empty_operator hm init q ω])
    rw [hEq]
    dsimp only [w,Q,w₀,Function.comp_apply]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hMom (i : I) (p : ℕ) (hp : 0 < p) :
      eLpNorm (fun ω => X i ω-d i) p μ ≤ ENNReal.ofReal ((1+A)*β*Real.sqrt p) := by
    rw [hShift,eLpNorm_comp_measurePreserving ((hQm i).const_mul _).aestronglyMeasurable
      (measurePreserving_physicalScreeningProductLaw_fst P L q)]
    change eLpNorm (H⁻¹ • Q i) p P ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    refine (mul_le_mul_left' (hBase i p hp) _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hH.le)]
    apply ENNReal.ofReal_le_ofReal
    have hEq : H⁻¹*(A*H*β*Real.sqrt p) = A*(β*Real.sqrt p) := by field_simp [hH.ne']; ring
    exact hEq.le.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg hβ.le (Real.sqrt_nonneg _))).trans_eq (by ring))
  obtain ⟨hSum,hVar⟩ := hW hN hr hρ hρr hNlo hNhi
  have hW₁ : (∑ i, |w i|) ≤ H*D₀ := by
    calc
      _ = ∑ i,w i := Finset.sum_congr rfl fun i _ => abs_of_pos (hw i)
      _ = H*(qRel^4*(∑ i : I,coarseMeshWeight N r i)) := by simp only [w,Finset.mul_sum,mul_assoc]
      _ ≤ H*D₀ := mul_le_mul_of_nonneg_left hSum hH.le
  have hW₂ : (∑ i,(w i)^2) ≤ σ^2 := by
    have hK₂ : K₀^2 = 1+(3:ℝ)^6*D₀ := Real.sq_sqrt (by positivity)
    have hPow (i : I) : (w i)^2 = (H^2*qRel^8)*(coarseMeshWeight N r i)^2 := by dsimp only [w]; ring
    calc
      _ = (H^2*qRel^8)*(∑ i : I,(coarseMeshWeight N r i)^2) := by simp only [hPow,Finset.mul_sum]
      _ = (H^2*qRel^4)*(qRel^4*(∑ i : I,(coarseMeshWeight N r i)^2)) := by ring
      _ ≤ (H^2*qRel^4)*((3:ℝ)^6*D₀) := mul_le_mul_of_nonneg_left hVar (by positivity)
      _ ≤ (H^2*qRel^4)*(1+(3:ℝ)^6*D₀) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by dsimp only [σ]; rw [mul_pow,mul_pow,hK₂]; ring
  have hRare := rare_marked_approx_cells_tail_of_shifted_raw colour X Y d hXm hY hXI hYI hInd
    hMβ he hσ hτ hMom hMean hError w hw hW₂
  have hRawI (i : I) : Integrable (raw i) μ := ((hXI i).const_mul (w i)).congr
    (ae_of_all _ fun ω => mul_div_cancel₀ _ (hw i).ne')
  have hSplit (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
      (∑ i,raw i ω) = physicalMarkedStateCellPairing hm hρ hα U ψ univ ω := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN
    let F (p : Ω × (Fin 0 → UnitTorusCandidate)) := effectiveMarked K (U.operator p)
    simpa only [raw,physicalMarkedStateCellPairing,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
      using sum_physicalFullKernelCellPairing_partition ht F ψ S (measurableSet_unitCoarseGridSource N) hDis hCover ω
  have hSumI : (∫ ω,physicalMarkedStateCellPairing hm hρ hα U ψ univ ω ∂μ) = ∑ i,∫ ω,raw i ω ∂μ := by
    rw [← integral_congr_ae (ae_of_all μ hSplit),integral_finset_sum _ (fun i _ => hRawI i)]
  have hXraw (i : I) (ω : Ω × (Fin 0 → UnitTorusCandidate)) : w i*X i ω = raw i ω := mul_div_cancel₀ _ (hw i).ne'
  have hWeighted (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
      (∑ i,w i*(X i ω-(∫ x,X i x ∂μ))) = Z ω := by
    simp only [mul_sub,Finset.sum_sub_distrib,hXraw,← integral_const_mul]
    simp only [hXraw,centeredKernelStatistic,Z,hSumI,hSplit]
  have hThreshold : (9*e)*(∑ i, |w i|)+((Fintype.card (Fin C):ℕ):ℝ)*(((1+A)*β)*V*σ*Real.sqrt τ) ≤
      B*H*(Real.exp (-(γ*n₀))+n₀^4*qRel^2*β*Real.sqrt τ) := by
    rw [Fintype.card_fin]
    have hMass := mul_le_mul_of_nonneg_left hW₁ (by positivity : 0 ≤ 9*e)
    have hGauss := mul_le_mul_of_nonneg_right hC (show 0 ≤ ((1+A)*β)*V*σ*Real.sqrt τ by positivity)
    have h₁ : 9*M*D₀ ≤ B := by dsimp only [B]; linarith only [show 0 ≤ D*(1+A)*V*K₀ by positivity]
    have h₂ : D*(1+A)*V*K₀ ≤ B := by dsimp only [B]; linarith only [show 0 ≤ 9*M*D₀ by positivity]
    refine (add_le_add hMass hGauss).trans ?_
    calc
      _ = (9*M*D₀)*(H*Real.exp (-(γ*n₀)))+(D*(1+A)*V*K₀)*(H*(n₀^4*qRel^2*β*Real.sqrt τ)) := by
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
