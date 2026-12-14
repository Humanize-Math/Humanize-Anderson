import FixedMass.PhysicalMarkedTestedFlow
import FixedMass.PhysicalMarkedFlowDeterministic
import FixedMass.RareMarkedTimeTail

/-! The tested marked increment over a genuine screening interval has
the logarithmic colour tail, after integration in the physical clock. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Interval Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedFlowIntervalFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalMarkedFlow_exists_mesh {ρ : ℝ} (hρ : 0 < ρ) (hHalf : ρ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ρ/2 ≤ 1/(N:ℝ) ∧ 1/(N:ℝ) ≤ ρ := by
  let N := ⌈1/ρ⌉₊
  have hNlo : 1/ρ ≤ (N:ℝ) := Nat.le_ceil _
  have hN : 0 < N := by
    exact_mod_cast (one_div_pos.mpr hρ).trans_le hNlo
  have hN' : (N:ℝ) < 1/ρ+1 := Nat.ceil_lt_add_one (one_div_nonneg.mpr hρ.le)
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h₂ : (N:ℝ) ≤ 2/ρ := by
    refine hN'.le.trans ?_
    apply (le_div_iff₀ hρ).2
    rw [add_mul,one_div_mul_cancel hρ.ne',one_mul]
    linarith only [hHalf]
  refine ⟨N,hN,(le_div_iff₀ hN₀).2 ?_,(div_le_iff₀ hN₀).2 ?_⟩
  · have hh := (le_div_iff₀ hρ).1 h₂
    nlinarith only [hh]
  · have hh := (div_le_iff₀ hρ).1 hNlo
    simpa only [mul_comm] using hh

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3500 in
theorem exists_measure_physicalMarkedTestedClockIncrement_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧
      ∀ {I : Type*} [Fintype I] {n : ℕ}
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r r₀ L z₀ a b : ℝ} [Fact (0 < (1 : ℝ)/r)]
      (hBi : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hr₀ : 0 < r₀) (hL : 0 < L)
      (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁) (hab : a ≤ b)
      (strength C₀ : ℝ) (q : Fin n → ScreeningRadius)
      (w : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBi strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      let ρ (v : ℝ) := r₀*Real.exp v
      let hρ (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let ψ (v : ℝ) := physicalResidualTensorTest w f k s t (α*cutoffTime r₀ v)
      let F := physicalMixedHeatTensorFunctional w f k s t hs ht
      let J (v : ℝ) (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ v) (U.operator ω)
      let Z := centeredKernelStatistic μ (fun ω => F (J b ω)-F (J a ω))
      (∀ v ∈ Icc a b, ρ v ≤ r ∧ ρ v ≤ 1/2 ∧ 2*Real.pi*ρ v ≤ 1 ∧ 4*(α*(ρ v)^2) ≤ 1 ∧
        screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ v) →
      (∀ᵐ ω ∂μ, ∀ v ∈ Icc a b, physicalScreeningGapAt m hm (hρ v) δ (U.operator ω)) →
      (∀ v ∈ Icc a b, ∀ i, α*cutoffTime r₀ v ≤ s i ∧ α*cutoffTime r₀ v ≤ t i) →
      (∀ v ∈ Icc a b, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hρ v))) (ρ v) z
          (effectivePotential (cutoffGreen m ((ρ v)^2) hm (pow_pos (hρ v) 2)) ∘ U.operator) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ {H n₀ τ e : ℝ}, 0 < H → 1 ≤ n₀ → 0 ≤ τ → 0 < e →
      (∀ v ∈ Icc a b, ∀ x y, ‖ψ v (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      μ.real {ω | (b-a)*(B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*(ρ b/r)^2*Real.sqrt (τ/L)))+e < |Z ω|} ≤
        (b-a)*H*D*n₀^4*Real.exp (-τ)/e := by
  obtain ⟨B,γ,D₀,hB,hγ,hD₀,hTail⟩ := exists_measure_physicalMarkedFlowPairing_abs_gt_le (P := P)
    hm hδ hα hα' hc hA hz₁ hT
  obtain ⟨B₀,hB₀,hBound⟩ := exists_abs_physicalMarkedFlowCellPairing_univ_le hm hδ hα hα'
  refine ⟨B,γ,4*B₀*D₀,hB,hγ,by positivity,?_⟩
  intro I _ n φ W Binit ε r r₀ L z₀ a b _ hBi hε hr hr₀ hL hz₀ hz hab
    strength C₀ q w f k s t hs ht μ U ρ hρ ψ F J Z hGeo hGap hTimes hRough H n₀ τ e hH hn₀ hτ he hψ
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))⟩
  let X (z : ℝ × (Ω × (Fin n → UnitTorusCandidate))) := F (physicalMarkedClockFlowOperator hm hr₀ U z.1 z.2)
  let EX (v : ℝ) := ∫ ω,X (v,ω) ∂μ
  let Y (z : ℝ × (Ω × (Fin n → UnitTorusCandidate))) := X z-EX z.1
  let M := 2*B₀*H
  let h := B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*(ρ b/r)^2*Real.sqrt (τ/L))
  have hXm : Measurable X := measurable_physicalMixedHeatTensor_of_measurable_apply _
    (measurable_physicalMarkedClockFlowOperator_apply hm hr₀ U) w f k s t hs ht
  have hEXm : Measurable EX := hXm.stronglyMeasurable.integral_prod_right'.measurable
  have hYm : Measurable Y := hXm.sub (hEXm.comp measurable_fst)
  have hPoint (v : ℝ) (hv : v ∈ Icc a b) (ω)
      (hω : physicalScreeningGapAt m hm (hρ v) δ (U.operator ω)) :
      physicalMarkedFlowCellPairing hm (hρ v) hα U (ψ v) univ ω = X (v,ω) :=
    physicalMarkedFlowCellPairing_tensor_clock_eq hm hδ hr₀ hα (by linarith only [hα']) U ω v w f k s t
      (fun i => (hTimes v hv i).1) (fun i => (hTimes v hv i).2) hω
  have hXBound : ∀ᵐ ω ∂μ, ∀ v ∈ Icc a b, ‖X (v,ω)‖ ≤ B₀*H := by
    filter_upwards [hGap] with ω hω
    intro v hv
    letI : Fact (0 < (1:ℝ)/ρ v) := ⟨one_div_pos.mpr (hρ v)⟩
    rw [Real.norm_eq_abs,← hPoint v hv ω (hω v hv)]
    exact hBound hr (hρ v) (hGeo v hv).2.1 (hGeo v hv).2.2.1 (hGeo v hv).2.2.2.1 U ω (hω v hv) (ψ v) hH.le (hψ v hv)
  have hEXBound (v : ℝ) (hv : v ∈ Icc a b) : ‖EX v‖ ≤ B₀*H := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => X (v,ω))
      (hXBound.mono fun ω hω => hω v hv)
    simpa only [EX,measureReal_univ_eq_one,mul_one] using h
  have hYBound : ∀ᵐ ω ∂μ, ∀ v ∈ Icc a b, ‖Y (v,ω)‖ ≤ M := by
    filter_upwards [hXBound] with ω hω
    intro v hv
    exact ((norm_sub_le _ _).trans (add_le_add (hω v hv) (hEXBound v hv))).trans_eq (by dsimp only [M]; ring)
  have hν : ∀ᵐ v ∂ν, v ∈ Ioc a b := ae_restrict_mem (μ := volume) measurableSet_Ioc
  have hνprod : ∀ᵐ z ∂ν.prod μ, z.1 ∈ Icc a b :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae (hν.mono fun _ hv => Ioc_subset_Icc_self hv)
  have hXI : Integrable X (ν.prod μ) := (integrable_const (B₀*H)).mono' hXm.aestronglyMeasurable (by
    filter_upwards [hνprod,(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hXBound] with z hz hz'
    exact hz' z.1 hz)
  have hYI : Integrable Y (ν.prod μ) := (integrable_const M).mono' hYm.aestronglyMeasurable (by
    filter_upwards [hνprod,(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hYBound] with z hz hz'
    exact hz' z.1 hz)
  have hMarginal : ∀ᵐ v ∂ν, μ.real {ω | h < |Y (v,ω)|} ≤ 2*D₀*n₀^4*Real.exp (-τ) := by
    filter_upwards [hν] with v hv'
    have hv := Ioc_subset_Icc_self hv'
    obtain ⟨N,hN,hNlo,hNhi⟩ := physicalMarkedFlow_exists_mesh (hρ v) ((hGeo v hv).2.1.trans (by norm_num))
    letI : Fact (0 < (1:ℝ)/ρ v) := ⟨one_div_pos.mpr (hρ v)⟩
    have hGap' := hGap.mono fun ω hω => hω v hv
    have hT := hTail hN φ W hBi hε hr (hρ v) hL hz₀ hz (hGeo v hv).1 (hGeo v hv).2.1 (hGeo v hv).2.2.1
      (hGeo v hv).2.2.2.1 hNlo hNhi strength C₀ q (hGeo v hv).2.2.2.2 hGap' (hRough v hv)
      (ψ v) hH hn₀ hτ (hψ v hv)
    have hEq : physicalMarkedFlowCellPairing hm (hρ v) hα U (ψ v) univ =ᵐ[μ] fun ω => X (v,ω) :=
      hGap'.mono fun ω hω => hPoint v hv ω hω
    have hCenter : centeredKernelStatistic μ (physicalMarkedFlowCellPairing hm (hρ v) hα U (ψ v) univ) =ᵐ[μ]
        fun ω => Y (v,ω) := hEq.mono fun ω hω => by dsimp only [centeredKernelStatistic,Y,EX]; rw [hω,integral_congr_ae hEq]
    have hρ' : ρ v ≤ ρ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hr₀.le
    have hSq := pow_le_pow_left₀ (div_nonneg (hρ v).le hr.le) (div_le_div_of_nonneg_right hρ' hr.le) 2
    have hCut : B*H*(z₀+Real.exp (-(γ*n₀))+(n₀^4)*(ρ v/r)^2*Real.sqrt (τ/L)) ≤ h :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSq (by positivity)) (Real.sqrt_nonneg _)) _) (by positivity)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans hT
    filter_upwards [hCenter] with ω hω hEvent
    change h < |Y (v,ω)| at hEvent
    change _ < |centeredKernelStatistic μ (physicalMarkedFlowCellPairing hm (hρ v) hα U (ψ v) univ) ω|
    rw [hω]
    exact hCut.trans_lt hEvent
  have hMass := measureReal_integral_abs_gt_of_pointwise_tail Y hYm hYI (fun _ => h) measurable_const
    (fun _ => by dsimp only [h]; positivity) (integrable_const h) (M := M) (by dsimp only [M]; positivity)
    (by positivity : 0 ≤ 2*D₀*n₀^4*Real.exp (-τ)) he
    (hν.mono fun v hv => hYBound.mono fun ω hω => by simpa only [Real.norm_eq_abs] using hω v (Ioc_subset_Icc_self hv))
    hMarginal
  have hFTC : (fun ω => ∫ v,X (v,ω) ∂ν) =ᵐ[μ] fun ω => F (J b ω)-F (J a ω) := by
    filter_upwards [hGap] with ω hω
    exact (intervalIntegral.integral_of_le hab).symm.trans (physicalMarkedClockFlow_interval_eq_sub hm hδ hr₀ hab U ω F hω)
  have hCentered : (fun ω => ∫ v,Y (v,ω) ∂ν) =ᵐ[μ] Z := by
    have hMean : (∫ v, EX v ∂ν) = ∫ ω,F (J b ω)-F (J a ω) ∂μ :=
      (integral_integral_swap hXI).trans (integral_congr_ae hFTC)
    filter_upwards [hFTC,hXI.prod_left_ae] with ω hω hωI
    dsimp only [Y,Z,centeredKernelStatistic]
    rw [integral_sub hωI hXI.integral_prod_left,hω,hMean]
  have hνmass : ν.real univ = b-a := by
    dsimp only [ν,Measure.real]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hCutConst : (∫ _ : ℝ,h ∂ν) = (b-a)*h := by rw [integral_const,smul_eq_mul,hνmass]
  rw [hCutConst,hνmass] at hMass
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)).trans (hMass.trans_eq ?_)
  · filter_upwards [hCentered] with ω hω hEvent
    change (b-a)*h+e < |Z ω| at hEvent
    change (b-a)*h+e < |∫ v,Y (v,ω) ∂ν|
    rw [hω]
    exact hEvent
  · dsimp only [M]; ring

end FixedMass
