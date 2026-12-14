import FixedMass.PhysicalRareReachedProbeTail
import FixedMass.PhysicalRareIndexedStartTail
import FixedMass.PhysicalRareWeightedKernelPrefix
import FixedMass.PhysicalRareZeroProbe
import FixedMass.RareRayleighEarlierRadius

/-! The countably many rare error events for the actual geometric
screening history and its selected linear start. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem asLp_weightedProbe_eq_zero (D : RareWeightedProbeFamily) (R j : ℕ)
    (h : D.test R j=0) : D.asLp R j = 0 := by
  apply Lp.ext
  filter_upwards [D.coe_asLp R j,Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with x hx h0
  rw [hx,h,h0]
  rfl

set_option maxHeartbeats 7900000 in
set_option maxRecDepth 3500 in
theorem exists_physicalRareIndexed_reached_bad_events
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c rate A z₁ strength K J Pcost H B d₀ a Bclamp : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hstrength : 0 < strength)
    (hK : 0 ≤ K) (hJ : 0 < J) (hCost : Pcost < J) (hH : 0 ≤ H) (hB : 16 ≤ B)
    (hd₀ : 0 < d₀) (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3))
    (hClamp : 0 < Bclamp) (hSize : Bclamp*c^2 ≤ 1/8) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
      (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
      (cut : ℕ → ℕ → ℕ) (hCut : ∀ j n, cut j n ≤ N n)
      (ε T C₀ floor : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
      (hCutoff : Tendsto ε atTop cutoffFilter)
      (d : RareRayleighScales) (D : RareWeightedProbeFamily) (stop : ℕ → ℕ → ℝ) (mode : Bool)
      (barη : ℝ),
      let L (n : ℕ) := logCutoff (ε n)
      let r₀ (n : ℕ) := c*ε n
      let hr₀ (n : ℕ) := mul_pos hc (hε n)
      let r (n : ℕ) (v : ℝ) := r₀ n*Real.exp v
      let R (n : ℕ) := r n (T n)
      let hR (n : ℕ) := mul_pos (hr₀ n) (Real.exp_pos (T n))
      let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
      let b (n : ℕ) := r n (start n)/R n
      let ρ (n : ℕ) := (L n)^(-(20:ℝ))*R n
      let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε n) (hε₁ n)) _) (hR n)
      let U (n : ℕ) := clampedScreeningInitial hClamp.le strength (ε n) (C₀ n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
      let Us (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Us n).operator
      let Fs (i n : ℕ) := d.coarseLeft D hα R hR i n
      let Ks (i n : ℕ) := d.coarseRight D hα R hR i n
      let X (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) := if mode then
        (R n)⁻¹^2*centeredKernelStatistic (μ n)
          (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs i n) (Ks i n) ∘ V n) w else
        microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) ((R n)⁻¹^2 • (Fs i n*Ks i n)) w.1
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let η (j n : ℕ) := r n (stop j n)/R n
      let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) :=
        ⟪@rareCenteredRealize (d.L n) (d.hL₀ n)
          (@rareScaledSmoothedPotential (d.L n) m α (d.τ i.1 n) (d.hL₀ n) hm hα.le (d.hτ₀ i.1 n)
            ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hCut i.1 n)).operator w))
            (D.asLp i.2.1 i.2.2.2.1),D.asLp i.2.2.1 i.2.2.2.2⟫_ℝ
      let Aprobe (i : RareWeightedTestIndex) :=
        rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2)
      (∀ n, d.L n = (R n)⁻¹) →
      (∀ j n, d.τ j n = cutoffTime (r₀ n) (stop j n)) →
      (∀ j, Tendsto (η j) atTop (𝓝 (d.η j))) →
      (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate d₀ A (floor n) z₁ (T n) (U n) (q n)) →
      (∀ᶠ n in atTop, ∀ w ∈ Icc (roughThreshold strength (L n) k₀) z₁, floor n ≤ w) →
      (∀ j, d.η j < barη → ∀ᶠ n in atTop, cut j n < N n ∧ t (cut j n) ≤ stop j n ∧
        stop j n ≤ t (cut j n+1) ∧ stop j n ≤ T n) →
      (∀ᶠ n in atTop, t (head n) ≤ start n ∧ start n < t (head n+1)) →
      Tendsto (fun n ↦ r₀ n/R n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (r₀ n)^2*|C₀ n| ≤ K*(coupling strength (ε n))^2) →
      (if mode then ∀ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)
       else ∀ᶠ n in atTop, start n = 0 ∧ head n = 0) →
      let q₀ (j n : ℕ) := q n ∘ Fin.castLE (hCut j n)
      let ν (j n : ℕ) := physicalScreeningProductLaw P (L n) (q₀ j n)
      let b₀ (j n : ℕ) := Real.exp (stop j n)*r₀ n
      let hb₀ (j n : ℕ) := mul_pos (Real.exp_pos (stop j n)) (hr₀ n)
      let V₁ (j n : ℕ) := effectivePotential (cutoffGreen m ((b₀ j n)^2) hm (pow_pos (hb₀ j n) 2)) ∘
        (physicalScreeningValidOnProduct hm (U n) (q₀ j n)).operator
      let F₁ (j n : ℕ) := physicalRelativeCumulant (ν j n) (mul_pos hα (sq_pos_of_pos (hb₀ j n)))
        (fun _ : Fin 1 ↦ V₁ j n) physicalMeanEndpointOrder
      (∀ j, ∀ᶠ n in atTop, 0 ≤ stop j n ∧ stop j n ≤ T n) →
      (∀ j, d.η j < barη → ∃ A₀ D₀ : ℕ → ℝ, Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, |physicalNormalizedMean P (L n) m hm (r₀ n) hClamp.le strength (ε n)
          (φ.sample W (ε n)) (φ.measurable_sample W (ε n)) (q₀ j n)
          (unitTorusConstantDomain : UnitTorusL2) (C₀ n,stop j n)| ≤ A₀ n ∧
          ordinaryCumulantNorm 1 (b₀ j n) (removeCumulantDiagonal (α*(b₀ j n)^2) (F₁ j n)) ≤ D₀ n) →
      ∃ (E : RareWeightedTestIndex → ℕ → ℝ),
        (∀ i, d.η i.1 < barη → Tendsto (E i) atTop (𝓝 0)) ∧
        let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
          if d.η i.1 < barη then
            {w | C*(η i.1 n)^2*(1+|Real.log (η i.1 n)|)^4*Aprobe i+E i n <
              ‖Y i n w-X n w (Encodable.encode i)‖}
          else ∅
        ∀ k, ∃ J' > Pcost, ∀ᶠ n in atTop,
          μ n (rareWeightedExclusions Bad k n) ≤ ENNReal.ofReal (Real.exp (-(J'*(L n)))) := by
  obtain ⟨C,hC,hProbe⟩ := exists_physicalRareReachedProbe_error hm hδ hα hα' hRate hA hz₁
    hstrength hJ hCost hH hB hd₀ ha ha' hk₀ φ W
  obtain ⟨Cs,Ms,hCs,hMs,hStart⟩ := exists_physicalRareIndexed_start_error hm hδ hδsmall hα hc
    hstrength hK hJ hClamp hSize φ W hk₀
  refine ⟨C,hC,?_⟩
  intro N q head hHead cut hCut ε T C₀ floor hε hε₁ hCutoff d D stop mode barη L r₀ hr₀ r R hR start b ρ hρ
    U μ Us V Fs Ks X t η Y Aprobe hRad hτ hη hWin hFloor hStop hHeadclock hMicro hCounter hMode q₀ ν b₀ hb₀ V₁ F₁ hAllStop hBands
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hPeriod : Tendsto (fun n ↦ 1/R n) atTop atTop :=
    d.hL.congr (fun n ↦ (hRad n).trans (one_div _).symm)
  have hObs (j : ℕ) : ∀ᶠ n in atTop, 0 ≤ stop j n ∧ stop j n ≤ T n ∧ R n ≤ 1 ∧
      2*Real.pi*R n ≤ 1 ∧ 4*(α*(R n)^2) ≤ 1 := by
    exact (hAllStop j).mono fun n h ↦ ⟨h.1,h.2,((hWin n).radius_le_half).trans (by norm_num),
      (hWin n).radius_periodic,(hWin n).heat_time_small⟩
  have hStart' := hStart q head hHead ε T C₀ hε hε₁ hCutoff d D stop mode
    hRad hτ hObs hCounter hMode
  have hOne (i : RareWeightedTestIndex) : ∃ E : ℕ → ℝ, (d.η i.1 < barη → Tendsto E atTop (𝓝 0)) ∧
      ∃ J' > Pcost, ∀ᶠ n in atTop, μ n (if d.η i.1 < barη then
        {w | C*(η i.1 n)^2*(1+|Real.log (η i.1 n)|)^4*Aprobe i+E n < ‖Y i n w-X n w (Encodable.encode i)‖}
        else ∅) ≤ ENNReal.ofReal (Real.exp (-(J'*(L n)))) := by
    by_cases hη' : d.η i.1 < barη
    · let f := D.test i.2.1 i.2.2.2.1
      let k := D.test i.2.2.1 i.2.2.2.2
      have hf := D.compact i.2.1 i.2.2.2.1
      have hk := D.compact i.2.2.1 i.2.2.2.2
      have ha₀ : 0 ≤ Aprobe i := mul_nonneg (rareWeightedProbeNorm_nonneg f hf) (rareWeightedProbeNorm_nonneg k hk)
      rcases ha₀.eq_or_lt with hZero|hPos
      · obtain hf₀|hk₀ := rareWeightedProbe_factor_zero_of_product_zero f k hf hk hZero.symm
        · refine ⟨fun _ ↦ 0,fun _ ↦ tendsto_const_nhds,Pcost+1,by linarith,.of_forall fun n ↦ ?_⟩
          have hF₀ : Fs (Encodable.encode i) n = 0 := by
            letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
            exact unitCoarseDilatedHeatProfile_eq_zero (d.linearTime_pos hα (Encodable.encode i) n) (D.left (Encodable.encode i))
              (D.compact_left _) (by simpa only [RareWeightedProbeFamily.left,rareWeightedProbeIndex_encode] using hf₀)
          have hY₀ (w : Ω × (Fin (N n) → UnitTorusCandidate)) : Y i n w = 0 := by
            simp only [Y,asLp_weightedProbe_eq_zero D _ _ hf₀,map_zero,inner_zero_left]
          have hX₀ (w : Ω × (Fin (N n) → UnitTorusCandidate)) : X n w (Encodable.encode i) = 0 := by
            unfold X
            split
            · have h0 : physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs (Encodable.encode i) n)
                  (Ks (Encodable.encode i) n) ∘ V n = 0 := by
                funext z
                exact physicalRareScreenedTensorPair_eq_zero_of_factor _ _ _ _ _ (Or.inl hF₀)
              simp only [h0,centeredKernelStatistic,Pi.zero_apply,integral_zero,sub_zero,mul_zero]
            · rw [hF₀,zero_mul,smul_zero]
              exact microscopicGaussianPairing_zero_test φ W _ _ _
          simp only [if_pos hη',hZero.symm,mul_zero,zero_add,hY₀,hX₀,sub_self,norm_zero,lt_irrefl,setOf_false,
            measure_empty,zero_le]
        · refine ⟨fun _ ↦ 0,fun _ ↦ tendsto_const_nhds,Pcost+1,by linarith,.of_forall fun n ↦ ?_⟩
          have hK₀ : Ks (Encodable.encode i) n = 0 := by
            letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
            exact unitCoarseDilatedHeatProfile_eq_zero (d.linearTime_pos hα (Encodable.encode i) n) (D.right (Encodable.encode i))
              (D.compact_right _) (by simpa only [RareWeightedProbeFamily.right,rareWeightedProbeIndex_encode] using hk₀)
          have hY₀ (w : Ω × (Fin (N n) → UnitTorusCandidate)) : Y i n w = 0 := by
            simp only [Y,asLp_weightedProbe_eq_zero D _ _ hk₀,inner_zero_right]
          have hX₀ (w : Ω × (Fin (N n) → UnitTorusCandidate)) : X n w (Encodable.encode i) = 0 := by
            unfold X
            split
            · have h0 : physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs (Encodable.encode i) n)
                  (Ks (Encodable.encode i) n) ∘ V n = 0 := by
                funext z
                exact physicalRareScreenedTensorPair_eq_zero_of_factor _ _ _ _ _ (Or.inr hK₀)
              simp only [h0,centeredKernelStatistic,Pi.zero_apply,integral_zero,sub_zero,mul_zero]
            · rw [hK₀,mul_zero,smul_zero]
              exact microscopicGaussianPairing_zero_test φ W _ _ _
          simp only [if_pos hη',hZero.symm,mul_zero,zero_add,hY₀,hX₀,sub_self,norm_zero,lt_irrefl,setOf_false,
            measure_empty,zero_le]
      · obtain ⟨A₀,D₀,hA₀,hD₀,hBand⟩ := hBands i.1 hη'
        have hStarti := hStart' (Encodable.encode i)
        have hZ := hProbe q head (cut i.1) hHead (hCut i.1) L r₀ ε (stop i.1) T (fun _ ↦ Bclamp) C₀ floor
          (fun n ↦ logCutoff_pos (hε n) (hε₁ n)) hL hr₀ hε (fun _ ↦ hClamp.le)
          hWin hFloor (hStop i.1 hη') hHeadclock hMicro hPeriod (d.hη₀ i.1) (hη i.1)
          hf hk (fun n w ↦ X n w (Encodable.encode i)) hPos A₀ D₀ hA₀ hD₀ hBand hCs hMs.le
        have hStarti' := hStarti (by simpa only [RareWeightedProbeFamily.left,RareWeightedProbeFamily.right,
          rareWeightedProbeIndex_encode] using hPos)
        obtain ⟨E,J',hJ',hE,hTail⟩ := hZ (by
          simpa only [RareWeightedProbeFamily.left,RareWeightedProbeFamily.right,rareWeightedProbeIndex_encode] using hStarti')
        refine ⟨E,fun _ ↦ hE,J',hJ',?_⟩
        have hF := eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hf
        have hK := eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hk
        have hDL (n : ℕ) : d.L n = 1/R n := (hRad n).trans (one_div _).symm
        filter_upwards [hTail,hStop i.1 hη',hF,hK] with n hn ht hF hK
        letI : Fact (0 < d.L n) := d.hL₀ n
        letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        have hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (d.L n) := by
          rwa [hDL]
        have hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (d.L n) := by
          rwa [hDL]
        have hGap (z : Ω × (Fin (cut i.1 n) → UnitTorusCandidate)) :
            physicalScreeningGapAt m hm (mul_pos (hr₀ n) (Real.exp_pos (stop i.1 n))) δ
              ((physicalScreeningValidOnProduct hm (U n) (q n ∘ Fin.castLE (hCut i.1 n))).operator z) :=
          (hWin n).gap (cut i.1 n) (hCut i.1 n) (stop i.1 n)
            ⟨ht.2.1,ht.2.2.1.trans_eq (if_neg ht.1.ne).symm⟩ z
        have hY := rareCentered_prefixPotential_eq_physicalTensor_ae (P := P) hm hδ hα (hr₀ n) (d.hτ₀ i.1 n) (hτ i.1 n)
          (L n) (U n) (q n) (hCut i.1 n) hf hk hFs hKs (D.asLp i.2.1 i.2.2.2.1) (D.asLp i.2.2.1 i.2.2.2.2)
          (D.coe_asLp _ _) (D.coe_asLp _ _) hGap
        rw [if_pos hη']
        refine (measure_mono_ae ?_).trans hn
        filter_upwards [hY] with w hw hMem
        let s₀ := α*cutoffTime (r₀ n) (stop i.1 n)
        let hs₀ := (mul_pos hα (cutoffTime_pos (hr₀ n) (stop i.1 n))).le
        let F₀ (_ : Unit) := rarePhysicalOuterTestDefault (1/R n) f hf
        let K₀ (_ : Unit) := rarePhysicalOuterTestDefault (1/R n) k hk
        let Y₀ := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F₀ K₀ (fun _ ↦ s₀) (fun _ ↦ s₀)
          (fun _ ↦ hs₀) (fun _ ↦ hs₀)
          (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm (U n)
            (q n) (hCut i.1 n)).operator (stop i.1 n) w)
        let F' (_ : Unit) := rarePhysicalOuterTest (d.L n) f.continuous hf hFs
        let K' (_ : Unit) := rarePhysicalOuterTest (d.L n) k.continuous hk hKs
        let Y' := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) F' K' (fun _ ↦ s₀) (fun _ ↦ s₀)
          (fun _ ↦ hs₀) (fun _ ↦ hs₀)
          (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm (U n)
            (q n) (hCut i.1 n)).operator (stop i.1 n) w)
        have hF' : F' = F₀ := funext fun _ ↦
          (rarePhysicalOuterTest_congr_period (hDL n) f.continuous hf hFs hF).trans
            (rarePhysicalOuterTestDefault_eq f hf hF).symm
        have hK' : K' = K₀ := funext fun _ ↦
          (rarePhysicalOuterTest_congr_period (hDL n) k.continuous hk hKs hK).trans
            (rarePhysicalOuterTestDefault_eq k hk hK).symm
        have hEq : Y i n w = Y' := hw
        have hw' : Y i n w = Y₀ := hEq.trans (by dsimp only [Y',Y₀]; rw [hF',hK'])
        change C*(η i.1 n)^2*(1+|Real.log (η i.1 n)|)^4*Aprobe i+E n <
          ‖Y i n w-X n w (Encodable.encode i)‖ at hMem
        rw [hw'] at hMem
        exact hMem
    · exact ⟨fun _ ↦ 0,fun h ↦ False.elim (hη' h),Pcost+1,by linarith,
        .of_forall fun n ↦ by simp only [if_neg hη',measure_empty,zero_le]⟩
  choose E hE J' hJ' hTail using hOne
  refine ⟨E,hE,?_⟩
  intro Bad
  exact rareWeightedExclusions_eventually_rate μ L Pcost Bad (fun i ↦ ⟨J' i,hJ' i,hTail i⟩)

end FixedMass


