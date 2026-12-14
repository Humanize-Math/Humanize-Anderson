import FixedMass.PhysicalOrdinaryScheduleSelection
import FixedMass.PhysicalOrdinarySelectedClosureFromProbes

/-! The retained ordinary path supplies its Gaussian profile, the
weighted approximation, and the same finite inverses for the limiting
weak equation and the positive-threshold contradiction. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_highZoom_no_failure_of_countable_probes
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hM : 0 ≤ M) :
    ∃ Bbudget > 0, ∀ {c A z₁ T c₁ zLim v dRare κ : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T)
    (hc₁ : 0 ≤ c₁) (hzLim : 0 < zLim) (hzLim₁ : zLim ≤ 1) (hv : 0 ≤ v) (hdRare : c₁*zLim^2 < dRare)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSob : Real.sqrt (2*c₁*v) ≤ min M ((1-κ)*Real.sqrt sobolevSq))
    (hBudget : Bbudget*Real.sqrt (2*c₁*v) < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hTalenti : TalentiSharpSobolev4)
    (d : RareRayleighScales) (ell z zFloor : ℕ → ℝ) (hEll : Tendsto ell atTop atTop)
    (hz : Tendsto z atTop (𝓝 zLim)) (hzFloor : Tendsto zFloor atTop (𝓝 0))
    {strength B : ℝ} (hStrength : 0 < strength) (hB : 16 ≤ B)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {S : ℕ → ℕ} (q : ∀ n, Fin (S n) → ScreeningRadius)
    (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
    (step : ℕ → ∀ n, Fin (S n)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (N : ℕ → ℕ → ℕ) (hN : ∀ j n, 0 < N j n) (Bclamp ε C₀ : ℕ → ℝ) (hBclamp : ∀ n, 0 ≤ Bclamp n) (hε : ∀ n, 0 < ε n)
    (D : RareWeightedProbeFamily)
    (X : ∀ n, (Ω × (Fin (S n) → UnitTorusCandidate)) → ℕ → ℝ)
    (Eerr : RareWeightedTestIndex → ℕ → ℝ) (pErr : ℕ)
    {Cerr barη P₀ Q₀ p G : ℝ} (hCerr : 0 ≤ Cerr) (hbarη : 0 < barη)
    (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) (hp : 0 < p) (hp₁ : p < 1) (hG : 1 ≤ G)
    (hLower : ∀ j, P₀*p^j ≤ d.η j) (hUpper : ∀ j, d.η j ≤ Q₀*p^j)
    (hMono : ∀ j, d.η (j+1) ≤ d.η j) (hRatio : ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2)
    (hEarlier : ∀ j, d.η j ≤ G*d.η (j+1))
    (hEerr : ∀ i, d.η i.1 < barη → Tendsto (Eerr i) atTop (𝓝 0)),
    let r (n : ℕ) := (d.L n)⁻¹
    let hr (n : ℕ) := inv_pos.mpr (d.hL₀ n).out
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let U₀ (n : ℕ) := clampedScreeningInitial (hBclamp n) strength (ε n) (C₀ n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let u (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let USmall (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (u j n)
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let Turn (j n : ℕ) := q n (step j n)
    let uTurn (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
    let Up (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (uTurn j n ∘ Fin.castSucc)
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
    let μSmall (j n : ℕ) := physicalScreeningProductLaw P (ell n) (u j n)
    let V (n : ℕ) (p : Ω × (Fin (S n) → UnitTorusCandidate)) :=
      effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U 0 n).operator p)
    let t (j : ℕ) := α*(d.η j)^2
    let ht (j : ℕ) : 0 < t j := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
    let f (i : ℕ) := rareLinearDiagonal (ht (rareWeightedProbeIndex i).1) (t (rareWeightedProbeIndex i).1)
      (D.leftLp i) (D.rightLp i)
    let Y (i : RareWeightedTestIndex) (n : ℕ) (w : Ω × (Fin (S n) → UnitTorusCandidate)) :=
      d.physicalOrdinaryWeightedKernelReadout hm hα.le D (fun j ↦ (U j n).operator w) i n
    let Bad (i : RareWeightedTestIndex) (n : ℕ) :=
      if d.η i.1 < barη then
        {w | Cerr*(ρ i.1 n/r n)^2*(1+|Real.log (ρ i.1 n/r n)|)^pErr*
          (rareWeightedProbeNorm (D.test i.2.1 i.2.2.2.1)*rareWeightedProbeNorm (D.test i.2.2.1 i.2.2.2.2))
          +Eerr i n < ‖Y i n w-X n w (Encodable.encode i)‖}
      else ∅
    (∀ n, d.τ 0 n = (r n)^2) →
    (∀ j n, cut j n ≤ cut 0 n) →
    (∀ j, ∀ᶠ n in atTop, cut j n = (step j n).val+1 ∧ cut (j+1) n = (step j n).val) →
    (∀ j n, 1/(N j n:ℝ) ≤ ρ j n) →
    (∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1) →
    (∀ j n, ∀ᵐ p ∂(μSmall j n), physicalScreeningGapAt m hm (hρ j n) δ ((USmall j n).operator p)) →
    (∀ᶠ n in atTop, Real.exp (-(c₁*ell n*(z n)^2)) ≤
      (μ n).real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (z n) (V n) 0)ᶜ) →
    (∀ j, ∀ᶠ n in atTop, 0 < N j n ∧ 0 < ell n ∧ 0 ≤ zFloor n ∧ zFloor n ≤ z₁ ∧
      ρ j n ≤ r n ∧ ρ j n ≤ 1 ∧ 2*Real.pi*ρ j n ≤ 1 ∧ 4*(α*(ρ j n)^2) ≤ 1 ∧
      ρ j n/2 ≤ 1/(N j n:ℝ) ∧ 1/(N j n:ℝ) ≤ ρ j n ∧
      screeningScheduleInputReach (u j n)+ε n*φ.radius ≤ T*ρ j n) →
    (∀ j, ∀ᶠ n in atTop,
      let ht := mul_pos hα (sq_pos_of_pos (hρ j n))
      let K := cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2)
      let VS := fun p ↦ effectivePotential K ((USmall j n).operator p)
      ∀ (x : UnitTorus) (z' : ℝ), z' ∈ Icc (zFloor n) z₁ →
        (μSmall j n) (physicalRoughKernelGood ht (ρ j n) z' VS x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*ell n*(z')^2)))) →
    (∀ j, Tendsto (fun n ↦ (Turn j n).radius/r n) atTop (𝓝 (a j))) →
    (∀ j, ∀ᶠ n in atTop, (Turn j n).width = B*(Turn j n).radius ∧ (Turn j n).width ≤ 8 ∧
      0 < (Turn j n).delta ∧ (Turn j n).radius/2 ≤ 1) →
    (∀ j, ∀ᶠ n in atTop, physicalScreeningProductLaw P (ell n) (uTurn j n ∘ Fin.castSucc)
      {p | screeningEnergy m hm (Turn j n) (Up j n) p 0 < 5*(Turn j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(dRare*ell n)))) →
    (∀ k, ∃ d₀ > c₁*zLim^2, ∀ᶠ n in atTop,
      μ n (rareWeightedExclusions Bad k n) ≤ ENNReal.ofReal (Real.exp (-d₀*ell n))) →
    (∀ (s : Finset ℕ) (b : s → ℚ) n θ,
      Integrable (fun p ↦ Real.exp ((θ*ell n)*∑ i : s, (b i : ℝ)*X n p i)) (μ n)) →
    (∀ (s : Finset ℕ) (b : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun p ↦ ∑ i : s, (b i : ℝ)*X n p i) (μ n) (θ*ell n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (b i : ℝ) • f i‖^2)/2+η)*ell n)) → False := by
  obtain ⟨Bbudget,hBbudget,hContr⟩ := exists_physicalOrdinary_selectedSchedule_contradiction_of_probes hm hδ hα hα' hM
  refine ⟨Bbudget,hBbudget,?_⟩
  intro c A z₁ T c₁ zLim v dRare κ hc hA hz₁ hT hc₁ hzLim hzLim₁ hv hdRare hκ hκ₁ hSob hBudget
    Ω _ P _ φ W hTalenti d ell z zFloor hEll hz hzFloor strength B hStrength hB k₀ hk₀ S q
    cut hcut step a ha N hN Bclamp ε C₀ hBclamp hε D X Eerr pErr Cerr barη P₀ Q₀ p G hCerr hbarη
    hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier hEerr
    r hr ρ hρ U₀ u USmall U Turn uTurn Up μ μSmall V t ht f Y Bad
    hτ hOrder hAdj hGrid hSc hGap hFail hWindow hRough hStepLim hStepGeo hRare hBad hInt hMGF
  obtain ⟨C,hC,hSelect⟩ := exists_physicalOrdinary_schedule_selection hm hδ hα hc hA hz₁ hT
    hc₁ hzLim hv hdRare
  obtain ⟨θ,ω,h,R,R₂,x,y,x₀,y₀,e,hθ,hNorm,he,hGap',hX,hKeep,hZero,hWin,hObs,hx,hy,hRW⟩ :=
    hSelect (Ω := fun _ ↦ Ω) (fun _ ↦ P) φ (fun _ ↦ W) d ell z zFloor hEll hz hzFloor
      hStrength hB hk₀ q cut hcut step a ha N Bclamp ε C₀ hBclamp hε
      (rareWeightedExclusions Bad) X f hτ hSc hGap hFail hWindow hRough hStepLim hStepGeo hRare hBad hInt hMGF
  let d' := d.subsequence θ hθ
  have hR₁ (j : ℕ) (g k : EuclideanRealL2) :
      let I' := d'.centeredInverse hm (fun j n ↦ (U j (θ n)).operator (ω n)) j
      Tendsto (fun n ↦ ⟪g,I' n k⟫_ℝ) atTop (𝓝 ⟪g,R j k⟫_ℝ) := (hRW j).2.2.1 g k
  have hR₂ (j : ℕ) (g k : EuclideanRealL2) :
      let I' := d'.centeredInverse hm (fun j n ↦ (U j (θ n)).operator (ω n)) j
      Tendsto (fun n ↦ ⟪g,(I' n*I' n) k⟫_ℝ) atTop (𝓝 ⟪g,R₂ j k⟫_ℝ) := (hRW j).2.2.2 g k
  exact hContr d' (fun n ↦ U₀ (θ n)) (fun n ↦ q (θ n)) (fun j n ↦ cut j (θ n))
    (fun j n ↦ hcut j (θ n)) (fun j n ↦ step j (θ n)) ω R R₂ (fun j n ↦ N j (θ n))
    (fun j n ↦ hN j (θ n)) hTalenti h hκ hκ₁ hzLim hzLim₁ hc₁ hv hC.le
    hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier a ha
    D (fun n ↦ X (θ n)) (fun i n ↦ Eerr i (θ n)) pErr hCerr hbarη
    (fun i hi ↦ (hEerr i hi).comp hθ.tendsto_atTop)
    (fun n ↦ hτ (θ n)) (fun j n ↦ hOrder j (θ n)) (fun j ↦ hθ.tendsto_atTop.eventually (hAdj j))
    (fun j ↦ (hStepLim j).comp hθ.tendsto_atTop) hGap' hR₁ hR₂ (fun j n ↦ hGrid j (θ n))
    hWin hZero hX hKeep hNorm hSob hBudget x y x₀ y₀ (z ∘ θ) e hx hy (hz.comp hθ.tendsto_atTop) he
    (.of_forall fun n ↦ (hObs n).le)

end FixedMass

