import FixedMass.PhysicalOrdinaryHighZoomSelection
import FixedMass.PhysicalOrdinaryHighZoomWindows
import FixedMass.PhysicalSmallThresholdWeakCutoff

/-! The ordinary high-zoom contradiction uses the same reached stage,
actual prefix cuts and full original product law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalOrdinary_highZoom_no_failure_on_reached_windows
    {m δ α M : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α < 1) (hM : 0 ≤ M) :
    ∃ Bbudget > 0, ∀ {c A z₁ H c₁ zLim v dRare κ aGeom : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hH : 0 ≤ H) (haGeom : 1 < aGeom)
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
    (Bclamp ε C₀ r₀ T : ℕ → ℝ) (hBclamp : ∀ n, 0 ≤ Bclamp n) (hε : ∀ n, 0 < ε n)
    (hr₀ : ∀ n, 0 < r₀ n) (tCut : ℕ → ℕ → ℝ)
    (hCutTime : ∀ j n, tCut j n ∈ Icc ((cut j n:ℝ)*Real.log aGeom)
      (if cut j n=S n then T n else ((cut j n+1:ℕ):ℝ)*Real.log aGeom))
    (hRadius₀ : ∀ n, (d.L n)⁻¹ = r₀ n*Real.exp (T n))
    (hRadius : ∀ j n, Real.sqrt (d.τ j n) = r₀ n*Real.exp (tCut j n))
    (hRadiusLe : ∀ j n, Real.sqrt (d.τ j n) ≤ (d.L n)⁻¹)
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
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hcut j n)
    let Turn (j n : ℕ) := q n (step j n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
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
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (ell n) δ aGeom B H (ε n*φ.radius)
      c dRare A (zFloor n) z₁ (T n) (U₀ n) (q n)) →
    (∀ᶠ n in atTop, 0 ≤ zFloor n ∧ zFloor n ≤ z₁) →
    (∀ᶠ n in atTop, z n ≤ 1) →
    (∀ᶠ n in atTop, Real.exp (-(c₁*ell n*(z n)^2)) ≤
      physicalOrdinaryRoughTail P (ell n) m hm (hr₀ n) hα (U₀ n) (u 0 n) (T n) (z n)) →
    (∀ j, Tendsto (fun n ↦ (Turn j n).radius/r n) atTop (𝓝 (a j))) →
    (∀ k, ∃ d₀ > c₁*zLim^2, ∀ᶠ n in atTop,
      μ n (rareWeightedExclusions Bad k n) ≤ ENNReal.ofReal (Real.exp (-d₀*ell n))) →
    (∀ (s : Finset ℕ) (b : s → ℚ) n θ,
      Integrable (fun p ↦ Real.exp ((θ*ell n)*∑ i : s, (b i : ℝ)*X n p i)) (μ n)) →
    (∀ (s : Finset ℕ) (b : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun p ↦ ∑ i : s, (b i : ℝ)*X n p i) (μ n) (θ*ell n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (b i : ℝ) • f i‖^2)/2+η)*ell n)) → False := by
  obtain ⟨Bbudget,hBbudget,hNoFail⟩ :=
    exists_physicalOrdinary_highZoom_no_failure_of_countable_probes hm hδ hα hα' hM
  refine ⟨Bbudget,hBbudget,?_⟩
  intro c A z₁ H c₁ zLim v dRare κ aGeom hc hA hz₁ hH haGeom hc₁ hzLim hzLim₁ hv hdRare hκ hκ₁
    hSob hBudget Ω _ P _ φ W hTalenti d ell z zFloor hEll hz hzFloor strength B hStrength hB k₀ hk₀ S q
    cut hcut step a ha Bclamp ε C₀ r₀ T hBclamp hε hr₀ tCut hCutTime hRadius₀ hRadius hRadiusLe
    D X Eerr pErr Cerr barη P₀ Q₀ p G hCerr hbarη hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier hEerr
    r hr ρ hρ U₀ u U Turn μ t ht f Y Bad
    hτ hOrder hAdj hReached hFloor hZ₁ hFail hStepLim hBad hInt hMGF
  let N (j n : ℕ) := ⌈(ρ j n)⁻¹⌉₊
  obtain ⟨hGrid,hGap,hWin,hRough,hTurn,hRare⟩ := physicalOrdinaryReachedWindow_rare_schedule_inputs
    φ W hm hα haGeom hH ε r₀ C₀ ell zFloor T Bclamp hε hr₀ hBclamp hEll hFloor q step d
    tCut cut hcut hCutTime hRadius₀ hRadius hRadiusLe hReached
  have hζ := (tendsto_roughThreshold_atTop_zero strength k₀).comp hEll
  have hObs : ∀ᶠ n in atTop, r n ≤ 1 ∧ 2*Real.pi*r n ≤ 1 ∧ 4*(α*(r n)^2) ≤ 1 ∧
      2*Real.sqrt (2*α) ≤ 1/r n ∧ 0 < z n ∧ roughThreshold strength (ell n) k₀ ≤ z n ∧ z n ≤ 1 := by
    filter_upwards [hZ₁,hz.eventually (Ioi_mem_nhds hzLim),hζ.eventually_lt hz hzLim] with n hn hn₀ hζn
    have h := hReached n
    have hSmall : 2*Real.sqrt (2*α) ≤ 2*Real.sqrt (4*α) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hα])) (by norm_num)
    refine ⟨(hRadius₀ n).le.trans (h.radius_le_half.trans (by norm_num)),?_,?_,?_,hn₀,hζn.le,hn⟩
    · simpa only [r,hRadius₀ n] using h.radius_periodic
    · simpa only [r,hRadius₀ n] using h.heat_time_small
    · simpa only [r,hRadius₀ n] using hSmall.trans h.heat_periodic
  have hFullFail : ∀ᶠ n in atTop, Real.exp (-(c₁*ell n*(z n)^2)) ≤
      (μ n).real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr n))) (r n) (z n)
        (fun w ↦ effectivePotential (cutoffGreen m ((r n)^2) hm (pow_pos (hr n) 2)) ((U 0 n).operator w)) 0)ᶜ := by
    filter_upwards [hFail] with n hn
    rw [measureReal_physicalRoughKernelBad_onSchedulePrefix_eq_origin_at_radius φ W hm (hr₀ n) hα
      (hBclamp n) (hε n) (hr n) strength (C₀ n) (ell n) (q n) (hcut 0 n) (T n) (z n) (hRadius₀ n)]
    exact hn
  exact hNoFail hc hA hz₁ hH hc₁ hzLim hzLim₁ hv hdRare hκ hκ₁ hSob hBudget P φ W hTalenti d
    ell z zFloor hEll hz hzFloor hStrength hB hk₀ q cut hcut step a ha N (fun j n ↦ (hGrid j n).1)
    Bclamp ε C₀ hBclamp hε D X Eerr pErr hCerr hbarη hP₀ hQ₀ hp hp₁ hG hLower hUpper hMono hRatio hEarlier hEerr
    hτ hOrder hAdj (fun j n ↦ (hGrid j n).2) hObs hGap hFullFail hWin
    (fun j ↦ .of_forall (hRough j)) hStepLim (fun j ↦ .of_forall (hTurn j)) (fun j ↦ .of_forall (hRare j))
    hBad hInt hMGF

end FixedMass

