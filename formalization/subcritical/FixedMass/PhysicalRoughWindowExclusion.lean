import FixedMass.PhysicalRoughWindowLogarithmic
import FixedMass.RareRoughPolyRate

/-! The exponentially rare bad rough-cell square sum on the varying
physical sample spaces of the selected subsequence. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_physicalScreeningRoughWindow_exclusion
    {m δ α c A z₁ T Pcost : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) (hPcost : 0 ≤ Pcost) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
      (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
      (φ : UnitTorusMollifier) (W : ∀ j, WhiteNoiseLaw (volume : Measure UnitTorus) (P j))
      {N n : ℕ → ℕ} {Binit ε r ρ L z₀ strength C₀ : ℕ → ℝ} {M η : ℝ},
      0 ≤ M → 0 < η →
      ∀ (hBinit : ∀ j, 0 ≤ Binit j) (hε : ∀ j, 0 < ε j) (hr : ∀ j, 0 < r j)
        (hρ : ∀ j, 0 < ρ j),
      Tendsto (fun j => ρ j/r j) atTop (𝓝 η) →
      Tendsto L atTop atTop → Tendsto z₀ atTop (𝓝 0) →
      ∀ (q : ∀ j, Fin (n j) → ScreeningRadius) (z : ℕ → UnitTorus),
      (∀ᶠ j in atTop, 0 < N j ∧ 0 < L j ∧ 0 ≤ z₀ j ∧ z₀ j ≤ z₁ ∧
        ρ j ≤ r j ∧ ρ j ≤ 1 ∧ 2*Real.pi*ρ j ≤ 1 ∧ 4*(α*(ρ j)^2) ≤ 1 ∧
        ρ j/2 ≤ 1/(N j:ℝ) ∧ 1/(N j:ℝ) ≤ ρ j ∧
        screeningScheduleInputReach (q j)+ε j*φ.radius ≤ T*ρ j) →
      let μ (j : ℕ) := physicalScreeningProductLaw (P j) (L j) (q j)
      let U (j : ℕ) := physicalScreeningOnProduct m hm
        (clampedScreeningInitial (hBinit j) (strength j) (ε j) (C₀ j)
          (φ.sample (W j) (ε j)) (φ.measurable_sample (W j) (ε j))) (q j)
      (∀ᶠ j in atTop, ∀ᵐ p ∂μ j, physicalScreeningGapAt m hm (hρ j) δ ((U j).operator p)) →
      (∀ᶠ j in atTop, let ht := mul_pos hα (sq_pos_of_pos (hρ j))
        let K := cutoffGreen m ((ρ j)^2) hm (pow_pos (hρ j) 2)
        let V := fun p ↦ effectivePotential K ((U j).operator p)
        ∀ (x : UnitTorus) (v : ℝ), v ∈ Icc (z₀ j) z₁ → (μ j) (physicalRoughKernelGood ht (ρ j) v V x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L j*v^2)))) →
      ∀ᶠ j in atTop,
        μ j {p | C*(physicalRoughPolyLog η M)^4 <
          ∑ i ∈ physicalRoughWindowCells (N j) (z j) (r j) (ρ j) M,
            (physicalScreeningRoughCell hm hα (hρ j) (U j) (unitCoarseGridCentre (N j) i) p)^2} ≤
        ENNReal.ofReal (Real.exp (-((Pcost+1)*L j))) := by
  obtain ⟨B,D,a,hB,hD,ha,hPhysical⟩ := exists_measure_physicalScreeningRoughWindow_logarithmic hm hδ hα hc hA hz₁ hT
  let H := (Pcost+2)/a
  have hH : 0 < H := div_pos (by linarith only [hPcost]) ha
  have hHscale : a*H = Pcost+2 := by dsimp only [H]; field_simp [ha.ne']
  let C := 3*(16*B*H+1+D)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W N n Binit ε r ρ L z₀ strength C₀ M η hM hη hBinit hε hr hρ hRel hL hz₀ q z
    hScale μ U hGap hTail
  let J (j : ℕ) := physicalRoughWindowCells (N j) (z j) (r j) (ρ j) M
  let S (j : ℕ) (p : Ω j × (Fin (n j) → UnitTorusCandidate)) :=
    ∑ i ∈ J j, (physicalScreeningRoughCell hm hα (hρ j) (U j) (unitCoarseGridCentre (N j) i) p)^2
  have hCard : ∀ᶠ j in atTop, ((J j).card : ℝ) ≤ (4*(M+1)/(ρ j/r j))^4 := by
    filter_upwards [hScale] with j hj
    rcases hj with ⟨hN,_,_,_,hrρ,_,_,_,hNlo,hNhi,_⟩
    exact physicalRoughWindowCells_card_le hN (z j) (hr j) (hρ j) hrρ hM hNlo hNhi
  have hBound : ∀ᶠ j in atTop,
      let u := physicalRoughPolyLog (ρ j/r j) M
      (μ j).real {ω | 3*(B*u^4*H+16*(z₀ j)^2*((J j).card:ℝ)+D) < S j ω} ≤
        B*u^4*(1+2*Real.exp 1)^((J j).card)*Real.exp (-((Pcost+2)*L j)) := by
    filter_upwards [hScale,hGap,hTail] with j hj hGapj hTailj
    rcases hj with ⟨hN,hLj,hzj,hzUpper,hrρ,hOne,hπ,hTime,hNlo,hNhi,hReach⟩
    have h := hPhysical hN φ (W j) (hBinit j) (hε j) (hr j) (hρ j) hLj hzj hzUpper hrρ
      hOne hπ hTime hNlo hNhi hM (strength j) (C₀ j) (q j) hReach hGapj hTailj (z j) H hH.le
    simpa only [J,S,show a*L j*H = (Pcost+2)*L j by rw [← hHscale]; ring] using h
  exact eventually_rareRoughPoly_exclusion μ ha hB.le hD hη hM hPcost hL hRel hz₀
    (fun j => (J j).card) S hCard hBound

end FixedMass
