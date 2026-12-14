import FixedMass.PhysicalProjectedClockForcing
import FixedMass.PhysicalProjectedClockMeasurability
import FixedMass.ProjectedClockForcingBootstrap
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.CumulantCovarianceForcing
import FixedMass.ScreeningClockIndex
import FixedMass.CumulantNormAlgebra

/-! The two Volterra inequalities on the physical active-prefix curves.
Each observation uses precisely the prefixes reached by its own clock. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Interval

noncomputable section
namespace FixedMass

local instance physicalProjectedClockBootstrapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
theorem exists_physicalProjectedClockBootstrap {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α G B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : α ≤ 1 / 4) (hG : 0 ≤ G)
    (hB : 16 ≤ B) (hc : 0 < c) (N : ℕ) :
    ∃ C₁ C₂ J₁ J₂ L₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ J₁ ∧ 0 ≤ J₂ ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (n : ℕ)
      (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ) (ht : Monotone t) (h₀ : t 0 = 0)
      {S : ℝ}, t n ≤ S →
      ∀ {A₀ A₁ B₁ Bcrude U₃ D₁ D₂ M R : ℝ}, 0 ≤ A₀ → 0 ≤ A₁ → 0 ≤ B₁ → 0 ≤ Bcrude → 0 ≤ U₃ → 0 ≤ D₁ → 0 ≤ D₂ → C₁*M ≤ 1 →
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht₀ (s : ℝ) := mul_pos hα (cutoffTime_pos hr₀ s)
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
      let U' (j : ℕ) := physicalScreeningValidOnProduct hm U (Q j)
      let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U' j).operator
      let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) := physicalOrdinaryScheduleCumulant (r₀ := r₀)
        P hm (mul_pos hα (sq_pos_of_pos (hr T))) U L (Q 0) 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)
      let a (j : ℕ) (s : ℝ) := (r s)^2*‖physicalArityFullMass (μ j) (ht₀ s) (V j s) 1‖
      let y (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 1 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 1 ↦ V j s) physicalMeanEndpointOrder))
      let z (j : ℕ) (s : ℝ) := ordinaryCumulantNorm 2 (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
        (physicalRelativeCumulant (μ j) (ht₀ s) (fun _ : Fin 2 ↦ V j s) coarseCovarianceOrder))
      let q (j : ℕ) (s : ℝ) := physicalArityProfile (μ j) (ht₀ s) (V j s) (r s) 8
      let b (j : ℕ) := if j=n then S else t (j+1)
      let Qlast (j : ℕ) := Q (j+1) (Fin.last j)
      let f (s : ℝ) := y (screeningClockPrefixIndex t n s) s
      let g (s : ℝ) := z (screeningClockPrefixIndex t n s) s
      r S ≤ 1 →
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) →
      (∀ j < n, (Qlast j).radius = r (t (j+1))) →
      (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
      (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((U' j).operator ω)) →
      (∀ j < n, 2*Real.pi*(Qlast j).radius ≤ 1 ∧ 4*(α*(Qlast j).radius^2) ≤ 1 ∧
        (Qlast j).width = B*(Qlast j).radius ∧ (Qlast j).width ≤ 8 ∧ 0 < (Qlast j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(Qlast j).radius) →
      (∀ j < n, (μ j) {p | screeningEnergy m hm (Qlast j) (physicalScreeningOnProduct m hm U (Q j)) p 0 <
        5*(Qlast j).delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      (∀ j ≤ n, ∀ u ∈ Ioo (t j) (b j), a j u ≤ A₀ ∧ q j u 1 ≤ ENNReal.ofReal (A₁+y j u) ∧
        q j u 2 ≤ ENNReal.ofReal (min Bcrude (B₁+z j u)) ∧ q j u 3 ≤ ENNReal.ofReal U₃) →
      (∀ T ∈ Icc 0 S, ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ D₁ ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ D₂*Real.exp (-2*T)) →
      (∀ T ∈ Icc 0 S, f T ≤ M ∧ g T ≤ R) →
      let j₁ := (n : ℝ)*J₁*L⁻¹^N
      let j₂ := (n : ℝ)*J₂*L⁻¹^N
      let d := B₁+j₂+(4*C₂)*(U₃/2+(A₁+M)*Bcrude)/2
      let E := D₁+j₁+C₁*A₀^2*S+C₁*((4*C₂)*D₂*(A₁+M))+
        C₁*(D₂/2+(j₂+(4*C₂)*(U₃/2+A₁*d)/2)*S)
      let K := C₁*A₀+C₁*((4*C₂)*d/2)
      let F := 2*E*Real.exp (2*K*S)
      ∀ T ∈ Icc 0 S, f T ≤ F ∧ g T ≤ D₂*Real.exp (-2*T)+j₂+(4*C₂)*(U₃/2+(A₁+F)*(d+D₂))/2 := by
  obtain ⟨C₁,C₂,J₁,J₂,L₀,hC₁,hC₂,hJ₁,hJ₂,hL₀,hFlow⟩ :=
    exists_physicalProjectedClockForcing_bounds (P := P) hm hδ hα hα' hG hB hc N
  refine ⟨C₁,C₂,J₁,J₂,L₀,hC₁,hC₂,hJ₁,hJ₂,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ S hnS
    A₀ A₁ B₁ Bcrude U₃ D₁ D₂ M R hA₀ hA₁ hB₁ hBc hU₃ hD₁ hD₂ hSmall
    r hr ht₀ U μ U' V F₁ F₂ a y z q b Qlast f g
    hS hPrefix hRadius hRatio hPost hGeom hRare hBound hInit hMR j₁ j₂ d E K F
  have hf := measurable_physicalProjectedClockNorm (S := S) φ W hm hr₀ hα hδ hε hBclamp strength counterterm L
    n Q t 1 physicalMeanEndpointOrder hRatio hPost
  have hg := measurable_physicalProjectedClockNorm (S := S) φ W hm hr₀ hα hδ hε hBclamp strength counterterm L
    n Q t 2 coarseCovarianceOrder hRatio hPost
  change Measurable (fun s : Icc (t 0) S ↦ f s.1) at hf
  change Measurable (fun s : Icc (t 0) S ↦ g s.1) at hg
  rw [h₀] at hf hg
  have hNS : 0 ≤ S := h₀ ▸ (ht (Nat.zero_le n)).trans hnS
  have hF (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ f s ∧ f s ≤ M :=
    ⟨scaledCumulantNorm_nonneg (hr s) (4-2*(1:ℤ)) _,(hMR s hs).1⟩
  have hZ (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ g s ∧ g s ≤ R :=
    ⟨scaledCumulantNorm_nonneg (hr s) (4-2*(2:ℤ)) _,(hMR s hs).2⟩
  have hh := hFlow φ W hr₀ hε hBclamp hL strength counterterm n Q t ht h₀ hnS
    (D₁ := D₁) (D₂ := D₂) hA₀ hA₁ hB₁ hBc hU₃ hS hPrefix hRadius hRatio hPost hGeom hRare hBound hInit
    (fun _ hT ↦ intervalIntegrable_projectedClockForcing hA₀ hA₁ hB₁ hBc hU₃ hf hg hF hZ hT)
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hJ₁' : 0 ≤ j₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ₁) hLpow
  have hJ₂' : 0 ≤ j₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hJ₂) hLpow
  exact projectedClockForcing_bootstrap hNS hA₀ hA₁ hB₁ hBc hU₃ hD₁ hD₂ hJ₁' hJ₂' hC₁ hC₂ hSmall
    hF hZ hf hg (fun s hs ↦ (hh s hs).1) (fun s hs ↦ (hh s hs).2)

end FixedMass
