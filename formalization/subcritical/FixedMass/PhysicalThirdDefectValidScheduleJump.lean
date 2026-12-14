import FixedMass.PhysicalThirdDefectValidJump
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! Third defect jump from two successive prefixes at a shared
observation heat on the real screening clock. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalThirdDefectValidScheduleJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalThirdDefectPrefixJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (j : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (s : ℕ → ℝ)
      (hStep : s j ≤ s (j+1)) {T : ℝ}, s (j+1) ≤ T →
      let r (v : ℝ) := Real.exp v*r₀
      let R := r T
      let hr (v : ℝ) := mul_pos (Real.exp_pos v) hr₀
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U' (l : ℕ) := physicalScreeningOnProduct m hm U (Q l)
      let A' (l : ℕ) := physicalScreeningValidOnProduct hm U (Q l)
      let μ (l : ℕ) := physicalScreeningProductLaw P L (Q l)
      let V (l : ℕ) := ordinaryEffectivePath hm r₀ (U' l).operator
      let b (l : ℕ) (u : ℝ) := physicalArityFullMass (μ l) hT (V l u) 2
      let F (l : ℕ) (u : ℝ) := physicalThirdDefectAtHeat (μ l) (r₀ := r₀) hm hT (U' l).operator u
      let S := Q (j+1) (Fin.last j)
      R ≤ 1 →
      Q (j+1) ∘ Fin.castSucc = Q j →
      S.radius = r (s (j+1)) →
      (r (s (j+1)))^2 ≤ (1+δ/2)*(r (s j))^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr (s j)) (3*δ) ((A' j).operator ω)) →
      (∀ ω, physicalScreeningGapAt m hm (hr (s (j+1))) (3*δ) ((A' (j+1)).operator ω)) →
      (2*Real.pi*S.radius ≤ 1 ∧ 4*(α*S.radius^2) ≤ 1 ∧
        S.width = B*S.radius ∧ S.width ≤ 8 ∧ 0 < S.delta ∧
        screeningScheduleInputReach (Q (j+1)) + ε*φ.radius ≤ A*S.radius) →
      (μ j) {p | screeningEnergy m hm S (U' j) p 0 < 5*S.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      ‖b j (s (j+1))‖+‖b (j+1) (s (j+1))‖ ≤ M →
      Integrable (F j (s (j+1))) ∧ Integrable (F (j+1) (s (j+1))) ∧
        ordinaryCumulantNorm 3 R (fun z ↦ F (j+1) (s (j+1)) z-F j (s (j+1)) z) ≤ C*L⁻¹^N ∧
        ‖b (j+1) (s (j+1))-b j (s (j+1))‖ ≤ C*L⁻¹^N := by
  obtain ⟨C,L₀,hC,hL₀,hJump⟩ := exists_physicalThirdDefectValidJump_le (P := P)
    hm hδ hα hA hB hc hM N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm j Q s hStep T hsT
    r R hr hT U U' A' μ V b F S hR hPrefix hRadius hRatio hPost hPostNext hGeom hRare hMass
  have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) hr₀.le
  have hSR : S.radius ≤ R := hRadius.le.trans (hMon hsT)
  let u := s (j+1)
  have hBefore (ω : Ω × (Fin j → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ ((U' j).operator (validScreeningSample ω)) := by
    have hG := physicalScreeningGapAt_between hm (hr (s j)) (hr u) hδ (hMon hStep)
      hRatio ((A' j).operator ω) (hPost ω)
    change physicalScreeningGapAt m hm (hr u) δ
      ((physicalScreeningValidOnProduct hm U (Q j)).operator ω) at hG
    rw [physicalScreeningValidOnProduct_operator] at hG
    simpa only [hRadius] using hG
  have hAfter (ω : Ω × (Fin (j+1) → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ ((U' (j+1)).operator (validScreeningSample ω)) := by
    have hcoef : δ/(r u)^2 ≤ (3*δ)/(r u)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hG : physicalScreeningGapAt m hm (hr u) δ ((A' (j+1)).operator ω) := fun f ↦
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hPostNext ω f)
    change physicalScreeningGapAt m hm (hr u) δ
      ((physicalScreeningValidOnProduct hm U (Q (j+1))).operator ω) at hG
    rw [physicalScreeningValidOnProduct_operator] at hG
    simpa only [hRadius] using hG
  have hBefore' (ω : Ω × (Fin j → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ
        ((physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)).operator (validScreeningSample ω)) := by
    rw [hPrefix]
    exact hBefore ω
  have hRare' :
      (physicalScreeningProductLaw P L (Q (j+1) ∘ Fin.castSucc))
        {p | screeningEnergy m hm S (physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)) p 0 <
          5*S.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) := by
    rw [hPrefix]
    exact hRare
  let K := cutoffGreen m (S.radius^2) hm (pow_pos S.radius_pos 2)
  let V₀ (l : ℕ) := effectivePotential K ∘ (U' l).operator
  have hV (l : ℕ) : V l u = V₀ l :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ S.radius_pos (U' l).operator u hRadius.symm
  have hb (l : ℕ) : b l u = physicalArityFullMass (μ l) hT (V₀ l) 2 :=
    congrArg (fun X ↦ physicalArityFullMass (μ l) hT X 2) (hV l)
  have hMass' : ‖physicalArityFullMass (μ j) hT (V₀ j) 2‖+
      ‖physicalArityFullMass (μ (j+1)) hT (V₀ (j+1)) 2‖ ≤ M := by
    rw [← hb j,← hb (j+1)]
    exact hMass
  have hMass'' :
      ‖physicalArityFullMass (physicalScreeningProductLaw P L (Q (j+1) ∘ Fin.castSucc)) hT
        (effectivePotential K ∘ (physicalScreeningOnProduct m hm U (Q (j+1) ∘ Fin.castSucc)).operator) 2‖+
      ‖physicalArityFullMass (μ (j+1)) hT (V₀ (j+1)) 2‖ ≤ M := by
    rw [hPrefix]
    exact hMass'
  obtain ⟨hπ,hTime,hWidth,hSmall,hΔ,hReach⟩ := hGeom
  have h := hJump φ W hBclamp hε (hr T) hL strength counterterm (Q (j+1)) hSR (hSR.trans hR)
    hπ hTime hWidth hSmall hΔ hReach hRare' hBefore' hAfter hMass''
  have he (l : ℕ) : F l u =
      fun z ↦ physicalRelativeCumulant (μ l) hT (fun _ : Fin 3 ↦ V₀ l) taggedThirdCompleteEndpointOrder4.symm z -
        (physicalArityFullMass (μ l) hT (V₀ l) 2)^2*physicalThirdTreeAtHeat (α*R^2) (S.radius^2) z :=
    physicalThirdDefectAtHeat_eq_atRadius (μ l) hm hr₀ S.radius_pos hT (U' l).operator u hRadius.symm
  change Integrable (F j u) ∧ Integrable (F (j+1) u) ∧
    ordinaryCumulantNorm 3 R (fun z ↦ F (j+1) u z-F j u z) ≤ C*L⁻¹^N ∧
    ‖b (j+1) u-b j u‖ ≤ C*L⁻¹^N
  rw [he j,he (j+1),hb (j+1),hb j]
  simpa only [hPrefix] using h

end FixedMass
