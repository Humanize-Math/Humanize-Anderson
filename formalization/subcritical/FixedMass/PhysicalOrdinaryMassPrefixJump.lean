import FixedMass.PhysicalOrdinaryMassValidJump
import FixedMass.PhysicalValidMassHeatInvariant
import FixedMass.PhysicalThirdDefectCutoffRadius
import FixedMass.PhysicalMeanGeneratorSpatial

/-! The two physical zero-mode variations at a shared clock boundary.
The fixed exterior heat agrees with the natural heat for these masses. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalOrdinaryMassPrefixJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem exists_physicalOrdinaryMassPrefixJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (N : ℕ) :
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
      let a (l : ℕ) (u : ℝ) := ((r u)^2 : ℝ)*physicalArityFullMass (μ l) hT (V l u) 1
      let h (l : ℕ) (u : ℝ) := a l u+(heatContractionConstant : ℝ)*b l u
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
      ‖b (j+1) (s (j+1))-b j (s (j+1))‖ ≤ C*L⁻¹^N ∧
        ‖h (j+1) (s (j+1))-h j (s (j+1))‖ ≤ C*L⁻¹^N := by
  obtain ⟨C₁,L₁,hC₁,hL₁,hJump₁⟩ := exists_physicalOrdinaryMassValidJump_le (P := P)
    hm hδ hα hA hB hc (k := 1) (by decide) physicalMeanEndpointOrder N
  obtain ⟨C₂,L₂,hC₂,hL₂,hJump₂⟩ := exists_physicalOrdinaryMassValidJump_le (P := P)
    hm hδ hα hA hB hc (k := 2) (by decide) coarseCovarianceOrder N
  let I₀ := heatContractionConstant
  have hI₀ : 0 ≤ I₀ := heatContractionConstant_pos.le
  let C := C₁+(1+I₀)*C₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₂' : C₂ ≤ C := by dsimp only [C]; nlinarith only [hC₁,hC₂,hI₀,mul_nonneg hI₀ hC₂]
  refine ⟨C,max L₁ L₂,hC,hL₁.trans (le_max_left _ _),?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm j Q s hStep T hsT
    r R hr hT U U' A' μ V b a h S hR hPrefix hRadius hRatio hPost hPostNext hGeom hRare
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
  let t₀ := mul_pos hα (sq_pos_of_pos S.radius_pos)
  let q₀ := Q (j+1) ∘ Fin.castSucc
  let μ₀ := physicalScreeningProductLaw P L q₀
  let V₁ := effectivePotential K ∘ (U' (j+1)).operator
  let W₀ := effectivePotential K ∘ (physicalScreeningOnProduct m hm U q₀).operator
  have hM₀ (k : ℕ) :
      physicalArityFullMass μ₀ hT W₀ k = physicalArityFullMass (μ j) hT (V₀ j) k := by
    dsimp only [q₀,μ₀,W₀,μ,V₀,U']
    rw [hPrefix]
  have hT₀ := physicalArityFullMass_one_two_eq_of_heat_of_validGap (P := P)
    hm S.radius_pos t₀ hT hδ U L q₀ hBefore'
  have hT₁ := physicalArityFullMass_one_two_eq_of_heat_of_validGap (P := P)
    hm S.radius_pos t₀ hT hδ U L (Q (j+1)) hAfter
  have hJ₁ := hJump₁ φ W hBclamp hε ((le_max_left _ _).trans hL) strength counterterm (Q (j+1))
    (hSR.trans hR) hGeom.1 hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2.1 hGeom.2.2.2.2.1
    hGeom.2.2.2.2.2 hRare' hBefore' hAfter
  have hJ₂ := hJump₂ φ W hBclamp hε ((le_max_right _ _).trans hL) strength counterterm (Q (j+1))
    (hSR.trans hR) hGeom.1 hGeom.2.1 hGeom.2.2.1 hGeom.2.2.2.1 hGeom.2.2.2.2.1
    hGeom.2.2.2.2.2 hRare' hBefore' hAfter
  have ha₁ : ‖a (j+1) u-a j u‖ ≤ C₁*L⁻¹^N := by
    change S.radius^(4-2*(1:ℤ))*‖physicalArityFullMass (μ (j+1)) t₀ V₁ 1-
      physicalArityFullMass μ₀ t₀ W₀ 1‖ ≤ _ at hJ₁
    have hScale : S.radius^(4-2*(1:ℤ)) = (r u)^2 := by
      rw [hRadius,show (4-2*(1:ℤ))=2 by decide,zpow_ofNat]
    rw [hT₀.1,hT₁.1,hM₀,hScale] at hJ₁
    dsimp only [a]
    rw [hV j,hV (j+1),← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact hJ₁
  have hb₁ : ‖b (j+1) u-b j u‖ ≤ C₂*L⁻¹^N := by
    change S.radius^(4-2*(2:ℤ))*‖physicalArityFullMass (μ (j+1)) t₀ V₁ 2-
      physicalArityFullMass μ₀ t₀ W₀ 2‖ ≤ _ at hJ₂
    rw [hT₀.2,hT₁.2,hM₀,show (4-2*(2:ℤ))=0 by decide,zpow_zero,one_mul] at hJ₂
    dsimp only [b]
    rw [hV j,hV (j+1)]
    exact hJ₂
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₁.trans ((le_max_left _ _).trans hL)))) _
  refine ⟨hb₁.trans (mul_le_mul_of_nonneg_right hC₂' hLpow),?_⟩
  have hEq : h (j+1) u-h j u = a (j+1) u-a j u+(I₀ : ℂ)*(b (j+1) u-b j u) := by
    dsimp only [h,I₀]; ring
  change ‖h (j+1) u-h j u‖ ≤ _
  rw [hEq]
  have hBterm : ‖(I₀ : ℂ)*(b (j+1) u-b j u)‖ ≤ I₀*(C₂*L⁻¹^N) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hI₀]
    exact mul_le_mul_of_nonneg_left hb₁ hI₀
  refine (norm_add_le _ _).trans ((add_le_add ha₁ hBterm).trans ?_)
  dsimp only [C]
  nlinarith only [mul_nonneg hC₂ hLpow]

end FixedMass
