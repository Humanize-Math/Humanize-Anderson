import FixedMass.PhysicalMarkedMixedClockAtRadius
import FixedMass.PhysicalMarkedClockValidLaw
import FixedMass.ScreeningPhysicalScaleGap

/-! The mixed-defect jump on the actual clock between two successive
Gaussian--Poisson prefixes. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedMixedDefectPrefixJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {r₀ ε Bclamp L : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBclamp : 0 ≤ Bclamp),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (i : ℕ)
      (Q : (l : ℕ) → Fin l → ScreeningRadius) (s : ℕ → ℝ)
      (hStep : s i ≤ s (i+1)) {T : ℝ}, s (i+1) ≤ T →
      let r (v : ℝ) := r₀*Real.exp v
      let R := r T
      let hr (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let hT := mul_pos hα (sq_pos_of_pos (hr T))
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let raw (l : ℕ) := physicalScreeningOnProduct m hm U (Q l)
      let valid (l : ℕ) := physicalScreeningValidOnProduct hm U (Q l)
      let μ (l : ℕ) := physicalScreeningProductLaw P L (Q l)
      let V (l : ℕ) := ordinaryEffectivePath hm r₀ (raw l).operator
      let b (l : ℕ) (u : ℝ) := physicalArityFullMass (μ l) hT (V l u) 2
      let j (l : ℕ) := physicalMarkedClockMass (μ l) (r₀ := r₀) hm (raw l).operator
      let F (l : ℕ) (u : ℝ) := physicalMarkedMixedClockDefect (r₀ := r₀) (μ l) hm hT (valid l).operator u
      let S := Q (i+1) (Fin.last i)
      R ≤ 1/2 →
      Q (i+1) ∘ Fin.castSucc = Q i →
      S.radius = r (s (i+1)) →
      (r (s (i+1)))^2 ≤ (1+δ/2)*(r (s i))^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr (s i)) (3*δ) ((valid i).operator ω)) →
      (∀ ω, physicalScreeningGapAt m hm (hr (s (i+1))) (3*δ) ((valid (i+1)).operator ω)) →
      (2*Real.pi*S.radius ≤ 1 ∧ 4*(α*S.radius^2) ≤ 1 ∧
        S.width = B*S.radius ∧ S.width ≤ 8 ∧ 0 < S.delta ∧
        screeningScheduleInputReach (Q (i+1)) + ε*φ.radius ≤ A*S.radius) →
      ((μ i) {p | screeningEnergy m hm S (raw i) p 0 < 5*S.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      ‖b i (s (i+1))‖ ≤ M → ‖j (i+1) (s (i+1))‖ ≤ J →
      scaledCumulantNorm (-2) R (fun z => F (i+1) (s (i+1)) z-F i (s (i+1)) z) ≤ C*L⁻¹^N ∧
      ‖j (i+1) (s (i+1))-j i (s (i+1))‖ ≤ C*L⁻¹^N := by
  obtain ⟨C,L₀,hC,hL₀,hJump⟩ := exists_physicalMarkedMixedDefectValidJump_le (P := P)
    hm hδ hα hA hB hc hM hJ N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm i Q s hStep T hsT
    r R hr hT U raw valid μ V b j F S hR hPrefix hRadius hRatio hPost hPostNext hGeom hRare hMass hMarked
  have hMon : Monotone r := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hSR : S.radius ≤ R := hRadius.le.trans (hMon hsT)
  let u := s (i+1)
  have hBefore (ω : Ω × (Fin i → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ ((raw i).operator (validScreeningSample ω)) := by
    have hG := physicalScreeningGapAt_between hm (hr (s i)) (hr u) hδ (hMon hStep)
      hRatio ((valid i).operator ω) (hPost ω)
    change physicalScreeningGapAt m hm (hr u) δ
      ((physicalScreeningValidOnProduct hm U (Q i)).operator ω) at hG
    rw [physicalScreeningValidOnProduct_operator] at hG
    simpa only [hRadius] using hG
  have hAfter (ω : Ω × (Fin (i+1) → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ ((raw (i+1)).operator (validScreeningSample ω)) := by
    have hcoef : δ/(r u)^2 ≤ (3*δ)/(r u)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hG : physicalScreeningGapAt m hm (hr u) δ ((valid (i+1)).operator ω) := fun f =>
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans (hPostNext ω f)
    change physicalScreeningGapAt m hm (hr u) δ
      ((physicalScreeningValidOnProduct hm U (Q (i+1))).operator ω) at hG
    rw [physicalScreeningValidOnProduct_operator] at hG
    simpa only [hRadius] using hG
  have hBefore' (ω : Ω × (Fin i → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm S.radius_pos δ
        ((physicalScreeningOnProduct m hm U (Q (i+1) ∘ Fin.castSucc)).operator (validScreeningSample ω)) := by
    rw [hPrefix]
    exact hBefore ω
  have hRare' :
      (physicalScreeningProductLaw P L (Q (i+1) ∘ Fin.castSucc))
        {p | screeningEnergy m hm S (physicalScreeningOnProduct m hm U (Q (i+1) ∘ Fin.castSucc)) p 0 <
          5*S.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) := by
    rw [hPrefix]
    exact hRare
  let K := cutoffGreen m (S.radius^2) hm (pow_pos S.radius_pos 2)
  let e := torusOperatorMode 1 (0:Grid 4)
  let b₀ (l : ℕ) := physicalArityFullMass (μ l) hT (effectivePotential K ∘ (raw l).operator) 2
  let j₀ (l : ℕ) := ∫ ω,kernelPair (effectiveMarked K ((raw l).operator ω)) e e ∂μ l
  have hK : cutoffGreenLog m hm r₀ u = K := cutoffGreenLog_eq_of_radius hm hr₀ S.radius_pos hRadius
  have hb (l : ℕ) : b l u = b₀ l := by
    refine congrArg (fun V => physicalArityFullMass (μ l) hT V 2) ?_
    funext ω
    change effectivePotential (cutoffGreenLog m hm r₀ u) ((raw l).operator ω) =
      effectivePotential K ((raw l).operator ω)
    rw [hK]
  have hj (l : ℕ) : j l u = j₀ l := physicalMarkedClockMass_eq_atRadius (μ l) hm hr₀
    S.radius_pos (raw l).operator hRadius
  have hMass' : ‖physicalArityFullMass (physicalScreeningProductLaw P L (Q (i+1) ∘ Fin.castSucc)) hT
      (effectivePotential K ∘ (physicalScreeningOnProduct m hm U (Q (i+1) ∘ Fin.castSucc)).operator) 2‖ ≤ M := by
    rw [hPrefix]
    change ‖b₀ i‖ ≤ M
    rwa [← hb]
  have hMarked' : ‖j₀ (i+1)‖ ≤ J := by rwa [← hj]
  obtain ⟨hπ,hTime,hWidth,hSmall,hΔ,hReach⟩ := hGeom
  have h := hJump φ W hBclamp hε (hr T) hL strength counterterm (Q (i+1)) hSR (hSR.trans hR)
    hπ hTime hWidth hSmall hΔ hReach hRare' hBefore' hAfter hMass' hMarked'
  let F' (l : ℕ) := physicalRelativeCumulant (μ l) hT
    (physicalScreenedCumulantOperatorSlots hm S.radius_pos physicalMarkedMixedJumpMask (raw l)) coarseCovarianceOrder
  let T' := physicalMarkedMixedTreeFixedHeat true (α*R^2) (S.radius^2)
  have hF (l : ℕ) : F l u = fun z => F' l z-b₀ l*j₀ l*T' z := by
    have hRaw := physicalMarkedMixedClockDefect_valid_eq_raw (P := P) (r₀ := r₀) hm hT L U (Q l) u
    exact hRaw.trans (physicalMarkedMixedClockDefect_eq_atRadius (μ l) hm hr₀ S.radius_pos hT (raw l) hRadius)
  rw [hF i,hF (i+1),hj i,hj (i+1)]
  change scaledCumulantNorm (-2) R
    (fun z => (F' (i+1) z-b₀ (i+1)*j₀ (i+1)*T' z)-(F' i z-b₀ i*j₀ i*T' z)) ≤ _ ∧
    ‖j₀ (i+1)-j₀ i‖ ≤ _
  dsimp only [F',b₀,j₀,T',μ,raw] at *
  rw [hPrefix] at h
  exact h

end FixedMass
