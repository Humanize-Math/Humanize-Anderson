import FixedMass.PhysicalMarkedMixedClockAtRadius
import FixedMass.PhysicalMarkedMeanIntervalGenerator
import FixedMass.PhysicalValidCumulantJump
import FixedMass.CumulantWeightedTransport
import FixedMass.ScreeningPhysicalScaleGap

/-! Projected one-slot marked mean across a real log-scale insertion. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_validProjectedMarkedMeanPrefixJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (N : ℕ) :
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
      let F (l : ℕ) (u : ℝ) := physicalRelativeCumulant (μ l) hT
        (fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ u) ((valid l).operator ω)) physicalMeanEndpointOrder
      let S := Q (i+1) (Fin.last i)
      R ≤ 1 →
      Q (i+1) ∘ Fin.castSucc = Q i →
      S.radius = r (s (i+1)) →
      (r (s (i+1)))^2 ≤ (1+δ/2)*(r (s i))^2 →
      (∀ ω, physicalScreeningGapAt m hm (hr (s i)) (3*δ) ((valid i).operator ω)) →
      (∀ ω, physicalScreeningGapAt m hm (hr (s (i+1))) (3*δ) ((valid (i+1)).operator ω)) →
      (2*Real.pi*S.radius ≤ 1 ∧ 4*(α*S.radius^2) ≤ 1 ∧
        S.width = B*S.radius ∧ S.width ≤ 8 ∧ 0 < S.delta ∧
        screeningScheduleInputReach (Q (i+1)) + ε*φ.radius ≤ A*S.radius) →
      ((μ i) {p | screeningEnergy m hm S (raw i) p 0 < 5*S.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L)))) →
      Integrable (F i (s (i+1))) → Integrable (F (i+1) (s (i+1))) →
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2)
        (fun z => F (i+1) (s (i+1)) z-F i (s (i+1)) z)) ≤ C*L⁻¹^N := by
  let mark : Fin 1 → Bool := fun _ => true
  obtain ⟨C,L₀,hC,hL₀,hJump⟩ := exists_physicalValidCumulantJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc (k := 1) (by decide) physicalMeanEndpointOrder N mark
  obtain ⟨D,hD,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (L := 1) (n := 1) hα
  refine ⟨D*C,L₀,mul_nonneg hD hC,hL₀,?_⟩
  intro φ W r₀ ε Bclamp L hr₀ hε hBclamp hL strength counterterm i Q s hStep T hsT
    r R hr hT U raw valid μ F S hR hPrefix hRadius hRatio hPost hPostNext hGeom hRare hF₀ hF₁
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
  obtain ⟨hπ,hSmooth,hWidth,hSmall,hΔ,hReach⟩ := hGeom
  have h := hJump φ W hBclamp hε (hr T) hL strength counterterm (Q (i+1)) hSR (hSR.trans hR)
    hπ hSmooth hWidth hSmall hΔ hReach hRare' hBefore' hAfter
  let F' (l : ℕ) := physicalRelativeCumulant (μ l) hT
    (physicalScreenedCumulantOperatorSlots hm S.radius_pos mark (raw l)) physicalMeanEndpointOrder
  have hK : cutoffGreenLog m hm r₀ u = cutoffGreen m (S.radius^2) hm (pow_pos S.radius_pos 2) :=
    cutoffGreenLog_eq_of_radius hm hr₀ S.radius_pos hRadius
  have hF (l : ℕ) : F l u = F' l := by
    let A := physicalScreenedCumulantOperatorSlots hm S.radius_pos mark (raw l)
    have hEq : (fun (_ : Fin 1) ω => effectiveMarked (cutoffGreenLog m hm r₀ u) ((valid l).operator ω)) =
        fun i => A i ∘ validScreeningSample := by
      funext i ω
      change effectiveMarked (cutoffGreenLog m hm r₀ u) ((valid l).operator ω) = A i (validScreeningSample ω)
      rw [hK,physicalScreeningValidOnProduct_operator]
      rfl
    funext z
    change physicalRelativeCumulant (μ l) hT _ physicalMeanEndpointOrder z = _
    rw [hEq]
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L (Q l) hT A)
      (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
  have hNorm : scaledCumulantNorm 0 R (fun z => F (i+1) u z-F i u z) ≤ C*L⁻¹^N := by
    have hp : cumulantScalePower 1 mark = 0 := by simp [mark,cumulantScalePower,cumulantSlotCount]
    change scaledCumulantNorm (cumulantScalePower 1 mark) R _ ≤ C*(R/S.radius)^(cumulantScalePower 1 mark)*L⁻¹^N at h
    simp only [hp,zpow_zero,mul_one] at h
    rw [hF i,hF (i+1)]
    dsimp only [F',μ,raw] at *
    rw [hPrefix] at h
    exact h
  refine (hProj (hr T) 0 (fun z => F (i+1) u z-F i u z) (hF₁.sub hF₀)).trans ?_
  exact (mul_le_mul_of_nonneg_left hNorm hD).trans_eq (by ring)

end FixedMass
