import FixedMass.PhysicalCountertermContinuation
import FixedMass.PhysicalInsertedGap
import FixedMass.ScreeningEnergyLaw

/-! In the counterterm shooting path the only probability input to the
inserted mean variation is the pre-update activation probability. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1100000 in
theorem exists_physicalCountertermMeanPiece_odd_diff_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C L r₀ : ℝ)
      {n j : ℕ} (hj : j < n) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ)
      (B' rate : ℝ),
      let b := q ⟨j,hj⟩
      let q₀ := q ∘ Fin.castLE hj.le
      let μ₀ := physicalScreeningProductLaw P L q₀
      let U₀ := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q₀
      0 ≤ B' → 0 < b.delta → b.width = B'*b.radius → b.radius ≤ b.width/16 →
      b.width ≤ 8 → b.radius ≤ 1 → 2*Real.pi*b.radius ≤ 1 →
      μ₀ {ω | screeningEnergy m hm b U₀ ω 0 < 5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) →
      (∀ᵐ ω ∂μ₀, physicalScreeningGapAt m hm b.radius_pos δ (U₀.operator ω)) →
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        let F := physicalCountertermMeanPiece P L m hm r₀ hB strength ε
          (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2) (2*j+1) C
        |F w-F v| ≤ K*(((2*(1+2*B'))^4*L^2)*Real.exp (-(rate*L))+
          Real.exp (-((B'/8)^4*L^2)))*|w-v| := by
  obtain ⟨K,hK,hVariation⟩ := exists_physicalInsertedMeanPath_variation_bound hm hδ
  refine ⟨K,hK,?_⟩
  intro Ω _ P _ φ W B ε hB hε strength C L r₀ n j hj q s B' rate b q₀ μ₀ U₀
    hB' hδb hWidth hWide hSmall hr hStep hRare hGap v hv w hw F
  let q' := physicalStagePrefix q ⟨j,hj⟩
  let T (C : ℝ) := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
  have hBq : q' (Fin.last j) = b := congrArg q (Fin.ext rfl)
  have hPq : q' ∘ Fin.castSucc = q₀ := funext (fun k ↦ congrArg q (Fin.ext rfl))
  have hRareAll (x : UnitTorus) :
      μ₀ {ω | screeningEnergy m hm b U₀ ω x < 5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) := by
    exact (measure_physicalScreeningEnergy_lt_eq φ W m hm hB hε strength C L q₀ b x 0 (5*b.delta)).trans_le hRare
  letI : IsProbabilityMeasure μ₀ := physicalScreeningProductLaw_isProbabilityMeasure P L q₀
  have hFull := ae_physicalInsertedGap_of_prefixGap μ₀ hm b U₀ L hGap
  have hJV : |physicalInsertedMeanPath P L m hm q' T unitTorusConstantDomain (C,w) -
        physicalInsertedMeanPath P L m hm q' T unitTorusConstantDomain (C,v)| ≤
      K*(((2*(1+2*B'))^4*L^2)*Real.exp (-(rate*L))+Real.exp (-((B'/8)^4*L^2)))*|w-v| := by
    have h := hVariation P q' T L B' rate C
    dsimp only at h
    simp only [hBq,hPq] at h
    exact h hB' hδb hWidth hWide hSmall hr hStep hRareAll
      (hFull.mono (fun _ hp t ht ↦ hp t ht.1)) v hv w hw
  have hF (t : ℝ) : F t = physicalInsertedMeanPath P L m hm q' T unitTorusConstantDomain (C,t) :=
    physicalCountertermMeanPiece_odd P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε) hj q s _ C t
  rwa [hF w,hF v]

end FixedMass
