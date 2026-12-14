import FixedMass.PhysicalMarkedZeroModeBound
import FixedMass.PhysicalMarkedZeroModeJump
import FixedMass.ScreeningPrefixLaw

/-! The marked zero-mode jump for its two actual prefix laws, obtained
from the difference on the common physical sample. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem exists_norm_physicalMarkedZeroMode_prefix_jump_le {m δ α B d : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius) {L : ℝ},
      1 ≤ L →
      let r := (q (Fin.last n)).radius
      let hr := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*r → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      let μ₀ := physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ x, μ₀ {ω | screeningEnergy m hm (q (Fin.last n)) U₀ ω x < 5*(q (Fin.last n)).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      (∀ᵐ ω ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ₁, physicalScreeningGapAt m hm hr δ (U₁.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let e := torusOperatorMode 1 (0:Grid 4)
      let j₀ := ∫ ω,kernelPair (effectiveMarked K (U₀.operator ω)) e e ∂μ₀
      let j₁ := ∫ ω,kernelPair (effectiveMarked K (U₁.operator ω)) e e ∂μ₁
      ‖j₁-j₀‖ ≤ C*Real.exp (-((min (d/2) 1)*L)) := by
  obtain ⟨C,hC,hJump⟩ := exists_norm_physicalMarkedZeroMode_jump_le hm hδ hα hB hd
  obtain ⟨D,hD,hMean⟩ := exists_norm_integral_physicalMarkedZeroMode_le hm hδ hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ n U q L hL r hr hWidth hSmall hΔ hr₀ hπ hTime μ₀ μ₁ U₀ U₁ hRare hGap₀ hGap₁ K e j₀ j₁
  letI : IsProbabilityMeasure μ₀ := physicalScreeningProductLaw_isProbabilityMeasure P L _
  letI : IsProbabilityMeasure μ₁ := physicalScreeningProductLaw_isProbabilityMeasure P L _
  let Q : Ω × (Fin (n+1) → UnitTorusCandidate) → Ω × (Fin n → UnitTorusCandidate) :=
    Prod.fst ∘ screeningLastView
  let U₀' := physicalScreeningPrefixSection m hm U q
  let F₀ (ω : Ω × (Fin n → UnitTorusCandidate)) := kernelPair (effectiveMarked K (U₀.operator ω)) e e
  let F₁ (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := kernelPair (effectiveMarked K (U₁.operator ω)) e e
  let F₀' (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) := kernelPair (effectiveMarked K (U₀'.operator ω)) e e
  have hQ : MeasurePreserving Q μ₁ μ₀ :=
    measurePreserving_screeningPrefixView P L (Nat.le_succ n) q
  have hQop (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) : U₀'.operator ω = U₀.operator (Q ω) := rfl
  have hEq : F₀' = F₀ ∘ Q := funext fun ω => congrArg (fun A => kernelPair (effectiveMarked K A) e e) (hQop ω)
  have hGap₀' : ∀ᵐ ω ∂μ₁, physicalScreeningGapAt m hm hr δ (U₀'.operator ω) :=
    (hQ.quasiMeasurePreserving.ae hGap₀).mono fun ω hω => (hQop ω).symm ▸ hω
  have hr₁ : r ≤ 1 := hr₀.trans (by norm_num)
  have hF₀ := (hMean μ₀ hr hr₁ hπ hTime U₀ hGap₀).1
  have hF₁ := (hMean μ₁ hr hr₁ hπ hTime U₁ hGap₁).1
  have hF₀' : Integrable F₀' μ₁ := by
    rw [hEq]
    exact (hQ.integrable_comp hF₀.aestronglyMeasurable).2 hF₀
  have hInt : (∫ ω,F₀' ω ∂μ₁) = ∫ ω,F₀ ω ∂μ₀ := by
    rw [hEq]
    have hMeas : AEStronglyMeasurable F₀ (μ₁.map Q) := by
      rw [hQ.map_eq]
      exact hF₀.aestronglyMeasurable
    have h := integral_map hQ.measurable.aemeasurable hMeas
    rw [hQ.map_eq] at h
    exact h.symm
  have h := hJump P U q hL hWidth hSmall hΔ hr₀ hπ hTime hRare hGap₀' hGap₁
  change ‖∫ ω,kernelPair (effectiveMarked K (U₁.operator ω)-effectiveMarked K (U₀'.operator ω)) e e ∂μ₁‖ ≤ _ at h
  have hSub (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) :
      kernelPair (effectiveMarked K (U₁.operator ω)-effectiveMarked K (U₀'.operator ω)) e e = F₁ ω-F₀' ω := by
    simp only [F₁,F₀',kernelPair,ContinuousLinearMap.sub_apply,inner_sub_right]
  simp only [hSub] at h
  rwa [integral_sub hF₁ hF₀',hInt] at h

end FixedMass
