import FixedMass.PhysicalNonlinearPointStageRate
import FixedMass.PhysicalNonlinearPointSuffixTail

/-! The physical late pointwise remainder from the genuine rough and
activation inputs. It uses the same full configuration at every stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalNonlinearLatePointSuffix_le
    {m δ α c A z₁ B d J : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ℓ n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (ℓ+n) → ScreeningRadius)
      {L r₀ R θ z₀ z : ℝ}, 1 ≤ L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 < z → z₀ ≤ z → 1 ≤ L*z^2 →
      ∀ (hr₀ : 0 < r₀) (hθ : 0 < θ), 0 < R →
      ∀ (a b : Fin (n+1) → ℝ), Monotone a → (∀ i : Fin n, b i.castSucc = a i.succ) →
      (∀ i, a i ≤ b i ∧ b i-a i ≤ 1) →
      (∀ i : Fin n, cutoffTime r₀ (a i.succ) = (q (Fin.natAdd ℓ i)).radius^2) →
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningSuffixSection m hm U q
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos (a i))) δ ((U' i).operator p)) →
      (∀ i : Fin (n+1), ∀ᵐ p ∂μ, ∀ v ∈ Icc (a i) (b i),
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos v)) δ ((U' i).operator p)) →
      (∀ (i : Fin (n+1)) (v : ℝ), v ∈ Ioc (a i) (b i) → let ρ := r₀*Real.exp v;
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ) →
      (∀ (i : Fin (n+1)) (v : ℝ), v ∈ Ioc (a i) (b i) →
        ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc z₀ z₁ →
          μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos v))))
            (r₀*Real.exp v) t (ordinaryEffectivePath hm r₀ (U' i).operator v) x)ᶜ ≤
              ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      (∀ i : Fin n,
        let u := physicalStagePrefix q (Fin.natAdd ℓ i)
        let j := u (Fin.last (Fin.natAdd ℓ i).val)
        let ρ := j.radius
        let ν := physicalScreeningProductLaw P L u
        let U₀ := physicalScreeningPrefixSection m hm U u
        let U₁ := physicalScreeningOnProduct m hm U u
        j.width = B*ρ ∧ j.width ≤ 8 ∧ 0 < j.delta ∧
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ ∧
        (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
          {ω | screeningEnergy m hm j (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
            5*j.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₀.operator ω)) ∧
        (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm j.radius_pos δ (U₁.operator ω))) →
      ∀ (x y : UnitTorus),
      let V (i : Fin (n+1)) (v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
        R^6*(physicalHeatSmoothedKernel hθ (ordinaryEffectivePath hm r₀ (U' i).operator v p) (x,y)).re
      μ.real {p | ((n:ℝ)+1)*C*z^2 <
        |centeredKernelStatistic μ (V (Fin.last n) (b (Fin.last n))) p-centeredKernelStatistic μ (V 0 (a 0)) p|} ≤
          ((n:ℝ)+1)*(2*Real.exp (-(J*L*z^2))) := by
  obtain ⟨C,hC,hFlow⟩ := exists_measure_centered_physicalNormalizedPointFlowInterval_le hm hδ hα hα' hc hA hz₁ hJ
  obtain ⟨D,hD,hJump⟩ := exists_measure_centered_physicalOrdinaryStageJumpPoint_le hm hδ hα hB hd hJ
  refine ⟨C+D,by positivity,?_⟩
  intro Ω _ P _ ℓ n U q L r₀ R θ z₀ z hL hz₀hz hz₀z₁ hz hzz hScale hr₀ hθ hR
    a b ha hb hLen hCut μ U' hPost hG hShape hTail hStage x y V
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let E := Real.exp (-(J*L*z^2))
  let X (i : Fin (n+1)) (u v : ℝ) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    ∫ t in u..v, physicalNormalizedPointFlow hm hr₀ hθ (U' i) R x y p t
  let Y (i : Fin n) (p : Ω × (Fin (ℓ+n) → UnitTorusCandidate)) :=
    V i.succ (a i.succ) p - V i.castSucc (a i.succ) p
  have hX (i : Fin (n+1)) :
      μ.real {p | C*z^2 < |centeredKernelStatistic μ (X i (a i) (b i)) p|} ≤ E :=
    hFlow μ (zero_lt_one.trans_le hL) hz₀hz hz₀z₁ hz hzz hScale hr₀ hθ hR
      (hLen i).1 (hLen i).2 (U' i) (hShape i)
      (fun v hv ↦ (hG i).mono (fun p hp ↦ hp v ⟨hv.1.le,hv.2⟩)) (hTail i) x y
  have hY (i : Fin n) : μ.real {p | D*z^2 < |centeredKernelStatistic μ (Y i) p|} ≤ E := by
    obtain ⟨hWidth,hSmall,hΔ,hρR,hρHalf,hπ,hTime,hOut,hRare,hGap₀,hGap₁⟩ := hStage i
    have h := hJump P U q (Fin.natAdd ℓ i) hL hR hz hScale hr₀ (hCut i) hWidth hSmall hΔ
      hρR hρHalf hπ hTime hOut hRare hGap₀ hGap₁ x y
    simpa only [Y,V,U',ordinaryEffectivePath,physicalScreeningSuffixSection,physicalScreeningOnSchedulePrefix_operator,
      Nat.add_succ] using h
  exact measure_physicalNormalizedPoint_suffix_le hm hr₀ hθ hδ U q a ha (hLen (Fin.last n)).1
    R x y hC.le hD.le (Real.exp_nonneg _) hPost
    (fun i ↦ by simpa only [hb i] using hG i.castSucc) (hG (Fin.last n))
    (fun i ↦ by simpa only [hb i] using hX i.castSucc) hY (hX (Fin.last n))

end FixedMass
