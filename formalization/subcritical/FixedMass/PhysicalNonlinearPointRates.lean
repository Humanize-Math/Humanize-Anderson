import FixedMass.PhysicalNonlinearPointInterval
import FixedMass.PhysicalNonlinearPointJump
import FixedMass.CoreStripCellAssembly
import FixedMass.NonlinearDirectMomentTail

/-! The terminal, comparable-radius point estimates retain the full
ordinary flow and jumps with their exact centering. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 3000 in
theorem exists_measure_centered_physicalNormalizedPointFlowInterval_le
    {m δ α c A z₁ J : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hJ : 0 < J) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {L r₀ R θ z₀ z a b : ℝ}, 0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 < z → z₀ ≤ z → 1 ≤ L*z^2 →
      ∀ (hr₀ : 0 < r₀) (hθ : 0 < θ), 0 < R → a ≤ b → b-a ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ s ∈ Ioc a b, let ρ := r₀*Real.exp s;
        R/2 ≤ ρ ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 ∧ α*ρ^2 ≤ θ) →
      (∀ s ∈ Ioc a b, ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω)) →
      (∀ s ∈ Ioc a b, ∀ (x : UnitTorus) (t : ℝ), t ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) t (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
            ENNReal.ofReal (A*Real.exp (-(c*L*t^2)))) →
      ∀ (x y : UnitTorus),
      let X (ω : Ω) := ∫ s in a..b, physicalNormalizedPointFlow hm hr₀ hθ U R x y ω s
      μ.real {ω | B*z^2 < |centeredKernelStatistic μ X ω|} ≤ Real.exp (-(J*L*z^2)) := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_abs_physicalNormalizedPointFlow_interval_pow_le hm hδ hα hα' hc hA hz₁
  let S := 2*B
  let D := 4*B*C^2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨Real.exp 1*(1+S+D*(J+1))+S+D,by positivity,?_⟩
  intro Ω _ μ _ L r₀ R θ z₀ z a b hL hz₀ hzUpper hz hzLow hScale hr₀ hθ hR hab hAb U hRadius hGap hTail x y X
  have hSZ : S*z₀^2 ≤ S*z^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hzLow 2) hS
  refine measure_centered_abs_gt_le_of_linear_pow_moments X hL hz hJ hScale hS hD (by positivity) hSZ ?_
  intro p hp
  obtain ⟨hI,hLe⟩ := hMom μ hL hz₀ hzUpper hr₀ hθ hR hab hAb U hRadius hGap hTail x y p hp
  exact ⟨hI,hLe.trans_eq (by congr 1; dsimp only [D,S]; ring)⟩

set_option maxHeartbeats 1800000 in
theorem exists_measure_centered_physicalOrdinaryLastJumpPoint_le
    {m δ α B d J : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
      {L R θ z : ℝ}, 1 ≤ L → 0 < R → 0 < z → 1 ≤ L*z^2 →
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      R/2 ≤ ρ → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ),
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)) ω x <
          5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator ω)) →
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator ω)) →
      ∀ (x y : UnitTorus),
      let hθ : 0 < θ := (mul_pos hα (sq_pos_of_pos hρ)).trans_le hOut
      let Q := physicalOrdinaryLastJumpKernel hm hρ hθ U₀ U₁
      let X ω := R^6*(Q ((x,y),ω)).re
      μ.real {ω | C*z^2 < |centeredKernelStatistic μ X ω|} ≤ Real.exp (-(J*L*z^2)) := by
  obtain ⟨D,hD,hMom⟩ := exists_integral_abs_physicalOrdinaryLastJumpPoint_pow_le hm hδ hα hB hd
  refine ⟨Real.exp 1*(1+D*(J+1))+D,by positivity,?_⟩
  intro Ω _ P _ n U q L R θ z hL hR hz hScale ρ hρ hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare μ U₀ U₁
    hGap₀ hGap₁ x y hθ Q X
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h := measure_centered_abs_gt_le_of_linear_pow_moments (μ := μ) X hL₀ hz hJ hScale
    (S₀ := 0) (S := 0) le_rfl hD le_rfl (by simp)
    (fun p hp ↦ by
      simpa only [zero_add] using hMom P U q hL hR hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare hGap₀ hGap₁ x y p hp)
  simpa only [add_zero,centeredKernelStatistic] using h

end FixedMass
