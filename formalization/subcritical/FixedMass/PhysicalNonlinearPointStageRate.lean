import FixedMass.PhysicalNonlinearPointStageLaw

/-! The terminal pointwise bound on a modification, evaluated as a
centered difference in the original full schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_measure_centered_physicalOrdinaryStageJumpPoint_le
    {m δ α B d J : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (i : Fin n)
      {L R θ r₀ v z : ℝ}, 1 ≤ L → 0 < R → 0 < z → 1 ≤ L*z^2 → ∀ (hr₀ : 0 < r₀),
      let u := physicalStagePrefix q i
      let b := u (Fin.last i.val)
      let ρ := b.radius
      cutoffTime r₀ v = (q i).radius^2 →
      b.width = B*ρ → b.width ≤ 8 → 0 < b.delta →
      R/2 ≤ ρ → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ∀ (hOut : α*ρ^2 ≤ θ),
      (∀ x, physicalScreeningProductLaw P L (u ∘ Fin.castSucc)
        {ω | screeningEnergy m hm b (physicalScreeningOnProduct m hm U (u ∘ Fin.castSucc)) ω x <
          5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let ν := physicalScreeningProductLaw P L u
      let U₀ := physicalScreeningPrefixSection m hm U u
      let U₁ := physicalScreeningOnProduct m hm U u
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm b.radius_pos δ (U₀.operator ω)) →
      (∀ᵐ ω ∂ν, physicalScreeningGapAt m hm b.radius_pos δ (U₁.operator ω)) →
      ∀ (x y : UnitTorus),
      let hθ : 0 < θ := (mul_pos hα (sq_pos_of_pos b.radius_pos)).trans_le hOut
      let V (j : Fin (n+1)) (ω : Ω × (Fin n → UnitTorusCandidate)) :=
        R^6*(physicalHeatSmoothedKernel hθ
          (effectivePotential (cutoffGreenLog m hm r₀ v)
            (physicalScreeningPrefixOperator m hm U q (Nat.le_of_lt_succ j.isLt) ω)) (x,y)).re
      μ.real {ω | C*z^2 < |centeredKernelStatistic μ (fun ω ↦ V i.succ ω - V i.castSucc ω) ω|} ≤
        Real.exp (-(J*L*z^2)) := by
  obtain ⟨C,hC,h⟩ := exists_measure_centered_physicalOrdinaryLastJumpPoint_le hm hδ hα hB hd hJ
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ n U q i L R θ r₀ v z hL hR hz hScale hr₀ u b ρ hv hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare
    μ ν U₀ U₁ hGap₀ hGap₁ x y hθ V
  have hP := h P U u hL hR hz hScale hWidth hSmall hΔ hρR hHalf hπ hTime hOut hRare hGap₀ hGap₁ x y
  refine (measureReal_physicalOrdinaryStageJumpPoint_eq_prefix hm hr₀ hθ U q i L v R (C*z^2) x y hv).trans_le ?_
  exact hP

end FixedMass
