import FixedMass.PhysicalCoupledPoissonTelescope
import FixedMass.PhysicalPoissonWeightedStages

/-! The mixed geometric phase telescope has the same exponential
budget as the scalar resolvent phase. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem norm_physicalWeightedSchedulePhase_sub_initial_le_poisson_budget
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (β : Ω → ℂ) (hβ : Measurable β)
    {ε c C p γ T E : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hN : (n : ℝ) ≤ T*logCutoff ε) (I : Fin n → ℝ)
    (hBudget : ∀ i, 2*(1-scaleFraction ε c (q i).radius)+γ ≤ I i)
    (hStages : ∀ i : Fin n,
      ‖physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE i.isLt) σ g s f (logCutoff ε) β -
        physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE i.isLt.le) σ g s f (logCutoff ε) β‖ ≤
        C*(logCutoff ε)^p*(q i).radius⁻¹^2*Real.exp (-(I i)*logCutoff ε)+E*Real.exp (-logCutoff ε)) :
    ‖physicalWeightedSchedulePhase P m hm U q σ g s f (logCutoff ε) β -
      (∫ p, β p * physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
      (T*logCutoff ε)*((C*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε)+E*Real.exp (-logCutoff ε)) := by
  let L := logCutoff ε
  let B := (C*c⁻¹^2)*L^p*Real.exp (-γ*L)+E*Real.exp (-L)
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hB : 0 ≤ B := by unfold B; positivity
  have hStep (k : ℕ) (hk : k+1 ≤ n) :
      ‖physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f L β -
        physicalWeightedSchedulePhase P m hm U (q ∘ Fin.castLE (Nat.le_of_succ_le hk)) σ g s f L β‖ ≤ B := by
    let i : Fin n := ⟨k,hk⟩
    have h := physical_poisson_scale_contribution_le (p := p) hε hε₁ hc (q i).radius_pos hC (hBudget i)
    exact (hStages i).trans (add_le_add_right h _)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, B := norm_physicalWeightedSchedulePhase_sub_initial_le_of_step_bounds
      P m hm U q σ g s f L β hβ (fun _ ↦ B) hStep
    _ = (n : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hB

theorem tendsto_physicalWeightedPoisson_stage_budget_zero
    (T C c p E : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun ε : ℝ ↦ (T*logCutoff ε)*
      ((C*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε)+E*Real.exp (-logCutoff ε))) cutoffFilter (𝓝 0) := by
  have hE : Tendsto (fun ε : ℝ ↦ (T*(E-2))*(logCutoff ε*Real.exp (-logCutoff ε))) cutoffFilter (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_logCutoff_atTop
    simpa only [pow_one,mul_zero] using h.const_mul (T*(E-2))
  have h := (tendsto_physicalPoisson_stage_budget_zero T C c p hγ).add hE
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with ε
  ring

end
end FixedMass
