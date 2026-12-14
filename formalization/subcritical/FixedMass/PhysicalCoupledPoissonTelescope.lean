import FixedMass.PhysicalCoupledPoissonDecay
import FixedMass.PhysicalPoissonPhaseStages

/-! The finite phase telescope with the manuscript's
per-stage large-deviation exponent budget. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem sum_physicalPoisson_stage_bounds_le
    {ε c C p γ T : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c) (hC : 0 ≤ C)
    {n : ℕ} (hN : (n : ℝ) ≤ T*logCutoff ε) (q : Fin n → ScreeningRadius)
    (I b : Fin n → ℝ)
    (hBudget : ∀ i, 2*(1-scaleFraction ε c (q i).radius)+γ ≤ I i)
    (hStage : ∀ i, b i ≤ C*(logCutoff ε)^p*(q i).radius⁻¹^2*Real.exp (-(I i)*logCutoff ε)+2*Real.exp (-logCutoff ε)) :
    (∑ i, b i) ≤ (T*logCutoff ε)*
      ((C*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε)+2*Real.exp (-logCutoff ε)) := by
  let L := logCutoff ε
  let K := (C*c⁻¹^2)*L^p*Real.exp (-γ*L)+2*Real.exp (-L)
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hK : 0 ≤ K := by unfold K; positivity
  have hB (i : Fin n) : b i ≤ K := (hStage i).trans
    (add_le_add_right (physical_poisson_scale_contribution_le hε hε₁ hc (q i).radius_pos hC (hBudget i)) _)
  calc
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum fun i _ ↦ hB i
    _ = (n : ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hK

theorem tendsto_physicalPoisson_stage_budget_zero
    (T C c p : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun ε : ℝ ↦ (T*logCutoff ε)*
      ((C*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε)+2*Real.exp (-logCutoff ε))) cutoffFilter (𝓝 0) := by
  have h₀ : Tendsto (fun t : ℝ ↦ (T*C*c⁻¹^2)*(t^(p+1)*Real.exp (-γ*t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+1) γ hγ).const_mul (T*C*c⁻¹^2)
  have h₁ : Tendsto (fun t : ℝ ↦ (2*T)*(t^1*Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [one_mul,mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2*T)
  have hEq : ∀ᶠ t : ℝ in atTop, (T*t)*((C*c⁻¹^2)*t^p*Real.exp (-γ*t)+2*Real.exp (-t)) =
      (T*C*c⁻¹^2)*(t^(p+1)*Real.exp (-γ*t))+(2*T)*(t^1*Real.exp (-t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_add ht,Real.rpow_one]
    ring
  have h := (h₀.add h₁).congr' (hEq.mono fun _ hk ↦ hk.symm)
  simpa only [zero_add] using h.comp tendsto_logCutoff_atTop

theorem norm_physicalSchedulePhase_sub_initial_le_poisson_budget
    {Ω J : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2)
    {ε c C p γ T : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c) (hC : 0 ≤ C)
    (hN : (n : ℝ) ≤ T*logCutoff ε) (I : Fin n → ℝ)
    (hBudget : ∀ i, 2*(1-scaleFraction ε c (q i).radius)+γ ≤ I i)
    (hStages : ∀ i : Fin n,
      ‖physicalSchedulePhase P m hm U (q ∘ Fin.castLE i.isLt) σ g s f (logCutoff ε) -
        physicalSchedulePhase P m hm U (q ∘ Fin.castLE i.isLt.le) σ g s f (logCutoff ε)‖ ≤
        C*(logCutoff ε)^p*(q i).radius⁻¹^2*Real.exp (-(I i)*logCutoff ε)+2*Real.exp (-logCutoff ε)) :
    ‖physicalSchedulePhase P m hm U q σ g s f (logCutoff ε) -
      (∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
      (T*logCutoff ε)*
        ((C*c⁻¹^2)*(logCutoff ε)^p*Real.exp (-γ*logCutoff ε)+2*Real.exp (-logCutoff ε)) := by
  let b (i : Fin n) := C*(logCutoff ε)^p*(q i).radius⁻¹^2*Real.exp (-(I i)*logCutoff ε)+2*Real.exp (-logCutoff ε)
  let B (i : ℕ) := if hi : i < n then b ⟨i,hi⟩ else 0
  have hStep (k : ℕ) (hk : k+1 ≤ n) :
      ‖physicalSchedulePhase P m hm U (q ∘ Fin.castLE hk) σ g s f (logCutoff ε) -
        physicalSchedulePhase P m hm U (q ∘ Fin.castLE (Nat.le_of_succ_le hk)) σ g s f (logCutoff ε)‖ ≤ B k := by
    have h := hStages ⟨k,hk⟩
    simpa only [B,dif_pos (show k < n from hk)] using h
  refine (norm_physicalSchedulePhase_sub_initial_le_of_step_bounds P m hm U q σ g s f (logCutoff ε) B hStep).trans ?_
  rw [← Fin.sum_univ_eq_sum_range B]
  have hB (i : Fin n) : B i = b i := dif_pos i.isLt
  simp_rw [hB]
  exact sum_physicalPoisson_stage_bounds_le hε hε₁ hc hC hN q I b hBudget (fun _ ↦ le_rfl)

end
end FixedMass
