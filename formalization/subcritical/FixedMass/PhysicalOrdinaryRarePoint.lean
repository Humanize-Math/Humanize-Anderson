import FixedMass.PhysicalSmallThresholdActualNet
import FixedMass.PhysicalSmallThresholdRoughNet

/-! A failure of the ordinary rough estimate supplies one deterministic
nearby pair with a genuine uncentered heat-kernel large deviation. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

private theorem measureReal_exists_large_point_of_cover
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (D : I → Set Ω) {a b : ℝ} (hCover : A ≤ᵐ[μ] ⋃ i, D i)
    (hLower : a ≤ μ.real A) (hCard : (Fintype.card I : ℝ)*b < a) :
    ∃ i, b < μ.real (D i) := by
  by_contra! h
  apply (not_lt_of_ge hLower) (?_ : μ.real A < a)
  have hReal := ENNReal.toReal_mono (measure_ne_top μ (⋃ i, D i)) (measure_mono_ae hCover)
  refine (hReal.trans ((measureReal_iUnion_fintype_le D).trans ?_)).trans_lt hCard
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ b) (fun i _ ↦ h i))

set_option maxHeartbeats 1700000 in
theorem exists_eventually_physicalOrdinaryRarePoint_of_badRough
    {m δ α strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) :
    ∃ B > 0, ∀ {loss budget : ℝ}, 0 < loss → 0 < budget →
    ∀ᶠ L : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] {r z c : ℝ} {k₀ : ℕ},
      ∀ (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      1 ≤ k₀ → 0 < z → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (o : UnitTorus),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      Real.exp (-(c*L*z^2)) ≤ μ.real (physicalRoughKernelGood ht r z V o)ᶜ →
      ∃ x y : UnitTorus, dist x o ≤ 3*r ∧ dist x y/r ≤ (B+2)*(1+|Real.log z|) ∧
        Real.exp (-((c+budget)*L*z^2)) <
          μ.real {ω | (1-loss)*z <
            |r^6*(1+dist x y/r)^16*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re|} := by
  obtain ⟨B,hB,hFar⟩ := exists_physical_smallThreshold_weighted_point_le_far hm hδ hα
  refine ⟨B,hB,?_⟩
  intro loss budget hLoss hBudget
  obtain ⟨C,hC,hGrid⟩ := eventually_exists_physicalSmallThreshold_actual_anchoredNet hm hδ hα hB.le hstrength hLoss
  filter_upwards [hGrid,eventually_ge_atTop (1:ℝ),
    eventually_nonlinear_polynomial_net_le_exp hstrength hC (half_pos hBudget) 32] with L hGrid' hL hPoly
  intro Ω _ μ _ r z c k₀ hr hr₁ hπ hTime hLr hk₀ hz hzt hz₁ U o hGap K ht V hLower
  obtain ⟨I,inst,x,y,hCard,hNear,hAnchor,hApprox⟩ := hGrid' hr hr₁ hπ hTime hLr hk₀ hzt hz₁ o
  letI : Fintype I := inst
  let F (i : I) (ω : Ω) := r^6*(1+dist (x i) (y i)/r)^16*
    (physicalHeatSmoothedKernel ht (V ω) (x i,y i)).re
  let D (i : I) := {ω | (1-loss)*z < |F i ω|}
  have hCover : (physicalRoughKernelGood ht r z V o)ᶜ ≤ᵐ[μ] ⋃ i, D i := by
    filter_upwards [hGap] with ω hω hBad
    by_contra hNo
    apply hBad
    intro a ha b
    by_cases hFar' : B*(1+|Real.log z|) ≤ dist a b/r
    · have h := hFar hr hr₁ hπ hTime U ω hω a b hz hz₁ hFar'
      have hF : physicalRoughKernelEnvelope ht r (V ω) a b ≤ z/2 := by
        dsimp only [physicalRoughKernelEnvelope,V]
        simpa only [mul_comm (r^6)] using h
      exact hF.trans (by linarith only [hz])
    · obtain ⟨i,hi⟩ := hApprox U ω hr hω a ha b (lt_of_not_ge hFar')
      have hi' : |F i ω| ≤ (1-loss)*z := le_of_not_gt (fun h ↦ hNo (mem_iUnion.2 ⟨i,h⟩))
      let Z := physicalHeatSmoothedKernel ht (V ω) (x i,y i)
      have hZ : (Z.re : ℂ) = Z :=
        physicalHeatSmoothedKernel_effectivePotential_real hm hδ hr ht U ω hω (x i) (y i)
      have hReal : ‖Z‖ = |Z.re| := (congrArg norm hZ).symm.trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))
      have hEnv : physicalRoughKernelEnvelope ht r (V ω) (x i) (y i) = |F i ω| := by
        change r^6*(1+dist (x i) (y i)/r)^16*‖Z‖ = |r^6*(1+dist (x i) (y i)/r)^16*Z.re|
        have hW : 0 ≤ r^6*(1+dist (x i) (y i)/r)^16 := by positivity
        rw [hReal,abs_mul,abs_of_nonneg hW]
      exact hi.trans ((add_le_add_right ((hEnv.trans_le hi')) _).trans_eq (by ring))
  have hNet : (Fintype.card I : ℝ)*Real.exp (-((c+budget)*L*z^2)) < Real.exp (-(c*L*z^2)) := by
    refine (mul_le_mul_of_nonneg_right (hCard.trans (hPoly hk₀ hzt)) (Real.exp_nonneg _)).trans_lt ?_
    rw [← Real.exp_add,Real.exp_lt_exp]
    have hPos := mul_pos (mul_pos (half_pos hBudget) (zero_lt_one.trans_le hL)) (sq_pos_of_pos hz)
    nlinarith only [hPos]
  obtain ⟨i,hi⟩ := measureReal_exists_large_point_of_cover μ _ D hCover hLower hNet
  exact ⟨x i,y i,hAnchor i,hNear i,hi⟩

theorem centeredKernelStatistic_large_of_large_with_mean_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
    {z loss extra : ℝ} (hMean : |∫ ω, F ω ∂μ| ≤ extra*z) :
    {ω | (1-loss)*z < |F ω|} ⊆
      {ω | (1-loss-extra)*z < |centeredKernelStatistic μ F ω|} := by
  intro ω hω
  change (1-loss)*z < |F ω| at hω
  change (1-loss-extra)*z < |centeredKernelStatistic μ F ω|
  have hTriangle : |F ω| ≤ |centeredKernelStatistic μ F ω|+|∫ p, F p ∂μ| := by
    have hEq : F ω = centeredKernelStatistic μ F ω+(∫ p, F p ∂μ) := by
      dsimp only [centeredKernelStatistic]
      ring
    exact (congrArg abs hEq).le.trans (abs_add _ _)
  linarith only [hω,hMean,hTriangle]

end FixedMass
