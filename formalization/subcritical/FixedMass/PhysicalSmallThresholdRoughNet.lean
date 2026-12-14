import FixedMass.PhysicalSmallThresholdSeparation
import FixedMass.PhysicalEffectiveKernelReal
import FixedMass.PhysicalNonlinearCenteredPath
import FixedMass.NonlinearScheduleLimits

/-! The finite physical net step of the strict small-threshold rough bound.
The normalized mean, linear statistic and nonlinear error add on each
configuration before taking a union over the net. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

theorem measureReal_physicalRoughKernelBad_antitone
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {t r a b : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (o : UnitTorus) (h : a ≤ b) :
    μ.real (physicalRoughKernelGood ht r b V o)ᶜ ≤ μ.real (physicalRoughKernelGood ht r a V o)ᶜ :=
  measureReal_mono (compl_subset_compl.mpr fun _ w x hx y ↦ (w x hx y).trans h)

set_option maxHeartbeats 1300000 in
theorem exists_measure_physicalSmallThresholdRough_le_of_net_with_error
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B > 0, ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
      {r z e : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      0 < z → z ≤ 1 → 0 ≤ e → ∀ (U : ScreeningPotentialSection Ω) (o : UnitTorus) (x y : I → UnitTorus),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      let F (i : I) (ω : Ω) := r^6*(1+dist (x i) (y i)/r)^16*(physicalHeatSmoothedKernel ht (V ω) (x i,y i)).re
      (∀ᵐ ω ∂μ, ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus,
        dist a b/r < B*(1+|Real.log z|) → ∃ i,
          physicalRoughKernelEnvelope ht r (V ω) a b ≤ physicalRoughKernelEnvelope ht r (V ω) (x i) (y i)+e) →
      (∀ i, |∫ ω, F i ω ∂μ| ≤ z/4) →
      ∀ (X : I → Ω → ℝ) (eLin eRem : ℝ),
      (∀ i, μ.real {ω | z/4 < |X i ω|} ≤ eLin) →
      (∀ i, μ.real {ω | z/4 < |centeredKernelStatistic μ (F i) ω-X i ω|} ≤ eRem) →
      μ.real (physicalRoughKernelGood ht r (3*z/4+e) V o)ᶜ ≤ (Fintype.card I : ℝ)*(eLin+eRem) := by
  obtain ⟨B,hB,hFar⟩ := exists_physical_smallThreshold_weighted_point_le_far hm hδ hα
  refine ⟨B,hB,?_⟩
  intro Ω I _ _ μ _ r z e hr hr₁ hπ hTime hz hz₁ he U o x y hGap K ht V F hNear hMean X eLin eRem hLin hRem
  let bad (i : I) := {ω | z/4 < |X i ω|} ∪ {ω | z/4 < |centeredKernelStatistic μ (F i) ω-X i ω|}
  have hCover : (physicalRoughKernelGood ht r (3*z/4+e) V o)ᶜ ≤ᵐ[μ] ⋃ i, bad i := by
    filter_upwards [hGap,hNear] with ω hω hNear'
    intro hp
    by_contra hb
    apply hp
    intro a ha b
    by_cases hFar' : B*(1+|Real.log z|) ≤ dist a b/r
    · have h := hFar hr hr₁ hπ hTime U ω hω a b hz hz₁ hFar'
      have hF : physicalRoughKernelEnvelope ht r (V ω) a b ≤ z/2 := by
        dsimp only [physicalRoughKernelEnvelope,V]
        simpa only [mul_comm (r^6)] using h
      exact hF.trans (by linarith only [hz,he])
    · obtain ⟨i,hi⟩ := hNear' a ha b (lt_of_not_ge hFar')
      have hB (i : I) : ω ∉ bad i := fun hi ↦ hb (mem_iUnion.2 ⟨i,hi⟩)
      have hLin' : |X i ω| ≤ z/4 := le_of_not_gt (fun h ↦ hB i (Or.inl h))
      have hRem' : |centeredKernelStatistic μ (F i) ω-X i ω| ≤ z/4 :=
        le_of_not_gt (fun h ↦ hB i (Or.inr h))
      have hN : |F i ω| ≤ 3*z/4 := by
        have hDecomp : F i ω = (∫ p, F i p ∂μ)+X i ω+(centeredKernelStatistic μ (F i) ω-X i ω) := by
          dsimp only [centeredKernelStatistic]
          ring
        rw [hDecomp]
        exact (abs_add _ _).trans ((add_le_add ((abs_add _ _).trans (add_le_add (hMean i) hLin')) hRem').trans_eq (by ring))
      let Z := physicalHeatSmoothedKernel ht (V ω) (x i,y i)
      have hZ : (Z.re : ℂ) = Z :=
        physicalHeatSmoothedKernel_effectivePotential_real hm hδ hr ht U ω hω (x i) (y i)
      have hReal : ‖Z‖ = |Z.re| := (congrArg norm hZ).symm.trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))
      have hWeight : 0 ≤ r^6*(1+dist (x i) (y i)/r)^16 := by positivity
      have hEnv : physicalRoughKernelEnvelope ht r (V ω) (x i) (y i) = |F i ω| := by
        change r^6*(1+dist (x i) (y i)/r)^16*‖Z‖ = |r^6*(1+dist (x i) (y i)/r)^16*Z.re|
        rw [hReal,abs_mul,abs_of_nonneg hWeight]
      exact hi.trans (add_le_add_right (hEnv.trans_le hN) _)
  have hReal := ENNReal.toReal_mono (measure_ne_top μ (⋃ i, bad i)) (measure_mono_ae hCover)
  refine hReal.trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ eLin+eRem) (fun i _ ↦
    (measureReal_union_le _ _).trans (add_le_add (hLin i) (hRem i)))).trans_eq ?_
  simp [mul_add]

set_option maxHeartbeats 1300000 in
theorem exists_measure_physicalSmallThresholdRough_le_of_net
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B > 0, ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
      {r z : ℝ} (hr : 0 < r), r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      0 < z → z ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (o : UnitTorus) (x y : I → UnitTorus),
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      let F (i : I) (ω : Ω) := r^6*(1+dist (x i) (y i)/r)^16*(physicalHeatSmoothedKernel ht (V ω) (x i,y i)).re
      (∀ᵐ ω ∂μ, ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus,
        dist a b/r < B*(1+|Real.log z|) → ∃ i,
          physicalRoughKernelEnvelope ht r (V ω) a b ≤ physicalRoughKernelEnvelope ht r (V ω) (x i) (y i)+z/4) →
      (∀ i, |∫ ω, F i ω ∂μ| ≤ z/4) →
      ∀ (X : I → Ω → ℝ) (eLin eRem : ℝ),
      (∀ i, μ.real {ω | z/4 < |X i ω|} ≤ eLin) →
      (∀ i, μ.real {ω | z/4 < |centeredKernelStatistic μ (F i) ω-X i ω|} ≤ eRem) →
      μ.real (physicalRoughKernelGood ht r z V o)ᶜ ≤ (Fintype.card I : ℝ)*(eLin+eRem) := by
  obtain ⟨B,hB,hMain⟩ := exists_measure_physicalSmallThresholdRough_le_of_net_with_error hm hδ hα
  refine ⟨B,hB,?_⟩
  intro Ω I _ _ μ _ r z hr hr₁ hπ hTime hz hz₁ U o x y hGap K ht V F hNear hMean X eLin eRem hLin hRem
  have h := hMain μ hr hr₁ hπ hTime hz hz₁ (show 0≤z/4 by positivity) U o x y hGap hNear hMean X eLin eRem hLin hRem
  have hz' : 3*z/4+z/4=z := by ring
  simpa only [hz'] using h

theorem eventually_physicalSmallThreshold_net_error_lt_rough
    {strength a b c K : ℝ} (hstrength : 0 < strength) (hc : 0 < c) (hca : c < a) (hcb : c < b)
    (hK : 0 ≤ K) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {k₀ : ℕ} {z N : ℝ}, 1 ≤ k₀ → roughThreshold strength L k₀ ≤ z →
      N ≤ K*L^p →
      N*(Real.exp (-(a*L*z^2))+Real.exp (-(b*L*z^2))) < Real.exp (-(c*L*z^2)) := by
  let d := min a b
  let κ := (d-c)/2
  have hd : c < d := lt_min hca hcb
  have hκ : 0 < κ := half_pos (sub_pos.mpr hd)
  filter_upwards [eventually_nonlinear_polynomial_net_le_exp hstrength
    (show 0 ≤ 2*K by positivity) hκ p,eventually_ge_atTop (1:ℝ)] with L hNet hL
  intro k₀ z N hk₀ hz hN
  have hZ : 0 < z := (by dsimp only [roughThreshold]; have := Real.log_nonneg hL; positivity :
    0 < roughThreshold strength L k₀).trans_le hz
  let M := L*z^2
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le hL) (sq_pos_of_pos hZ)
  have hLin : Real.exp (-(a*L*z^2)) ≤ Real.exp (-d*M) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = -a*M := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hM.le
  have hRem : Real.exp (-(b*L*z^2)) ≤ Real.exp (-d*M) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = -b*M := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hM.le
  calc
    _ ≤ (K*L^p)*(Real.exp (-(a*L*z^2))+Real.exp (-(b*L*z^2))) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ (2*K)*L^p*Real.exp (-d*M) :=
      (mul_le_mul_of_nonneg_left (add_le_add hLin hRem) (by positivity : 0 ≤ K*L^p)).trans_eq (by ring)
    _ ≤ Real.exp (κ*M)*Real.exp (-d*M) := mul_le_mul_of_nonneg_right
      (by simpa only [M,mul_assoc] using hNet hk₀ hz) (Real.exp_nonneg _)
    _ < _ := by
      rw [← Real.exp_add,Real.exp_lt_exp]
      change κ*M+(-d)*M < -(c*L*z^2)
      have hpos := mul_pos hκ hM
      dsimp only [κ,M] at *
      nlinarith only [hpos]

end FixedMass
