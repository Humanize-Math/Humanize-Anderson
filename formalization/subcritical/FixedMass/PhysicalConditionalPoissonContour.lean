import FixedMass.PhysicalConditionalContourBound
import FixedMass.PhysicalConditionalPhaseSum
import FixedMass.PhysicalLikelihoodRegularity

/-! Conditional contour identity for the actual Poisson insertion
activation, with the finite history sum inside the height integral. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalConditionalPoissonContour_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 1300000 in
theorem integral_actual_inserted_phase_eq_contour
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    (X Y : History ss → UnitTorusOperator) (D : UnitTorusOperator)
    (hX : ∀ b u w, ⟪X b u,w⟫_ℂ = ⟪u,X b w⟫_ℂ)
    (hY : ∀ b u w, ⟪Y b u,w⟫_ℂ = ⟪u,Y b w⟫_ℂ)
    (hD : ∀ u w, ⟪D u,w⟫_ℂ = ⟪u,D w⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g)
    (K : ℝ≥0) (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (q : ScreeningRadius) (hqδ : 0 < q.delta) (x : UnitTorus)
    (P : History ss → ScreeningPotentialSection ℝ) (hP : ∀ b, LipschitzWith K (P b).operator) :
    let θ (b : History ss) (t : ℝ) := activationProbability q.delta (screeningEnergy m hm q (P b) t x)
    let p (b : History ss) (t : ℝ) := historyWeight m hm t t ss U V b*θ b t
    let w (b : History ss) (t : ℝ) := gaussianPDFReal 0 v t*p b t
    let Δ (b : History ss) (z : ℂ) := localGaussianPhase m hm (Y b) D σ η g s f z -
      localGaussianPhase m hm (X b) D σ η g s f z
    let R (y : ℝ) := ∑ b : History ss, ∫ t : ℝ, ((deriv (w b) t : ℝ) : ℂ)*
      Δ b ((t : ℂ)+(y : ℂ)*Complex.I)
    let F (u : ℝ × HistoryMarks ss) := realizedHistory m hm u.1 u.1 ss U V u.2
    let μ := (gaussianReal 0 v).prod (historyMarkLaw ss)
    IntervalIntegrable R volume 0 1 ∧
      (∫ u : ℝ × HistoryMarks ss, (θ (F u) u.1 : ℂ)*Δ (F u) (u.1 : ℂ) ∂μ) =
        (∫ u : ℝ × HistoryMarks ss, (θ (F u) u.1 : ℂ)*Δ (F u) ((u.1 : ℂ)+Complex.I) ∂μ) +
          Complex.I*∫ y in Ioc (0 : ℝ) 1, R y := by
  intro θ p w Δ R F μ
  have hθLip (b : History ss) : ∃ ℓ : ℝ≥0, LipschitzWith ℓ (θ b) :=
    exists_lipschitzWith_physicalActivation m hm q (P b) K hqδ (hP b) x
  have hθM (b : History ss) : Measurable (θ b) :=
    (hθLip b).choose_spec.continuous.measurable
  have hθB (b : History ss) (t : ℝ) : 0 ≤ θ b t ∧ θ b t ≤ 1 :=
    ⟨activationProfile_nonneg _,activationProfile_le_one _⟩
  have hLip (b : History ss) : ∃ ℓ : ℝ≥0, LipschitzWith ℓ (p b) :=
    exists_lipschitzWith_historyWeight_mul_activation m hm K ss U V (P b)
      hU hV (hP b) hδ q hqδ x b
  have hP₀ (b : History ss) (t : ℝ) : 0 ≤ p b t ∧ p b t ≤ 1 := by
    have hW := historyWeight_nonneg m hm t t ss U V b
    have hMass := measure_realizedHistoryFiber m hm t t ss U V b
    have hN : ENNReal.ofReal (historyWeight m hm t t ss U V b) ≤ 1 := by
      rw [← hMass]
      exact prob_le_one
    have hB := ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by simpa using hN)
    exact ⟨mul_nonneg hW (hθB b t).1,(mul_le_of_le_one_right hW (hθB b t).2).trans hB⟩
  have hNorm (b : History ss) (z : ℂ) (hz : 0 ≤ z.im) : ‖Δ b z‖ ≤ 2 :=
    norm_localGaussianPhase_sub_le_two m hm (X b) (Y b) D (hX b) (hY b) hD hσ hη hg s f hz
  have hTopCont (b : History ss) : Continuous (fun t : ℝ ↦ Δ b ((t : ℂ)+Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hz : 0 ≤ ((t : ℂ)+Complex.I).im := by simp
    have hC : ContinuousAt (Δ b) ((t : ℂ)+Complex.I) :=
      ((differentiableAt_localGaussianPhase m hm (Y b) D (hY b) hD hσ hη g s f hz).sub
        (differentiableAt_localGaussianPhase m hm (X b) D (hX b) hD hσ hη g s f hz)).continuousAt
    have hLine : ContinuousAt (fun x : ℝ ↦ (x : ℂ)+Complex.I) t :=
      (by fun_prop : Continuous (fun x : ℝ ↦ (x : ℂ)+Complex.I)).continuousAt
    change ContinuousAt ((Δ b) ∘ (fun x : ℝ ↦ (x : ℂ)+Complex.I)) t
    exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ)+Complex.I) (x := t) hC hLine
  let Z (t : ℝ) (b : History ss) := (θ b t : ℂ)*Δ b ((t : ℂ)+Complex.I)
  have hZM (b : History ss) : Measurable (fun t ↦ Z t b) :=
    (Complex.continuous_ofReal.measurable.comp (hθM b)).mul (hTopCont b).measurable
  have hZB (t : ℝ) (b : History ss) : ‖Z t b‖ ≤ 2 := by
    dsimp only [Z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hθB b t).1]
    exact (mul_le_mul_of_nonneg_left (hNorm b _ (by simp)) (hθB b t).1).trans
      (mul_le_of_le_one_left (by norm_num) (hθB b t).2)
  have hFirst := integral_inserted_phase_eq_sum_contours m hm ss U V hv s f X Y D hX hY hD
    hσ hη hg θ hθM hθB hLip
  have hTop := integral_realizedHistory_gaussianMarks_density m hm ss U V v hv Z hZM hZB
  have hW (b : History ss) :
      Continuous (fun t ↦ (w b t : ℂ)) ∧ Integrable (fun t ↦ (w b t : ℂ)) ∧
        Integrable (fun t : ℝ ↦ ((deriv (w b) t : ℝ) : ℂ)) := by
    obtain ⟨ℓ,hℓ⟩ := hLip b
    have h := centeredGaussian_mul_lipschitzProbability_hasContourData v hv (p b) hℓ (hP₀ b)
    exact ⟨h.1,h.2.2.1,h.2.2.2.1⟩
  let H (b : History ss) (y : ℝ) := ∫ t : ℝ, ((deriv (w b) t : ℝ) : ℂ)*Δ b ((t : ℂ)+(y : ℂ)*Complex.I)
  have hIntH (b : History ss) : IntegrableOn (H b) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_localGaussianPhase_sub_mul_weight m hm (X b) (Y b) D (hX b) (hY b) hD
        hσ hη hg s f (fun t : ℝ ↦ ((deriv (w b) t : ℝ) : ℂ)) (hW b).2.2)
  have hTopTerm (b : History ss) :
      Integrable (fun t : ℝ ↦ (w b t : ℂ)*Δ b ((t : ℂ)+Complex.I)) :=
    ((hW b).2.1.norm.mul_const 2).mono' ((hW b).1.mul (hTopCont b)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hNorm b _ (by simp)) (norm_nonneg _)))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (integrable_finset_sum _ (fun b _ ↦ hIntH b)),?_⟩
  have hTopEq :
      (∫ u : ℝ × HistoryMarks ss, Z u.1 (F u) ∂μ) =
        ∑ b : History ss, ∫ t, (w b t : ℂ)*Δ b ((t : ℂ)+Complex.I) := by
    refine hTop.trans ?_
    calc
      _ = ∫ t, ∑ b : History ss, (w b t : ℂ)*Δ b ((t : ℂ)+Complex.I) :=
        integral_congr_ae (ae_of_all _ fun t ↦ Finset.sum_congr rfl fun b _ ↦ by
          simp only [w,p,Z,Complex.ofReal_mul,mul_assoc])
      _ = _ := integral_finset_sum _ fun b _ ↦ hTopTerm b
  refine hFirst.trans ?_
  change (∑ b : History ss, ((∫ t, (w b t : ℂ)*Δ b ((t : ℂ)+Complex.I)) +
    Complex.I*∫ y in Ioc (0 : ℝ) 1, H b y)) =
    (∫ u : ℝ × HistoryMarks ss, Z u.1 (F u) ∂μ) + Complex.I*∫ y in Ioc (0 : ℝ) 1, ∑ b, H b y
  rw [hTopEq,Finset.sum_add_distrib,← Finset.mul_sum,integral_finset_sum _ (fun b _ ↦ hIntH b)]

end PhysicalCoupledLocationStage
end FixedMass
