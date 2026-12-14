import FixedMass.PhysicalConditionalContour
import FixedMass.PhysicalCoupledGaussianMarksLaw

/-! Sum the analytic contour identity over the actual finite marked
screening histories. The two fixed-history potentials may be untruncated. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Interval NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalConditionalPhaseSum_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 850000 in
/-- Conditional insertion phase, before integrating the residual white
noise and unmarked candidate locations. The insertion multiplier is
the activation probability of the additional point for each history. -/
theorem integral_inserted_phase_eq_sum_contours
    (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    (X Y : History ss → UnitTorusOperator) (D : UnitTorusOperator)
    (hX : ∀ b u w, ⟪X b u,w⟫_ℂ = ⟪u,X b w⟫_ℂ)
    (hY : ∀ b u w, ⟪Y b u,w⟫_ℂ = ⟪u,Y b w⟫_ℂ)
    (hD : ∀ u w, ⟪D u,w⟫_ℂ = ⟪u,D w⟫_ℂ)
    {σ η g : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hg : 0 < g)
    (θ : History ss → ℝ → ℝ) (hθ : ∀ b, Measurable (θ b))
    (hθB : ∀ b t, 0 ≤ θ b t ∧ θ b t ≤ 1) :
    let p (b : History ss) (t : ℝ) := historyWeight m hm t t ss U V b*θ b t
    let Δ (b : History ss) (z : ℂ) := localGaussianPhase m hm (Y b) D σ η g s f z -
      localGaussianPhase m hm (X b) D σ η g s f z
    (∀ b, ∃ ℓ : ℝ≥0, LipschitzWith ℓ (p b)) →
    (∫ u : ℝ × HistoryMarks ss,
      (θ (realizedHistory m hm u.1 u.1 ss U V u.2) u.1 : ℂ) *
        Δ (realizedHistory m hm u.1 u.1 ss U V u.2) (u.1 : ℂ) ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) =
      ∑ b : History ss,
        ((∫ t, (gaussianPDFReal 0 v t*p b t : ℝ)*Δ b ((t : ℂ)+Complex.I)) +
          Complex.I*∫ y in Ioc (0 : ℝ) 1, ∫ t,
            ((deriv (fun x ↦ gaussianPDFReal 0 v x*p b x) t : ℝ) : ℂ)*
              Δ b ((t : ℂ)+(y : ℂ)*Complex.I)) := by
  intro p Δ hLip
  let ρ := gaussianPDFReal 0 v
  let F (t : ℝ) (b : History ss) := (θ b t : ℂ)*Δ b (t : ℂ)
  let w (b : History ss) (t : ℝ) : ℂ := ↑(ρ t*p b t)
  let w' (b : History ss) (t : ℝ) : ℂ := ↑(deriv (fun x ↦ ρ x*p b x) t)
  have hNorm (b : History ss) (z : ℂ) (hz : 0 ≤ z.im) : ‖Δ b z‖ ≤ 2 :=
    norm_localGaussianPhase_sub_le_two m hm (X b) (Y b) D (hX b) (hY b) hD hσ hη hg s f hz
  have hCont (b : History ss) : Continuous (fun t : ℝ ↦ Δ b (t : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (((differentiableAt_localGaussianPhase m hm (Y b) D (hY b) hD hσ hη g s f
        (z := (t : ℂ)) (by simp)).sub
        (differentiableAt_localGaussianPhase m hm (X b) D (hX b) hD hσ hη g s f
          (z := (t : ℂ)) (by simp))).continuousAt.comp
          (Complex.continuous_ofReal.continuousAt (x := t)))
  have hF (b : History ss) : Measurable (fun t ↦ F t b) :=
    (Complex.continuous_ofReal.measurable.comp (hθ b)).mul (hCont b).measurable
  have hFB (t : ℝ) (b : History ss) : ‖F t b‖ ≤ 2 := by
    dsimp only [F]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hθB b t).1]
    exact (mul_le_mul_of_nonneg_left (hNorm b _ (by simp)) (hθB b t).1).trans
      (mul_le_of_le_one_left (by norm_num) (hθB b t).2)
  have hH (b : History ss) (t : ℝ) : 0 ≤ p b t ∧ p b t ≤ 1 := by
    let W := historyWeight m hm t t ss U V b
    have hW₀ := historyWeight_nonneg m hm t t ss U V b
    have hW : W ≤ 1 := by
      have hMass := measure_realizedHistoryFiber m hm t t ss U V b
      have hN : ENNReal.ofReal W ≤ 1 := by rw [← hMass]; exact prob_le_one
      exact ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by simpa using hN)
    exact ⟨mul_nonneg hW₀ (hθB b t).1,
      (mul_le_of_le_one_right hW₀ (hθB b t).2).trans hW⟩
  have hReg (b : History ss) :
      Continuous (w b) ∧ (∀ᵐ t : ℝ, HasDerivAt (w b) (w' b t) t) ∧
      Integrable (w b) ∧ Integrable (w' b) ∧ Tendsto (w b) atTop (𝓝 0) ∧
      Tendsto (w b) atBot (𝓝 0) ∧
        ∀ a c : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (w b) (Icc a c) := by
    obtain ⟨ℓ,hℓ⟩ := hLip b
    exact centeredGaussian_mul_lipschitzProbability_hasContourData v hv (p b) hℓ (hH b)
  have hBoundary (b : History ss) :
      Integrable (fun t : ℝ ↦ w b t*Δ b (t : ℂ)) :=
    ((hReg b).2.2.1.norm.mul_const 2).mono'
      (((hReg b).1.mul (hCont b)).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hNorm b _ (by simp)) (norm_nonneg _))
  have hIdentity (b : History ss) :
      (∫ t, w b t*Δ b (t : ℂ)) =
        (∫ t, w b t*Δ b ((t : ℂ)+Complex.I)) +
          Complex.I*∫ y in Ioc (0 : ℝ) 1, ∫ t, w' b t*Δ b ((t : ℂ)+(y : ℂ)*Complex.I) := by
    obtain ⟨hc,hd,hi,hdi,hTop,hBot,hLoc⟩ := hReg b
    exact gaussian_vertical_weight_identity_of_localGaussianPhase_sub_locLip m hm (X b) (Y b) D
      (hX b) (hY b) hD hσ hη hg s f (w b) (w' b) hc hd hi hdi hTop hBot hLoc
  change (∫ u : ℝ × HistoryMarks ss,
    F u.1 (realizedHistory m hm u.1 u.1 ss U V u.2) ∂(gaussianReal 0 v).prod (historyMarkLaw ss)) = _
  rw [integral_realizedHistory_gaussianMarks_density m hm ss U V v hv F hF hFB]
  have hMerge (t : ℝ) (b : History ss) :
      ((ρ t*historyWeight m hm t t ss U V b : ℝ) : ℂ)*F t b = w b t*Δ b (t : ℂ) := by
    simp only [F,w,p,Complex.ofReal_mul,mul_assoc]
  calc
    _ = ∫ t, ∑ b : History ss, w b t*Δ b (t : ℂ) :=
      integral_congr_ae (ae_of_all _ fun t ↦ Finset.sum_congr rfl fun b _ ↦ hMerge t b)
    _ = ∑ b : History ss, ∫ t, w b t*Δ b (t : ℂ) :=
      integral_finset_sum _ (fun b _ ↦ hBoundary b)
    _ = _ := Finset.sum_congr rfl fun b _ ↦ hIdentity b

end PhysicalCoupledLocationStage
end FixedMass
