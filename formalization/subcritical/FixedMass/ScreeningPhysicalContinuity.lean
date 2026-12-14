import FixedMass.ScreeningPhysicalProperties
import FixedMass.ScreeningContinuity

/-! Affine counterterm dependence between activation thresholds. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

namespace ScreeningPotentialSection

variable {Ω : Type*} [MeasurableSpace Ω]

theorem operator_sub_scalar_of_value (U V : ScreeningPotentialSection Ω) (ω : Ω) (a : ℝ)
    (h : ∀ x, V.value (ω,x) = U.value (ω,x) - a) :
    V.operator ω = U.operator ω - (a : ℂ) • 1 := by
  ext f : 1
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  apply Lp.ext
  filter_upwards [V.operator_coe ω f, U.operator_coe ω f, Lp.coeFn_smul (a : ℂ) f,
    Lp.coeFn_sub (U.operator ω f) ((a : ℂ) • f)] with x hv hu hs hsub
  rw [hsub, Pi.sub_apply, hv, hu, hs, Pi.smul_apply, smul_eq_mul, h x, Complex.ofReal_sub, sub_mul]

end ScreeningPotentialSection

private theorem continuous_activation_scalar_shift {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (G : Set UnitTorus) (δ C₀ : ℝ) :
    Continuous (fun C : ℝ => activationProbability δ
      (unitTorusLocalEnergy m τ hm hτ (U - ((C - C₀ : ℝ) : ℂ) • 1) G)) := by
  by_cases h : Nonempty (unitTorusRayleighTest G)
  · letI := h
    simp_rw [unitTorusLocalEnergy_counterterm]
    exact (activationProbability_continuous δ).comp
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  · letI : IsEmpty (unitTorusRayleighTest G) := not_nonempty_iff.mp h
    simpa only [unitTorusLocalEnergy, iInf, range_eq_empty] using
      (continuous_const (y := activationProbability δ (sInf (∅ : Set ℝ))) :
        Continuous (fun _ : ℝ => activationProbability δ (sInf (∅ : Set ℝ))))

private theorem eventually_le_iff_of_ne {f : ℝ → ℝ} {a z : ℝ}
    (hf : ContinuousAt f a) (hz : z ≠ f a) : ∀ᶠ b in 𝓝 a, z ≤ f b ↔ z ≤ f a := by
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [hf.eventually (eventually_gt_nhds h)] with b hb
    exact iff_of_true hb.le h.le
  · filter_upwards [hf.eventually (eventually_lt_nhds h)] with b hb
    exact iff_of_false (not_le_of_gt hb) (not_le_of_gt h)

/-- No marks hit their activation thresholds along the realized path. -/
def physicalScreeningNoTies {Ω : Type*} [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m) (ω : Ω) :
    ScreeningPotentialSection Ω → List (ScreeningStep Ω) → Prop
  | _, [] => True
  | U, s :: ss =>
    (∀ j : Fin (s.candidates ω).1, ((s.candidates ω).2 j).2 ≠ activationProbability s.radius.delta
      (screeningEnergy m hm s.radius U ω ((s.candidates ω).2 j).1)) ∧
    physicalScreeningNoTies m hm ω (U.advance m hm s.radius s.candidates s.measurable_candidates) ss

private theorem eventually_advance_counterterm {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (C₀ : ℝ) (U : ScreeningPotentialSection Ω)
    (V : ℝ → ScreeningPotentialSection Ω) (s : ScreeningStep Ω)
    (hV : ∀ᶠ C in 𝓝 C₀, ∀ x, (V C).value (ω,x) = U.value (ω,x) - (C - C₀))
    (hNoTies : ∀ j : Fin (s.candidates ω).1,
      ((s.candidates ω).2 j).2 ≠ activationProbability s.radius.delta
        (screeningEnergy m hm s.radius U ω ((s.candidates ω).2 j).1)) :
    ∀ᶠ C in 𝓝 C₀, ∀ x,
      ((V C).advance m hm s.radius s.candidates s.measurable_candidates).value (ω,x) =
        (U.advance m hm s.radius s.candidates s.measurable_candidates).value (ω,x) - (C - C₀) := by
  let θ (C : ℝ) (x : UnitTorus) := activationProbability s.radius.delta
    (unitTorusLocalEnergy m (s.radius.radius ^ 2) hm (pow_pos s.radius.radius_pos 2)
      (U.operator ω - ((C - C₀ : ℝ) : ℂ) • 1) (Metric.closedBall x (s.radius.width / 2)))
  have hRef (x : UnitTorus) : θ C₀ x = activationProbability s.radius.delta
      (screeningEnergy m hm s.radius U ω x) := by
    simp only [θ, screeningEnergy, sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
  have hEach (j : Fin (s.candidates ω).1) :
      ∀ᶠ C in 𝓝 C₀, ((s.candidates ω).2 j).2 ≤ θ C ((s.candidates ω).2 j).1 ↔
        ((s.candidates ω).2 j).2 ≤ θ C₀ ((s.candidates ω).2 j).1 := by
    have hCont : Continuous (fun C => θ C ((s.candidates ω).2 j).1) :=
      continuous_activation_scalar_shift hm (pow_pos s.radius.radius_pos 2) (U.operator ω)
        (Metric.closedBall ((s.candidates ω).2 j).1 (s.radius.width / 2)) s.radius.delta C₀
    exact eventually_le_iff_of_ne hCont.continuousAt (by rw [hRef]; exact hNoTies j)
  have hAll := Filter.eventually_all.2 hEach
  filter_upwards [hV, hAll] with C hC hA
  have hOperator := U.operator_sub_scalar_of_value (V C) ω (C - C₀) hC
  have hEnergy (x : UnitTorus) : activationProbability s.radius.delta
      (screeningEnergy m hm s.radius (V C) ω x) = θ C x := by
    rw [screeningEnergy, hOperator]
  intro x
  have hIncrement : physicalScreeningIncrement m hm s.radius (V C) s.candidates (ω,x) =
      physicalScreeningIncrement m hm s.radius U s.candidates (ω,x) := by
    classical
    have hRegion : (x ∈ screeningRegion s.radius.width s.radius.delta
        (fun j => ((s.candidates ω).2 j).1) (fun j => ((s.candidates ω).2 j).2)
        (screeningEnergy m hm s.radius (V C) ω)) ↔
        (x ∈ screeningRegion s.radius.width s.radius.delta
          (fun j => ((s.candidates ω).2 j).1) (fun j => ((s.candidates ω).2 j).2)
          (screeningEnergy m hm s.radius U ω)) := by
      simp only [screeningRegion, mem_setOf_eq, hEnergy, hA, hRef]
    unfold physicalScreeningIncrement addScreeningPotential
    by_cases h : x ∈ screeningRegion s.radius.width s.radius.delta
        (fun j => ((s.candidates ω).2 j).1) (fun j => ((s.candidates ω).2 j).2)
        (screeningEnergy m hm s.radius (V C) ω)
    · rw [if_pos h, if_pos (hRegion.mp h)]
    · rw [if_neg h, if_neg (mt hRegion.mpr h)]
  change (V C).value (ω,x) - physicalScreeningIncrement m hm s.radius (V C) s.candidates (ω,x) =
    (U.value (ω,x) - physicalScreeningIncrement m hm s.radius U s.candidates (ω,x)) - (C - C₀)
  rw [hC x, hIncrement]
  ring

theorem physicalScreeningPath_eventually_counterterm {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (C₀ : ℝ) (U : ScreeningPotentialSection Ω)
    (V : ℝ → ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω))
    (hV : ∀ᶠ C in 𝓝 C₀, ∀ x, (V C).value (ω,x) = U.value (ω,x) - (C - C₀))
    (hNoTies : physicalScreeningNoTies m hm ω U ss) :
    ∀ᶠ C in 𝓝 C₀, ∀ x, (physicalScreeningPath m hm (V C) ss).value (ω,x) =
      (physicalScreeningPath m hm U ss).value (ω,x) - (C - C₀) := by
  induction ss generalizing U V with
  | nil => exact hV
  | cons s ss ih =>
    exact ih _ _ (eventually_advance_counterterm m hm ω C₀ U V s hV hNoTies.1) hNoTies.2

theorem physicalScreeningPath_clamped_operator_eventually_counterterm {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (ω : Ω) (C₀ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (strength ε : ℝ) (ξ : Ω → C(UnitTorus, ℂ)) (hξ : Measurable ξ)
    (ss : List (ScreeningStep Ω))
    (hNoTies : physicalScreeningNoTies m hm ω (clampedScreeningInitial hB strength ε C₀ ξ hξ) ss) :
    ∀ᶠ C in 𝓝 C₀, (physicalScreeningPath m hm (clampedScreeningInitial hB strength ε C ξ hξ) ss).operator ω =
      (physicalScreeningPath m hm (clampedScreeningInitial hB strength ε C₀ ξ hξ) ss).operator ω -
        ((C - C₀ : ℝ) : ℂ) • 1 := by
  let initial (C : ℝ) := clampedScreeningInitial hB strength ε C ξ hξ
  have hInitial (C : ℝ) (x : UnitTorus) : (initial C).value (ω,x) = (initial C₀).value (ω,x) - (C - C₀) := by
    change (clampedPotential B strength ε (ξ ω) x).re - C =
      ((clampedPotential B strength ε (ξ ω) x).re - C₀) - (C - C₀)
    ring
  filter_upwards [physicalScreeningPath_eventually_counterterm m hm ω C₀ (initial C₀) initial ss
    (Eventually.of_forall hInitial) hNoTies] with C hC
  exact (physicalScreeningPath m hm (initial C₀) ss).operator_sub_scalar_of_value _ ω (C - C₀) hC

end FixedMass
