import Critical.SmoothTest
import Critical.BallTranslation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth Lipschitz tests with a quantitative derivative bound

After the first smooth approximation take one more average over a
fixed ball. On each compact set all derivatives are bounded, so the
average commutes with differentiation at every order. The estimate
on the first derivative uses only its uniform bound before averaging.
-/
noncomputable section
namespace Critical
open Filter MeasureTheory Metric
open scoped ContDiff ENNReal Topology
set_option maxHeartbeats 850000

universe u

section Haar
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℝ)

private theorem ball_shift_integrable {V : Type*} [NormedAddCommGroup V]
    {f : E → V} (hf : Continuous f) (x : E) :
    IntegrableOn (fun z => f (x+z)) (ball 0 r) μ := by
  letI := FiniteDimensional.proper ℝ E
  have hc : Continuous (fun z => f (x+z)) := hf.comp (continuous_const.add continuous_id)
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) r)).mono_set ball_subset_closedBall

theorem ballAverage_hasFDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : E → V} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (ballAverage μ r f) (ballAverage μ r (fderiv ℝ f) x) x := by
  letI := FiniteDimensional.proper ℝ E
  have hd := (contDiff_infty_iff_fderiv.mp hf).1
  have hc := (contDiff_infty_iff_fderiv.mp hf).2.continuous
  obtain ⟨K,hK⟩ := (isCompact_closedBall x (1+r)).exists_bound_of_continuousOn hc.continuousOn
  have hK' : IntegrableOn (fun _ : E => K) (ball 0 r) μ :=
    integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  have hh : HasFDerivAt (fun y => ∫ z in ball (0:E) r, f (y+z) ∂μ)
      (∫ z in ball (0:E) r, fderiv ℝ f (x+z) ∂μ) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (μ := μ.restrict (ball 0 r)) (F := fun y z => f (y+z))
      (F' := fun y z => fderiv ℝ f (y+z)) (bound := fun _ => K)
      zero_lt_one (.of_forall fun y => (ball_shift_integrable μ r hf.continuous y).aestronglyMeasurable)
      (ball_shift_integrable μ r hf.continuous x)
      (ball_shift_integrable μ r hc x).aestronglyMeasurable ?_ hK' ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      intro y hy
      apply hK
      rw [mem_closedBall,add_comm]
      refine (dist_triangle (z+y) y x).trans ?_
      rw [dist_add_self_left]
      rw [mem_ball,dist_zero_right] at hz
      exact (add_le_add hz.le (mem_ball.mp hy).le).trans_eq (add_comm _ _)
    · apply Eventually.of_forall
      intro z y _
      exact (hd (y+z)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const z)
  exact hh.const_smul _

/-- After taking the first derivative the target and the domain can
be taken in the same universe, including for a scalar-valued test. -/
private theorem ballAverage_smooth_aux {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : E → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ballAverage μ r f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (ballAverage μ r f) from
      fun x => (ballAverage_hasFDerivAt μ r hf x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨ballAverage μ r (fderiv ℝ f),ih (contDiff_infty_iff_fderiv.mp hf).2,
      ballAverage_hasFDerivAt μ r hf⟩

theorem ballAverage_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ballAverage μ r f) := by
  refine contDiff_infty_iff_fderiv.mpr
    ⟨fun x => (ballAverage_hasFDerivAt μ r hf x).differentiableAt,?_⟩
  rw [show fderiv ℝ (ballAverage μ r f) = ballAverage μ r (fderiv ℝ f) from
    funext fun x => (ballAverage_hasFDerivAt μ r hf x).fderiv]
  exact ballAverage_smooth_aux μ r (contDiff_infty_iff_fderiv.mp hf).2

end Haar

theorem smooth_quantitative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (hb : ∀ z, |f z| ≤ 1)
    (hl : ∀ z w, |f z - f w| ≤ dist z w) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, |g z| ≤ 1) ∧
      (∀ z w, |g z - g w| ≤ dist z w) ∧ (∀ z, |f z - g z| ≤ 2*ε) ∧
      ∀ z w, ‖fderiv ℝ g z - fderiv ℝ g w‖ ≤ 2*(Module.finrank ℝ E:ℝ)/ε * dist z w := by
  obtain ⟨h,hh,hs,hL,ha⟩ := smooth_test f hb hl he
  borelize E
  letI := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < μ.real (ball 0 ε) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 he).ne' measure_ball_lt_top.ne
  have avg (u : E → ℝ) (K : ℝ) (hu : ∀ x ∈ ball (0:E) ε, |u x| ≤ K) :
      |(μ.real (ball 0 ε))⁻¹ • ∫ x in ball 0 ε, u x ∂μ| ≤ K := by
    rw [← Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_le_iff₀ hp]
    exact (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
      (fun z hz => by rw [Real.norm_eq_abs]; exact hu z hz)).trans_eq (mul_comm _ _)
  have hi := ball_shift_integrable μ ε hh.continuous
  refine ⟨ballAverage μ ε h,ballAverage_smooth μ ε hh,?_,?_,?_,?_⟩
  · intro z
    exact avg (fun x => h (z+x)) 1 (fun _ _ => hs _)
  · intro z w
    rw [ballAverage,ballAverage,← smul_sub,← integral_sub (hi z) (hi w)]
    exact avg (fun x => h (z+x)-h (w+x)) (dist z w)
      (fun x _ => (hL _ _).trans_eq (dist_add_right _ _ _))
  · intro z
    refine (abs_sub_le (f z) (h z) _).trans ?_
    rw [two_mul]
    refine add_le_add (ha z) ?_
    have hc : h z = (μ.real (ball 0 ε))⁻¹ • ∫ _x in ball (0:E) ε, h z ∂μ := by
      rw [setIntegral_const,inv_smul_smul₀ hp.ne']
    have hic : IntegrableOn (fun _ : E => h z) (ball 0 ε) μ :=
      integrableOn_const.mpr (Or.inr measure_ball_lt_top)
    rw [hc,ballAverage,← smul_sub,← integral_sub hic (hi z)]
    refine avg (fun x => h z-h (z+x)) ε (fun x hx => ?_)
    refine (hL _ _).trans ?_
    rw [dist_comm,add_comm,dist_add_self_left]
    simpa only [dist_zero_right] using (mem_ball.mp hx).le
  · have hb' : ∀ x, ‖fderiv ℝ h x‖ ≤ 1 := by
      have hl' : LipschitzWith 1 h := LipschitzWith.of_dist_le_mul fun x y => by
        simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hL x y
      intro x
      exact norm_fderiv_le_of_lipschitz ℝ hl'
    intro z w
    rw [(ballAverage_hasFDerivAt μ ε hh z).fderiv,(ballAverage_hasFDerivAt μ ε hh w).fderiv]
    exact ballAverage_lipschitz μ he (fderiv ℝ h)
      (contDiff_infty_iff_fderiv.mp hh).2.continuous hb' z w

end Critical
