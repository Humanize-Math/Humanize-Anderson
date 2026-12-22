import Critical.ScoreNoiseChain
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A measurable velocity for Lipschitz scores

The score may depend measurably on the frozen history. Forward differences
along a fixed sequence give a jointly measurable velocity. Interval integration
recovers score increments for every frozen history, including endpoints at
which the score need not be differentiable.
-/
noncomputable section
namespace Critical.ScoreNoise
open MeasureTheory Set Real Filter Topology
open scoped NNReal
set_option maxHeartbeats 370000

private def step (j : ℕ) := 1 / ((j : ℝ) + 1)

private theorem step_tendsto : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  exact .of_forall fun j => by
    change 1 / ((j : ℝ) + 1) ≠ 0
    positivity

private def quot (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :=
  (step j)⁻¹ * (f (x+step j) - f x)

def velocity (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  min L (max (-L) (limUnder atTop (quot f x)))

theorem velocity_measurable {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ → ℝ}
    (L : ℝ) (h : Measurable f.uncurry) :
    Measurable (fun p : Z × ℝ => velocity L (f p.1) p.2) := by
  let F (j : ℕ) (p : Z × ℝ) := quot (f p.1) p.2 j
  have hm (j : ℕ) : Measurable (F j) :=
    measurable_const.mul ((h.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub h)
  exact measurable_const.min (measurable_const.max
    (StronglyMeasurable.limUnder (l := atTop) (f := F)
      (fun j => (hm j).stronglyMeasurable)).measurable)

theorem velocity_bound {L : ℝ} (hl : 0 ≤ L) (f : ℝ → ℝ) (x : ℝ) :
    |velocity L f x| ≤ L :=
  abs_le.mpr ⟨le_min (neg_nonpos.mpr hl |>.trans hl) (le_max_left _ _), min_le_left _ _⟩

theorem velocity_const {L : ℝ} (hl : 0 ≤ L) (c x : ℝ) :
    velocity L (fun _ => c) x = 0 := by
  have ht : Tendsto (quot (fun _ => c) x) atTop (𝓝 0) := by
    change Tendsto (fun j => (step j)⁻¹ * (c - c)) atTop (𝓝 0)
    simp only [sub_self,mul_zero]
    exact tendsto_const_nhds
  rw [velocity,ht.limUnder_eq,max_eq_right (neg_nonpos.mpr hl),min_eq_right hl]

variable {L : ℝ} {f : ℝ → ℝ}

private theorem quot_tendsto {x : ℝ} (hd : DifferentiableAt ℝ f x) :
    Tendsto (quot f x) atTop (𝓝 (deriv f x)) :=
  hd.hasDerivAt.tendsto_slope_zero.comp step_tendsto

private theorem quot_bound (hl : 0 ≤ L) (hf : LipschitzWith ⟨L,hl⟩ f) (j : ℕ) (x : ℝ) :
    ‖quot f x j‖ ≤ L := by
  have ht : 0 < step j := by unfold step; positivity
  have hm : |f (x+step j)-f x| ≤ L*step j := by
    simpa only [Real.dist_eq,add_sub_cancel_left,abs_of_pos ht] using
      hf.dist_le_mul (x+step j) x
  rw [quot,norm_mul,norm_inv,Real.norm_of_nonneg ht.le,Real.norm_eq_abs]
  exact (inv_mul_le_iff₀ ht).mpr (hm.trans_eq (mul_comm _ _))

private theorem quot_integral (hf : Continuous f) (a b : ℝ) :
    Tendsto (fun j => ∫ x in a..b, quot f x j) atTop (𝓝 (f b - f a)) := by
  let G (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have hd (t) : HasDerivAt G (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ht (t) : Tendsto (quot G t) atTop (𝓝 (f t)) :=
    (hd t).tendsto_slope_zero.comp step_tendsto
  have he (u v : ℝ) : (∫ x in u..v, f x) = G v - G u := by
    unfold G
    rw [eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  refine ((ht b).sub (ht a)).congr (fun j => ?_)
  change quot G b j - quot G a j = _
  have hi : IntervalIntegrable (fun x => f (x + step j)) volume a b := (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  unfold quot
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      hi
      (hf.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right, he, he a b]
  ring

theorem velocity_curve (hl : 0 ≤ L) (hf : LipschitzWith ⟨L,hl⟩ f) :
    IntegralCurve f (velocity L f) := by
  have ha : ∀ᵐ x, Tendsto (quot f x) atTop (𝓝 (velocity L f x)) := by
    filter_upwards [hf.ae_differentiableAt_real] with x hx
    have ht := quot_tendsto hx
    have hu : |deriv f x| ≤ L := by
      rw [← Real.norm_eq_abs]
      exact hx.hasDerivAt.le_of_lipschitz hf
    rw [velocity,ht.limUnder_eq,max_eq_right (abs_le.mp hu).1,
      min_eq_right (abs_le.mp hu).2]
    exact ht
  have hm (j) : Continuous (fun x => quot f x j) :=
    continuous_const.mul ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous)
  constructor
  · intro a b
    have hv : Measurable (velocity L f) :=
      measurable_const.min (measurable_const.max
        (StronglyMeasurable.limUnder (l := atTop) (f := fun j x => quot f x j)
          (fun j => (hm j).stronglyMeasurable)).measurable)
    constructor <;> exact ((integrable_const L).mono' hv.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact velocity_bound hl f x))
  · intro a b
    refine tendsto_nhds_unique (quot_integral hf.continuous a b) ?_
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun j x => quot f x j) (fun _ => L)
      (.of_forall fun j => (hm j).aestronglyMeasurable)
      (.of_forall fun j => .of_forall fun x _ => quot_bound hl hf j x)
      intervalIntegrable_const (ha.mono fun _ hx _ => hx)

end Critical.ScoreNoise
