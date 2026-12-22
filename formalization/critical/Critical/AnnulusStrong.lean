import Critical.AnnulusCompact

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularStrongInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} {v R : Ω → Operator} {K : ℝ} {a L : Operator}





private theorem inverse_at {p : ℝ → Operator} {D : Operator} {s : ℝ}
    (hu : IsUnit (p s)) (h : HasDerivAt p D s) :
    HasDerivAt (fun t => Ring.inverse (p t))
      (-(Ring.inverse (p s) * D * Ring.inverse (p s))) s := by
  obtain ⟨b,hb⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  rw [← hb,Ring.inverse_unit]
  exact hi.comp_hasDerivAt s h

theorem strong_green {V : ℝ → Operator} {T : Operator} {t : ℝ}
    (hu : IsUnit (denominator a L (V t))) (hK : 0 ≤ K)
    (hb : ∀ᶠ u in 𝓝[≠] t, ‖V u - V t‖ ≤ K * ‖u-t‖)
    (hd : ∀ x, HasDerivAt (fun u => V u x) (T x) t) :
    HasDerivAt (fun u => green a L (V u))
      (Gauge.Shot.MotionData.sandwich (green a L (V t)) T) t := by
  have hi := compact_derivative free.compact hK hb hd
  have he : HasDerivAt (fun u => denominator a L (V u)) (T * free.G) t := by
    simpa only [denominator,add_mul] using (hi.add_const (L*free.G)).const_add a
  have hh := (inverse_at hu he).const_mul free.G
  change HasDerivAt (fun u => green a L (V u)) (-(green a L (V t) * T * green a L (V t))) t
  simpa only [green,mul_neg,mul_assoc] using hh

theorem unit_shift {X Y : Operator} (hu : IsUnit (denominator a L X))
    (h : ‖X-Y‖*‖green a L X‖ < 1) : IsUnit (denominator a L Y) := by
  have hk : IsUnit (1 - (X-Y) * green a L X) :=
    (Units.oneSub _ ((norm_mul_le _ _).trans_lt h)).isUnit
  have he : (1 - (X-Y) * green a L X) * denominator a L X = denominator a L Y := by
    rw [sub_mul,one_mul,green,mul_assoc (X-Y),mul_assoc free.G,Ring.inverse_mul_cancel _ hu,
      mul_one,denominator,denominator,sub_mul,add_mul,add_mul]
    abel
  rw [← he]
  exact hk.mul hu

private theorem pick {E : Type} [NormedAddCommGroup E] {V Z : ℝ → E}
    (hv : Continuous V) (he : ∀ᵐ t : ℝ, V t = Z t) (u K : ℝ) :
    ∃ t, ‖Z t - V u‖*K < 1 := by
  let f (t : ℝ) := ‖V t - V u‖*K
  have hc : Continuous f := ((hv.sub continuous_const).norm).mul continuous_const
  have hu : ∀ᶠ t in 𝓝 u, f t < 1 :=
    (hc.tendsto u).eventually (gt_mem_nhds (by simp [f]))
  have hcl : u ∈ closure {t | V t = Z t} := Measure.dense_of_ae he u
  obtain ⟨t,ht,ht'⟩ := (mem_closure_iff_nhds.mp hcl) {t | f t < 1} hu
  change V t = Z t at ht'
  exact ⟨t,by rw [← ht'];exact ht⟩

namespace Elliptic

variable (c : Elliptic v R K) {V : ℝ → Operator} {z : ℝ → Ω}
include c

theorem unit_of_ae (hv : Continuous V) (he : ∀ᵐ t : ℝ, V t = v (z t)) (u : ℝ) :
    IsUnit (denominator c.a c.L (V u)) := by
  obtain ⟨t,ht⟩ := pick (Z:=fun t => v (z t)) hv he u K
  apply unit_shift (c.unit (z t))
  rw [c.val]
  exact ((mul_le_mul_of_nonneg_left (c.upper (z t)) (norm_nonneg (v (z t)-V u))).trans_lt ht)

theorem green_continuous (hv : Continuous V) (he : ∀ᵐ t : ℝ, V t = v (z t)) :
    Continuous (fun t => green c.a c.L (V t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (smooth (c.unit_of_ae hv he t)).continuousAt.comp (hv.continuousAt)

theorem green_bound (hv : Continuous V) (he : ∀ᵐ t : ℝ, V t = v (z t)) (u : ℝ) :
    ‖green c.a c.L (V u)‖ ≤ K := by
  have hu : ∀ᵐ t : ℝ, ‖green c.a c.L (V t)‖ ≤ K := by
    filter_upwards [he] with t ht
    rw [ht,c.val]
    exact c.upper _
  exact (isClosed_le (c.green_continuous hv he).norm continuous_const).closure_subset_iff.mpr
    (Subset.refl _) (Measure.dense_of_ae hu u)

theorem green_lip (hv : Continuous V) (he : ∀ᵐ t : ℝ, V t = v (z t)) (u w : ℝ) :
    dist (green c.a c.L (V u)) (green c.a c.L (V w)) ≤ K^2 * dist (V u) (V w) := by
  rw [dist_eq_norm,dist_eq_norm,gap (c.unit_of_ae hv he u) (c.unit_of_ae hv he w)]
  have hu := c.green_bound hv he u
  have hw := c.green_bound hv he w
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    hw (norm_nonneg _) ((norm_nonneg _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))))).trans_eq ?_)
  rw [norm_sub_rev]
  ring

theorem green_lipschitz {D : ℝ≥0} (hv : LipschitzWith D V) (he : ∀ᵐ t : ℝ, V t = v (z t)) :
    LipschitzWith (⟨K^2, sq_nonneg _⟩ * D) (fun u => green c.a c.L (V u)) := by
  refine LipschitzWith.of_dist_le_mul fun u w => ?_
  refine (c.green_lip hv.continuous he u w).trans ?_
  rw [NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.dist_le_mul u w) (sq_nonneg _)

theorem green_jet {D : ℝ≥0} (hv : LipschitzWith D V) {t : ℝ} (he : V t = v (z t))
    {T : Operator} (hd : ∀ x, HasDerivAt (fun u => V u x) (T x) t) :
    HasDerivAt (fun u => green c.a c.L (V u))
      (Gauge.Shot.MotionData.sandwich (R (z t)) T) t := by
  rw [← c.val,← he]
  exact strong_green (by rw [he];exact c.unit _) D.property
    (.of_forall fun u => by simpa only [dist_eq_norm] using hv.dist_le_mul u t) hd

end Elliptic
end Critical.Shield.Method.Vary.Lens.Annular
