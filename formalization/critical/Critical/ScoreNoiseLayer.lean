import Critical.ScoreNoiseField
import Critical.ScoreNoiseScalar
import Critical.ScoreNoiseChoice

/-!
# A frozen layer of the insertion

The earlier masks enter through the pre-insertion sample. Its dependence
on the remaining real coordinate is measured before applying the tests.
Here t is the squared layer radius. The factor N/t in the translation
cancels the factor t from the two test estimates.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Metric
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

structure Parameters where
  N : ℝ
  w : ℝ
  g : ℝ
  C : ℝ
  L : ℝ
  H : ℝ
  d : ℝ
  δ : ℝ
  large : 1 ≤ N
  radius : 0 < w
  amplitude : 0 ≤ g
  constant : 0 < C
  switch : Switch L
  lip : 0 ≤ L
  threshold : 0 < H
  tolerance : 0 < d
  gap : 0 < δ

namespace Parameters
variable (q : Parameters)

def rate := responseCost q.L q.H q.d q.δ
def operatorRate := q.C*q.g/q.w^2
def reach := q.C*q.N*q.w
def slope := q.rate*q.N*q.operatorRate
def rms := 4*q.rate*q.C^3*q.N^3*q.g

theorem pos : 0 < q.N := zero_lt_one.trans_le q.large
theorem rate_nonneg : 0 ≤ q.rate := responseCost_nonneg q.lip q.threshold q.tolerance
theorem reach_pos : 0 < q.reach := mul_pos (mul_pos q.constant q.pos) q.radius
theorem slope_nonneg : 0 ≤ q.slope :=
  mul_nonneg (mul_nonneg q.rate_nonneg q.pos.le)
    (div_nonneg (mul_nonneg q.constant.le q.amplitude) (sq_nonneg _))

theorem rms_eq : q.slope*(2*q.reach)^2 = q.rms := by
  unfold slope operatorRate reach rms
  have hw := q.radius.ne'
  field_simp
  ring

end Parameters

structure Layer (q : Parameters) (X : Type) [MeasurableSpace X] where
  pre : Sample (X × ℝ)
  tests : Probes
  heat : RealAxis.HeatSymbol
  t : ℝ
  positive : 0 < t
  small : ℝ
  wide : ℝ
  center : UnitTorus
  normalized : ∀ i y, ‖tests.p i y‖ ≤ 1
  perturb : ∀ x s u, ‖pre.V (x,s) - pre.V (x,u)‖ ≤ q.operatorRate * |s-u|
  exterior : ∀ x s u y, y ∉ ball center q.reach →
    AgreeOn (pre.A (x,s)) (pre.A (x,u)) y (max small wide)

namespace Layer
variable {q : Parameters} {X : Type} [MeasurableSpace X] (b : Layer q X)

def signal := b.tests.cappedChoice b.pre b.heat b.positive q.δ b.small b.wide q.H q.d

def shift : Section (X × ℝ) (q.N/b.t) where
  val z y := q.N/b.t * b.signal.F z y
  meas := measurable_const.mul b.signal.measurable
  bound z y := by
    have hp := div_nonneg q.pos.le b.positive.le
    rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg (b.signal.range z y).1]
    exact mul_le_of_le_one_right hp (b.signal.range z y).2

theorem mean_coe (z : X × ℝ) :
    ⇑(b.shift.vector z) =ᵐ[volume] (fun y => q.N/b.t * b.signal.F z y) :=
  b.shift.coe z

theorem mean_gapped (z : X × ℝ) (hg : Screen.Lower b.heat (Screen.form (b.pre.A z)) b.t
    (q.δ/2)) :
    ⇑(b.shift.vector z) =ᵐ[volume] (fun y => q.N/b.t *
      (b.tests.choice b.pre b.heat b.positive b.small b.wide q.H q.d).F z y) := by
  filter_upwards [b.mean_coe z] with y hy
  rw [hy,signal,b.tests.cappedChoice_eq b.pre b.heat b.positive q.gap _ _ _ _ z hg]

theorem shift_diff (x : X) (s u : ℝ) (y : UnitTorus) :
    |b.shift.val (x,s) y - b.shift.val (x,u) y| ≤ q.slope * |s-u| := by
  have hp := div_nonneg q.pos.le b.positive.le
  have ht := b.positive
  have he : |b.signal.F (x,s) y - b.signal.F (x,u) y| ≤
      q.rate*b.t*‖b.pre.V (x,s)-b.pre.V (x,u)‖ :=
    b.tests.cappedChoice_difference b.pre b.heat b.positive q.switch q.lip
      q.threshold q.tolerance q.gap b.small b.wide _ _ y (fun i => b.normalized i y)
  change |q.N/b.t * _ - q.N/b.t * _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (b.perturb x s u)
    (mul_nonneg q.rate_nonneg ht.le))) hp).trans_eq ?_
  unfold Parameters.slope
  field_simp
  ring

def tangent : Section (X × ℝ) q.slope where
  val z y := velocity q.slope (fun t => b.shift.val (z.1,t) y) z.2
  meas := by
    let f (z : X × UnitTorus) (t : ℝ) := b.shift.val (z.1,t) z.2
    let e (w : (X × UnitTorus) × ℝ) : (X × ℝ) × UnitTorus := ((w.1.1,w.2),w.1.2)
    let e' (w : (X × ℝ) × UnitTorus) : (X × UnitTorus) × ℝ := ((w.1.1,w.2),w.1.2)
    have he : Measurable e := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    have he' : Measurable e' := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    have hf : Measurable f.uncurry := by
      change Measurable (b.shift.val.uncurry ∘ e)
      exact b.shift.meas.comp he
    have hg := (velocity_measurable (f := f) q.slope hf).comp he'
    exact hg
  bound _ _ := velocity_bound q.slope_nonneg _ _

theorem tangent_norm (z : X × ℝ) : ‖b.tangent.vector z‖ ≤ q.rms := by
  rw [← q.rms_eq]
  apply b.tangent.support_bound q.reach_pos q.slope_nonneg z b.center
  intro y hy
  have he : (fun t => b.shift.val (z.1,t) y) = (fun _ => b.shift.val (z.1,0) y) := by
    funext t
    simp only [shift,signal,b.tests.cappedChoice_local b.pre b.heat b.positive
      q.δ b.small b.wide q.H q.d (b.exterior z.1 t 0 y hy)]
  change velocity q.slope (fun t => b.shift.val (z.1,t) y) z.2 = 0
  rw [he,velocity_const q.slope_nonneg]

theorem curve (x : X) :
    IntegralCurve (fun s => b.shift.vector (x,s)) (fun s => b.tangent.vector (x,s)) := by
  apply Section.curve b.shift b.tangent x (fun s => b.tangent_norm (x,s))
  intro y
  refine velocity_curve q.slope_nonneg (LipschitzWith.of_dist_le_mul fun s u => ?_)
  rw [Real.dist_eq,Real.dist_eq]
  exact b.shift_diff x s u y

end Layer
end Critical.ScoreNoise
