import Critical.AlarmMeanBudget
import Critical.AlarmMeanSecond

/-! A backward estimate for the actual projected mean. All jumps
are charged without a first-moment input on an unscaled field. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)

structure Tensors (H : ℝ) : Prop where
  size : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt v.p.i.length ∧
    r.profile j x ≤ H/Real.sqrt v.p.i.length
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |triple (law P : Measure (Space Ω)) (r.field j x) v.p.a x| ≤ H/v.p.i.length
  cov : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    ∀ s : Finset (Grid 4), (∑ k ∈ s,
      multiplier v.p.a x k * |Mass.second (law P : Measure (Space Ω)) (r.field j x) k -
        r.profile j x| * radiusTime x) ≤ H/v.p.i.length + H*Real.exp (-(x-r.logRadius 0))
  third : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.profile j x ≤ 1200/β/v.p.i.length → ∀ s : Finset (Grid 4),
    (∑ k ∈ s, multiplier v.p.a x k * |component (law P : Measure (Space Ω))
      (r.field j x) k - (r.profile j x)^2 * wick v.p.a x k|) ≤
        r.allowance (H/v.p.i.length) x

variable {r} {H H' A : ℝ}

theorem Tensors.mono (d : r.Tensors H) (hh : H ≤ H') : r.Tensors H' := by
  have hp := v.p.i.length_pos
  constructor
  · intro j hj x hx
    have hh' := div_le_div_of_nonneg_right hh (Real.sqrt_nonneg v.p.i.length)
    exact ⟨(d.size j hj x hx).1.trans hh',(d.size j hj x hx).2.trans hh'⟩
  · intro j hj x hx
    exact (d.crude j hj x hx).trans (div_le_div_of_nonneg_right hh hp.le)
  · intro j hj x hx s
    exact (d.cov j hj x hx s).trans (add_le_add (div_le_div_of_nonneg_right hh hp.le)
      (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le))
  · intro j hj x hx hq s
    exact (d.third j hj x hx hq s).trans (r.allowance_le
      (div_le_div_of_nonneg_right hh hp.le) x)

theorem Tensors.projected (d : r.Tensors H) (h : v.p.Origin W φ L B)
    (j : ℕ) (hj : j ≤ r.k) (x : ℝ) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |Mass.offset (law P : Measure (Space Ω)) (r.field j x) v.p.a x (r.profile j x)| ≤
      H/v.p.i.length + H*Real.exp (-(x-r.logRadius 0)) := by
  have hw := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  have hb := r.bound_field h.regular hj hc hw hx
  obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae (law P : Measure (Space Ω)))
    (fun _ => trivial)).exists
  exact offset_bound _ _ _ _ (r.measurable_field h.regular hj hx _)
    ((norm_nonneg _).trans (hb z)) hb (d.cov j hj x hx)

def Matched (A H : ℝ) (_r : v.Retained) : Prop :=
  |loop A| ≤ 1 ∧ ∀ x, radiusTime x ≤ v.cut →
    |normalized v.p.a (radiusTime x)-loop A| ≤ H

def Notches (H : ℝ) (r : v.Retained) : Prop :=
  ∀ j < r.k, |r.level (j+1) (r.logRadius (j+1))-r.level j (r.logRadius (j+1))|
    ≤ 12*H/v.p.i.length/v.p.i.length ∧
    |r.profile (j+1) (r.logRadius (j+1))-r.profile j (r.logRadius (j+1))|
      ≤ 12*H/v.p.i.length/v.p.i.length

theorem Tensors.backward (d : r.Tensors H) (h : v.p.Origin W φ L B)
    (hh : 0 ≤ H) (hu : 12*H ≤ 1) (hc : r.Matched A H) (hj : r.Notches H) :
    Backward r.k r.logRadius r.level r.profile (loop A) (12*H) v.p.i.length := by
  refine ⟨v.p.i.length_pos,by positivity,hu,hc.1,r.ordered,fun j hz =>
    ⟨(r.level_regular h j hz).1,(r.regularity h A j hz).1⟩,
    fun _ _ _ _ => variance_nonneg _ _,?_,?_,hj⟩
  · intro j hz x hx
    have ht := Ioo_subset_Icc_self hx
    obtain ⟨ha,hb⟩ := d.size j hz x ht
    obtain ⟨h₁,h₂⟩ := (r.level_regular h j hz).2 x hx
    have hd := damping_bounds v.p.a x
    refine ⟨_,_,h₁,h₂,?_⟩
    exact flow_budget v.p.i.length_pos hh (by linarith only [hh,hu]) ha hb
      (variance_nonneg _ _) ((abs_of_pos hd.1).trans_le hd.2.1)
      (hc.2 x (r.below_cut hz ht.2)) (d.projected h j hz x ht) (d.crude j hz x ht)
  · have hb := coarse_small h.regular.large.le hh
    obtain ⟨ha,hb'⟩ := d.size r.k le_rfl _ (right_mem_Icc.mpr (r.ordered _ le_rfl))
    linarith only [ha,hb,hb',hh]

theorem Tensors.random (d : r.Tensors H) (h : v.p.Origin W φ L B)
    (hh : 0 ≤ H) (hu : 12*H ≤ 1) (hc : r.Matched A H) (hj : r.Notches H)
    (ht : v.cut ≤ 1/v.p.i.length) :
    r.RandomTerms A (meanScale q.setup.loss.K (1200/β)*(12*H)) := by
  have hd := d.backward h hh hu hc hj
  have hb : 0 ≤ 1200/β := div_nonneg (by norm_num) q.setup.beta.le
  have h₀ : H ≤ 12*H := by linarith only [hh]
  constructor
  · intro j hz x hx hq s
    refine (d.third _ hz _ hx hq s).trans (r.allowance_le ?_ _)
    exact div_le_div_of_nonneg_right (h₀.trans (le_mul_of_one_le_left hd.small
      (meanScale_lower q.setup.loss.pos.le hb))) hd.positive.le
  · intro j hz x hx hq
    have ha := ((d.size _ hz _ hx).1.trans (coarse_small h.regular.large.le hh)).trans h₀
    have ht' := (damping_bounds v.p.a x).2.2.trans ((r.below_cut hz hx.2).trans ht)
    have hm : (r.k:ℝ)-j ≤ q.setup.loss.K*v.p.i.length :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans
        ((Nat.cast_le.mpr (r.prior.trans v.inside.le)).trans
          (v.p.r.count.trans (mul_le_mul_of_nonneg_left h.start.low q.setup.loss.pos.le)))
    have he := backward_budget hd.positive hd.small q.setup.loss.pos.le hb ha hq ht' hm
      (hd.error _ hz _ hx)
    have h₁ : Mass.factor v.p.a x * (∫ z, Kernel.constant (r.field j x) z
        ∂(law P : Measure (Space Ω))) = 2*damping v.p.a x*r.level j x := by
      unfold Mass.factor damping level X
      ring
    rw [h₁]
    exact he

end Visit.Retained
end Critical.Shield.Alarm
