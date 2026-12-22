import Critical.AlarmMeanStripped

/-! The projected second moment and the leading connected third
moment are physical L¹ estimates on the relative torus. All traces
and smooth scalar equations are deduced from these estimates. -/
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

structure Anchored (H : ℝ) : Prop where
  size : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt v.p.i.length ∧
    volumeCost (covariant (law P : Measure (Space Ω)) (r.field j x) x)
      ≤ H/Real.sqrt v.p.i.length
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    volumeCost (connectedThird (law P : Measure (Space Ω)) (r.field j x) x)
      ≤ radiusTime x * (H/v.p.i.length)
  cov : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    volumeCost (diagonalError (law P : Measure (Space Ω)) (r.field j x) x (r.profile j x))
      ≤ H/v.p.i.length + H*Real.exp (-(x-r.logRadius 0))
  third : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    r.profile j x ≤ 1200/β/v.p.i.length →
    volumeCost (splitError (law P : Measure (Space Ω)) (r.field j x) v.p.a x (r.profile j x))
      ≤ radiusTime x * r.allowance (H/v.p.i.length) x

theorem Anchored.tensors {r : v.Retained} {H : ℝ} (d : r.Anchored H)
    (h : v.p.Origin W φ L B)
    (ht : ∀ x, radiusTime x ≤ v.cut → (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1) :
    r.Tensors (32*H) := by
  let μ := (law P : Measure (Space Ω))
  have hs (j : ℕ) (hj : j ≤ r.k) (x : ℝ)
      (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      ∃ U : ℝ, 0 ≤ U ∧ ∀ z, ‖r.field j x z‖ ≤ U := by
    have hw := h.bounded j ((hj.trans r.prior).trans v.inside.le)
    have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
    have hb := r.bound_field h.regular hj hc hw hx
    obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae μ) (fun _ => trivial)).exists
    exact ⟨_,(norm_nonneg _).trans (hb z),hb⟩
  have hh : 0 ≤ H := by
    have h₀ := (abs_nonneg _).trans (d.size 0 (Nat.zero_le _) _ r.start_left).1
    simpa only [zero_mul] using (le_div_iff₀ (Real.sqrt_pos.mpr v.p.i.length_pos)).mp h₀
  constructor
  · intro j hj x hx
    obtain ⟨U,_,hu⟩ := hs j hj x hx
    obtain ⟨ha,hb⟩ := d.size j hj x hx
    have he := profile_bound μ (r.measurable_field h.regular hj hx _) hu x
    have hp : H/Real.sqrt v.p.i.length ≤ 32*H/Real.sqrt v.p.i.length :=
      div_le_div_of_nonneg_right (by linarith only [hh]) (Real.sqrt_nonneg _)
    exact ⟨ha.trans hp,he.trans (hb.trans hp)⟩
  · intro j hj x hx
    obtain ⟨U,hU,hu⟩ := hs j hj x hx
    have hm := r.measurable_field h.regular hj hx unitVector
    apply le_of_tendsto (triple_sum μ v.p.a x hm hU hu).abs
    filter_upwards with s
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_of_pos (multiplier_pos _ _ _)]
    refine (stripped v.p.a x (ht x (r.below_cut hj hx.2)) (volumeCost_pos _)
      (crude_bound μ hm hu x) s).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (d.crude _ hj _ hx)
      (by norm_num : (0:ℝ) ≤ 32)) (Mass.pos x).le).trans_eq
        (by rw [mul_left_comm,mul_div_cancel_left₀ _ (Mass.pos x).ne',mul_div_assoc])
  · intro j hj x hx s
    obtain ⟨U,_,hu⟩ := hs j hj x hx
    have hm := r.measurable_field h.regular hj hx unitVector
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (stripped v.p.a x (ht x (r.below_cut hj hx.2)) (volumeCost_pos _)
        (diagonal_bound μ hm hu x _) s) (Mass.pos x).le).trans ?_
    rw [div_mul_cancel₀ _ (Mass.pos x).ne']
    exact (mul_le_mul_of_nonneg_left (d.cov _ hj _ hx) (by norm_num : (0:ℝ) ≤ 32)).trans_eq (by ring)
  · intro j hj x hx hq s
    obtain ⟨U,_,hu⟩ := hs j hj x hx
    have hm := r.measurable_field h.regular hj hx unitVector
    refine (stripped v.p.a x (ht x (r.below_cut hj hx.2)) (volumeCost_pos _)
      (central_bound μ hm hu v.p.a x _) s).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (d.third _ hj _ hx hq)
      (by norm_num : (0:ℝ) ≤ 32)) (Mass.pos x).le).trans_eq
        (by rw [mul_left_comm,mul_div_cancel_left₀ _ (Mass.pos x).ne',mul_div_assoc,r.allowance_mul])

end Visit.Retained

def Anchors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop :=
  ∃ A : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Anchored (e n)

theorem Anchors.mass {step : ∀ n, (b n).Retained} (d : Anchors W φ L B step)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ n, (b n).p.a.ω = matrixSymbol (G n))
    (hx : ∀ n, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n-1) :
    MassData step := by
  obtain ⟨A,e,he,hd⟩ := d
  have hv := he.const_mul 32
  rw [mul_zero] at hv
  obtain ⟨R,hR,ht⟩ := scalar_small
  refine MassData.of_tensors step h hl hG A hv ?_
  filter_upwards [hd,(Visit.Retained.cut_zero step h hl).eventually (ge_mem_nhds hR)] with n hn hu
  exact ⟨hx n,ha n,hn.1,hn.2.tensors (h n) (fun _ hy => ht _ (Mass.pos _) (hy.trans hu))⟩

end Critical.Shield.Alarm
