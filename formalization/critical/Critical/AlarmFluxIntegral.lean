import Critical.AlarmFluxRetained
import Critical.AlarmAnchored
import Critical.AlarmPDEData

/-! Summing the marked errors up to the last complete interval below
the cut. The terminal layer starts only at the retained endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem integrate_prefix (r : v.Retained) (ho : v.p.Origin W φ L B)
    {A H : ℝ} (d : r.Dynamics A) (hh : 0 ≤ H)
    (h : ∀ j < r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
      |driftError v j x| ≤ r.allowance H x) :
    previousCost v r.k ≤ 4*H := by
  let N := v.p.i.length
  have hn : 0 < N := v.p.i.length_pos
  let f (i : ℕ) := d.run.primitive H N (r.logRadius i)
  have he : previousCost v r.k ≤ ∑ j ∈ Finset.range r.k, (f (j+1) - f j) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hu := Finset.mem_range.mp hj
    have hc : Continuous (d.run.envelope H N) := by unfold Mass.Run.envelope; fun_prop
    have hf := (residual_cont ho (hu.le.trans r.prior)).abs
    rw [← tick_same r hu.le,← tick_same r hu] at hf
    have hi := hc.intervalIntegrable (r.logRadius j) (r.logRadius (j+1)) (μ := volume)
    unfold f stepCost
    rw [← tick_same r hu.le,← tick_same r hu,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d.run.primitive_deriv H N t) hi]
    have hj' := r.ordered j hu.le
    exact intervalIntegral.integral_mono_on hj' (hf.intervalIntegrable_of_Icc hj') hi (h j hu)
  rw [Finset.sum_range_sub] at he
  have hm := (ho.regular.margin v.j v.inside).1
  change β/3 ≤ 1+v.p.x-Seed.elapsed v.p.i v.p.τ v.time at hm
  have hp := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 20)
    (Real.log_nonneg ho.regular.large.le)) hn.le
  have hs : r.logRadius (r.k+1)-r.logRadius 0 ≤ 2*N := by
    rw [← div_le_iff₀ hn,r.shift]
    linarith only [hm,hp,(abs_le.mp ho.clock).2,q.beta]
  have hw : H/N*(r.logRadius (r.k+1)-r.logRadius 0) ≤ 2*H :=
    (mul_le_mul_of_nonneg_left hs (div_nonneg hh hn.le)).trans_eq (by field_simp; ring)
  have ht := mul_le_mul_of_nonneg_left (r.ordered r.k le_rfl) (div_nonneg hh hn.le)
  have h₁ := mul_nonneg hh (Real.exp_pos (-(r.logRadius r.k-r.logRadius 0))).le
  have h₂ := mul_nonneg hh (Real.exp_pos (-(r.logRadius (r.k+1)-r.logRadius 0))).le
  have h₃ := mul_le_of_le_one_right hh
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (r.ordered r.k le_rfl))))
  change previousCost v r.k ≤
    H/N*r.logRadius r.k - H*Real.exp (-(r.logRadius r.k-r.logRadius 0)) +
      H*Real.exp (-(r.logRadius (r.k+1)-r.logRadius r.k)) -
      (H/N*r.logRadius 0 - H*Real.exp (-(r.logRadius 0-r.logRadius 0)) +
      H*Real.exp (-(r.logRadius (r.k+1)-r.logRadius 0))) at he
  rw [sub_self,neg_zero,Real.exp_zero] at he
  linarith only [he,hw,ht,h₁,h₂,h₃]

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {step : ∀ n, (v n).Retained}

theorem anchored_random (h : Anchors W φ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop) :
    ∃ H : ℕ → ℝ, Tendsto H atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ H n ∧
      (step n).RandomTerms (coefficient (hr.G n)) (H n) := by
  obtain ⟨_,e,he,hc⟩ := h
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨d,hd,h₀⟩ := Visit.Retained.matched_uniform step ho hl hr.near (.of_forall hs)
  let H := fun n => max (max (32*e n) (d n)) (max (1/length v n) (Mass.rate 2 0 (length v n)))
  have ht : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self,Function.comp_def,one_div,mul_zero] using
      (((he.const_mul 32).max hd).max (hl.inv_tendsto_atTop.max ((Mass.rate_zero 2 0).comp hl)))
  have hu := ht.const_mul 12
  rw [mul_zero] at hu
  have hv := hu.const_mul (meanScale q.setup.loss.K (1200/β))
  rw [mul_zero] at hv
  obtain ⟨R,hR,ht'⟩ := scalar_small
  refine ⟨_,hv,?_⟩
  filter_upwards [hc,h₀,Visit.Retained.cut_small step ho hl,
    hu.eventually (ge_mem_nhds zero_lt_one),Visit.Retained.notch_uniform step ho hl,
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hn hd' h₁ h₂ h₃ h₄
  have hh : 32*e n ≤ H n := (le_max_left _ _).trans (le_max_left _ _)
  have he' : d n ≤ H n := (le_max_right _ _).trans (le_max_left _ _)
  have hp := hd'.1.trans he'
  have ha := (hn.2.tensors (ho n) (fun _ hy => ht' _ (Mass.pos _) (hy.trans h₄))).mono hh
  have hm : (step n).Matched (coefficient (hr.G n)) (H n) :=
    ⟨hd'.2.1,fun x hx => (hd'.2.2 x hx).trans he'⟩
  have hj : (step n).Notches (H n) :=
    h₃ hp h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ha
  have hk := meanScale_lower q.setup.loss.pos.le (div_nonneg (by norm_num : (0:ℝ) ≤ 1200) q.beta.le)
  exact ⟨mul_nonneg (zero_le_one.trans hk) (by positivity),ha.random (ho n) hp h₂ hm hj h₁⟩

end Critical.Shield.Alarm.OffBall.Source.Mark

