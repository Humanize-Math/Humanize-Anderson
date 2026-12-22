import Critical.RealAverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Chain rules for primitives of locally integrable functions

The proof uses small subintervals and the uniform continuity of the
gradient along a compact piece of the curve. The velocity need not
be continuous. We use both the real exponential and the squared norm.
-/
noncomputable section
namespace Critical.ScoreNoise
open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 450000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure IntegralCurve (y h : ℝ → H) : Prop where
  localInt : ∀ a b, IntervalIntegrable h volume a b
  delta : ∀ a b, y b - y a = ∫ s in a..b, h s

namespace IntegralCurve
variable {y h : ℝ → H} {f g : ℝ → ℝ}

omit [CompleteSpace H] in
theorem continuous (q : IntegralCurve y h) : Continuous y := by
  have he : y = fun t => (∫ s in (0:ℝ)..t, h s) + y 0 := by
    funext t
    rw [← q.delta,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.continuous_primitive q.localInt _).add continuous_const

omit [CompleteSpace H] in
theorem inner_integrable (q : IntegralCurve y h) {z : ℝ → H} (hz : Continuous z)
    (a b : ℝ) : IntervalIntegrable (fun t => ⟪z t,h t⟫_ℝ) volume a b := by
  have hi := intervalIntegrable_iff.mp (q.localInt a b)
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hz.continuousOn
  apply intervalIntegrable_iff.mpr
  refine (hi.norm.const_mul C).mono' (hz.aestronglyMeasurable.inner
    hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC t (uIoc_subset_uIcc ht)) (norm_nonneg _))

private theorem subdivide {F G : ℝ → ℝ} {a b δ : ℝ}
    (hab : a ≤ b) (hd : 0 < δ)
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v-u < δ → |F v-F u| ≤ G v-G u) :
    |F b-F a| ≤ G b-G a := by
  have H (k : ℕ) (u : ℝ) (hu : a ≤ u) (hv : u ≤ b)
      (hk : b-u ≤ k*(δ/2)) : |F b-F u| ≤ G b-G u := by
    induction k generalizing u with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hk
      exact h u b hu hv le_rfl (hk.trans_lt hd)
    | succ k ih =>
      by_cases hw : b-u < δ
      · exact h u b hu hv le_rfl hw
      rw [Nat.cast_succ] at hk
      have h₁ := h u (u+δ/2) hu (by linarith) (by linarith) (by linarith)
      have h₂ := ih (u+δ/2) (by linarith) (by linarith) (by linarith)
      refine (abs_sub_le _ (F (u+δ/2)) _).trans ?_
      linarith only [h₁,h₂]
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/(δ/2))
  exact H k a le_rfl hab ((div_lt_iff₀ (by positivity)).mp hk).le

theorem chain (q : IntegralCurve y h) {z : ℝ → H} (hz : Continuous z)
    (hs : ∀ a b : ℝ, a ≤ b → ∃ w : H, ‖w-z a‖ ≤ ‖z b-z a‖ ∧
      f b-f a = ⟪w,y b-y a⟫_ℝ) :
    IntegralCurve f (fun t => ⟪z t,h t⟫_ℝ) := by
  have hi := q.inner_integrable hz
  let d (t : ℝ) := ⟪z t,h t⟫_ℝ
  have he (a b : ℝ) (hab : a ≤ b) : f b - f a = ∫ s in a..b, d s := by
    let F (u : ℝ) := f u - ∫ s in a..u, d s
    let M (u : ℝ) := ∫ s in a..u, ‖h s‖
    have H (ε : ℝ) (hε : 0 < ε) : |F b-F a| ≤ 2*ε*M b - 2*ε*M a := by
      obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hz.continuousOn)
        ε hε
      refine subdivide (G := fun u => 2*ε*M u) hab hδ ?_
      intro u v hu huv hv hu'
      obtain ⟨w,hw,heq⟩ := hs u v huv
      have hsmall (t : ℝ) (ht : t ∈ Icc u v) : ‖z t-z u‖ < ε := by
        rw [← dist_eq_norm]
        apply hd t ⟨hu.trans ht.1,ht.2.trans hv⟩ u ⟨hu,huv.trans hv⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (sub_le_sub_right ht.2 u).trans_lt hu'
      have hsub : F v-F u = ∫ t in Ioc u v, ⟪w-z t,h t⟫_ℝ := by
        simp only [F, inner_sub_left]
        rw [integral_sub ((q.localInt u v).1.const_inner w) (hi u v).1,
          integral_inner (q.localInt u v).1,← intervalIntegral.integral_of_le huv,
          ← q.delta,← heq,← intervalIntegral.integral_of_le huv]
        have hid : (∫ t in a..u, d t) + (∫ t in u..v, d t) = ∫ t in a..v, d t :=
          intervalIntegral.integral_add_adjacent_intervals (hi a u) (hi u v)
        rw [← hid]
        unfold d
        ring
      have hM : M v = M u + ∫ s in Ioc u v, ‖h s‖ := by
        rw [← intervalIntegral.integral_of_le huv]
        exact (intervalIntegral.integral_add_adjacent_intervals (q.localInt a u).norm
          (q.localInt u v).norm).symm
      change |F v-F u| ≤ 2*ε*M v-2*ε*M u
      rw [hsub,hM,mul_add (2*ε),add_sub_cancel_left,← integral_const_mul,← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ((q.localInt u v).1.norm.const_mul (2*ε))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h₁ := hsmall v ⟨huv,le_rfl⟩
      have h₂ := hsmall t ⟨ht.1.le,ht.2⟩
      refine (norm_sub_le_norm_sub_add_norm_sub w (z u) (z t)).trans ?_
      rw [norm_sub_rev (z u)]
      linarith only [h₁,h₂,hw]
    have h₀ : |F b-F a| ≤ 0 := by
      have ht : Tendsto (fun ε : ℝ => 2*ε*M b - 2*ε*M a) (𝓝[>] 0) (𝓝 0) := by
        have hh : Tendsto (fun ε : ℝ => 2*ε*M b - 2*ε*M a) (𝓝 0)
            (𝓝 (2*0*M b - 2*0*M a)) :=
          (show Continuous (fun ε : ℝ => 2*ε*M b - 2*ε*M a) from by fun_prop).tendsto 0
        simpa using hh.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono H)
    have h' := sub_eq_zero.mp (abs_nonpos_iff.mp h₀)
    simp only [F,intervalIntegral.integral_same,sub_zero] at h'
    exact sub_eq_iff_eq_add.mpr (by rw [sub_eq_iff_eq_add.mp h',add_comm])
  refine ⟨hi,fun a b => ?_⟩
  rcases le_total a b with hab|hab
  · exact he a b hab
  · rw [intervalIntegral.integral_symm,← show f a - f b = _ from he b a hab,neg_sub]

theorem quadratic (q : IntegralCurve y h) :
    IntegralCurve (fun t => ‖y t‖^2 / 2) (fun t => ⟪y t,h t⟫_ℝ) := by
  apply q.chain q.continuous
  intro a b _
  refine ⟨(1/2:ℝ) • (y b+y a),?_,?_⟩
  · rw [show (1/2:ℝ) • (y b+y a) - y a = (1/2:ℝ) • (y b-y a) by module,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  · rw [real_inner_smul_left,inner_add_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (y a) (y b)]
    ring

private theorem slope_exp (u v : ℝ) (hu : u < v) :
    ∃ c ∈ Ioo u v, Real.exp v - Real.exp u = Real.exp c * (v-u) := by
  obtain ⟨c,hc,h⟩ := exists_deriv_eq_slope Real.exp hu Real.continuous_exp.continuousOn
    Real.differentiable_exp.differentiableOn
  rw [Real.deriv_exp] at h
  exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr hu.ne')).mp h).symm⟩

theorem exponential (q : IntegralCurve f g) :
    IntegralCurve (fun t => exp (f t)) (fun t => exp (f t) * g t) := by
  have hr (u v : ℝ) : ⟪u,v⟫_ℝ = u*v := real_inner_comm v u
  have h : IntegralCurve (fun t => exp (f t)) (fun t => ⟪exp (f t),g t⟫_ℝ) := by
    apply q.chain (z := fun t => exp (f t)) (Real.continuous_exp.comp q.continuous)
    intro a b _
    rcases lt_trichotomy (f a) (f b) with h|h|h
    · obtain ⟨c,hc,he⟩ := slope_exp _ _ h
      refine ⟨exp c,?_,?_⟩
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
          (exp_le_exp.mpr hc.1.le)),abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h.le))]
        exact sub_le_sub_right (exp_le_exp.mpr hc.2.le) _
      · rw [hr]; exact he
    · exact ⟨exp (f a),by simp [h],by simp [h]⟩
    · obtain ⟨c,hc,he⟩ := slope_exp _ _ h
      refine ⟨exp c,?_,?_⟩
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
          (exp_le_exp.mpr hc.2.le)),abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr h.le))]
        exact neg_le_neg (sub_le_sub_right (exp_le_exp.mpr hc.1.le) _)
      · rw [hr]
        linarith only [he]
  simpa only [hr] using h

end IntegralCurve
end Critical.ScoreNoise
