import Critical.AlarmMassMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A weak-in-expectation bound on the derivative controls the
first absolute moment of a difference on every subinterval. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open MeasureTheory Mass Set
set_option maxHeartbeats 480000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {X Y : ℝ → Z → ℝ} {a b s t D : ℝ}

theorem first_arc (f : Moment a b X) (g : Moment a b Y)
    (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun x => X x z) (Y t z) t)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hb : ∀ u ∈ Ioo s t, (∫ z, |Y u z| ∂μ) ≤ D) :
    (∫ z, |X t z - X s z| ∂μ) ≤ D*(t-s) := by
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have hs' : s ∈ Icc a b := ⟨hs,hst.le.trans ht⟩
  have ht' : t ∈ Icc a b := ⟨hs.trans hst.le,ht⟩
  let k (z) := if X s z ≤ X t z then (1:ℝ) else -1
  have hm : Measurable k := measurable_const.ite
    (measurableSet_le (f.meas _ hs') (f.meas _ ht')) measurable_const
  have hk (z) : |k z| = 1 := by unfold k; split <;> simp
  let v : Moment a b (fun _ z => k z) :=
    ⟨1,zero_le_one,fun _ _ z => (hk z).le,fun _ _ => hm,fun _ => continuousOn_const⟩
  let F (u) := ∫ z, X u z * k z ∂μ
  let G (u) := ∫ z, Y u z * k z ∂μ
  have hc : ContinuousOn F (Icc s t) :=
    ((f.mul v).mean_cont (μ := μ)).mono (Icc_subset_Icc hs ht)
  have he (u) (hu : u ∈ Ioo s t) : HasDerivAt F (G u) u := by
    refine (f.mul v).mean_deriv (g.mul v) ?_ (Ioo_subset_Ioo hs ht hu)
    exact fun x hx z => (hd x hx z).mul_const (k z)
  have hf : (∫ z, |X t z - X s z| ∂μ) = F t - F s := by
    unfold F
    rw [← integral_sub ((f.mul v).int ht') ((f.mul v).int hs')]
    apply integral_congr_ae
    filter_upwards with z
    unfold k
    split
    · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rename_i h; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope F G hst hc he
  have hg : G u ≤ D := by
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    simp_rw [abs_mul,hk,mul_one]
    exact hb u hu
  rw [hu'] at hg
  rw [hf]
  exact (div_le_iff₀ (sub_pos.mpr hst)).mp hg

theorem loss_add {U V : Z → ℝ} (hu : Integrable U μ) (hv : Integrable V μ)
    {r t : ℝ} :
    (∫ z, |V z - t| ∂μ) ≤ (∫ z, |U z - r| ∂μ) +
      (∫ z, |V z - U z| ∂μ) + |t-r| := by
  have h₁ := (hu.sub (integrable_const r)).abs
  have h₂ := (hv.sub hu).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((h₁.add h₂).add (integrable_const |t-r|)) (.of_forall ?_)).trans_eq ?_
  · intro z
    simp only [Pi.add_apply,Pi.sub_apply]
    have he := abs_add_le (U z - r + (V z - U z)) (r - t)
    rw [show U z-r+(V z-U z)+(r-t) = V z-t by ring,abs_sub_comm r t] at he
    exact he.trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [integral_add' (h₁.add h₂) (integrable_const _),integral_add' h₁ h₂,
    integral_const,measureReal_univ_eq_one,one_smul]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Mark

