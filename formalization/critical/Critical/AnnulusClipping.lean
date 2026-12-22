import Critical.AnnulusMotion
import Critical.ShortBlock
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Clipping
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularClippingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}







def clip (b x : ℝ) := max (-b) (min b x)

theorem clip_lip (b x y : ℝ) : |clip b x - clip b y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

private theorem clip_zero {f : ℝ → ℝ} {t : ℝ} (b : ℝ) (hd : HasDerivAt f 0 t) :
    HasDerivAt (fun r => clip b (f r)) 0 t := by
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd) ε hε] with u hu
  simp only [dist_zero_right,slope_def_module,norm_smul,Real.norm_eq_abs] at hu ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (clip_lip _ _ _) (abs_nonneg _)) hu

theorem clip_derivative {f : ℝ → ℝ} {b t d : ℝ} (hd : HasDerivAt f d t)
    (ht : |f t| = b → d = 0) :
    HasDerivAt (fun r => clip b (f r)) (if |f t| < b then d else 0) t := by
  split_ifs with h
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.abs.eventually (gt_mem_nhds h)] with u hu
    exact (by rw [clip,min_eq_right (abs_lt.mp hu).2.le,max_eq_right (abs_lt.mp hu).1.le])
  rcases (le_of_not_gt h).eq_or_lt with he|he
  · exact clip_zero b (ht he.symm ▸ hd)
  rcases lt_abs.mp he with he|he
  · refine (hasDerivAt_const _ (clip b (f t))).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds he)] with u hu
    rw [clip,clip,min_eq_left he.le,min_eq_left (le_of_lt hu)]
  · refine (hasDerivAt_const _ (clip b (f t))).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (show f t < -b by linarith))] with u hu
    rw [clip,clip,max_eq_left ((min_le_right _ _).trans (le_of_lt hu)),
      max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem crossings {f d : ℝ → ℝ} (b : ℝ) (hd : ∀ t, HasDerivAt f (d t) t) :
    ∀ᵐ t : ℝ, f t = b → d t = 0 := by
  let S := {t | f t = b ∧ d t ≠ 0}
  have hh (t) (ht : t ∈ S) : ({t} : Set ℝ) ∈ 𝓝[S] t := by
    have hu : ∀ᶠ u in 𝓝[≠] t, f u ≠ b := (hd t).eventually_ne ht.2
    change ∀ᶠ u in 𝓝[S] t, u = t
    filter_upwards [self_mem_nhdsWithin,
      (eventually_nhdsWithin_iff.mp hu).filter_mono nhdsWithin_le_nhds] with u hu' hn
    by_contra he
    exact hn he hu'.1
  obtain ⟨T,_,hc,he⟩ := TopologicalSpace.countable_cover_nhdsWithin (f:=fun t => {t}) hh
  have ht : S.Countable := hc.mono fun t ht => by
    simpa using he ht
  rw [ae_iff]
  simpa only [Classical.not_imp,S] using
    (ht.measure_zero (volume : Measure ℝ))

theorem regular {F D : ℝ → UnitTorus → ℝ} (b : ℝ)
    (hf : Measurable (Function.uncurry F)) (hm : Measurable (Function.uncurry D))
    (hd : ∀ t x, HasDerivAt (fun u => F u x) (D t x) t) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂(volume : Measure UnitTorus), |F t x| = b → D t x = 0 := by
  have h : MeasurableSet {z : ℝ × UnitTorus | |F z.1 z.2| = b → D z.1 z.2 = 0} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun hf.abs measurable_const).compl.union
      (measurableSet_eq_fun hm measurable_const)
  apply (Measure.ae_ae_comm h).mpr
  filter_upwards with x
  filter_upwards [crossings b (fun t => hd t x),crossings (-b) (fun t => hd t x)] with t h₁ h₂
  intro he
  rcases le_total 0 (F t x) with hx|hx
  · exact h₁ ((abs_of_nonneg hx).symm.trans he)
  · rw [abs_of_nonpos hx] at he
    apply h₂; linarith

end Critical.Shield.Method.Vary.Gauge.Clipping
