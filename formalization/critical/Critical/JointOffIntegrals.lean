import Critical.AlarmMassMoment
import FixedMass.RareMarkedTimeTail

/-! A pointwise deviation estimate for centered derivatives gives a
deviation estimate for a whole arc. Clamping time to the closed arc
allows product measurability without any control on the path away
from this arc. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Moment
open Filter MeasureTheory ProbabilityTheory Set FixedMass
open scoped ENNReal Topology

set_option maxHeartbeats 510000

variable {Z : Type} [MeasurableSpace Z] {a b : ℝ} (μ : Measure Z) [IsProbabilityMeasure μ]
    {X Y : ℝ → Z → ℝ} (x : Moment a b X) (y : Moment a b Y)

def centered : Moment a b (fun t => centeredKernelStatistic μ (X t)) where
  bound := 2*x.bound
  nonneg := mul_nonneg zero_le_two x.nonneg
  size t ht z := by
    have hh := norm_integral_le_of_norm_le_const (μ := μ) (f := X t) (C := x.bound)
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact x.size t ht z)
    rw [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at hh
    exact (abs_sub _ _).trans ((add_le_add (x.size t ht z) hh).trans_eq (two_mul _).symm)
  meas t ht := (x.meas t ht).sub_const _
  cont z := (x.cont z).sub x.mean_cont

include x y in
theorem centered_integral (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t) (z : Z) :
    (∫ t in Ioc a b, centeredKernelStatistic μ (Y t) z) =
      centeredKernelStatistic μ (X b) z - centeredKernelStatistic μ (X a) z := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((x.centered μ).cont z) ?_ (((y.centered μ).cont z).intervalIntegrable_of_Icc hab)
  intro t ht
  exact (hd t ht z).sub (x.mean_deriv y hd ht)

include x in
theorem transfer (hab : a ≤ b) {ε τ M t : ℝ} (he : 0 ≤ ε) (hτ : 0 < τ)
    (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc a b, ∀ z, |X s z| ≤ M)
    (hp : ∀ s ∈ Icc a b, μ.real {z | t < |X s z|} ≤ ε) :
    μ.real {z | (b-a)*t + τ < |∫ s in Ioc a b, X s z|} ≤ (b-a)*M*ε/τ := by
  let c (s : ℝ) := min b (max a s)
  have hc : Continuous c := by unfold c; fun_prop
  have hh (s : ℝ) : c s ∈ Icc a b :=
    ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
  let U (p : ℝ × Z) := X (c p.1) p.2
  have hu : Measurable U := measurable_uncurry_of_continuous_of_measurable
    (u := fun s z => X (c s) z)
    (fun z => (x.cont z).comp_continuous hc hh) (fun s => x.meas _ (hh s))
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hi : Integrable U (ν.prod μ) := (integrable_const M).mono' hu.aestronglyMeasurable
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _ (hh p.1) _)
  have h := measureReal_integral_abs_gt_of_pointwise_tail U hu hi (fun _ => t)
    measurable_const (fun _ => ht) (integrable_const _) hm he hτ
    (.of_forall fun s => .of_forall fun z => hb _ (hh s) z)
    (.of_forall fun s => hp _ (hh s))
  have heq (z : Z) : (∫ s, U (s,z) ∂ν) = ∫ s in Ioc a b, X s z := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hc' : c s = s := by unfold c; rw [max_eq_right hs.1.le,min_eq_right hs.2]
    simp only [U,hc']
  have hv : ν.real univ = b-a := by
    rw [measureReal_def,show ν univ = volume (Ioc a b) from Measure.restrict_apply_univ _,
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simpa only [integral_const,hv,smul_eq_mul,heq] using h

include x y in
theorem centered_transfer (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t)
    {ε τ M t : ℝ} (he : 0 ≤ ε) (hτ : 0 < τ) (hm : 0 ≤ M) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc a b, ∀ z, |centeredKernelStatistic μ (Y s) z| ≤ M)
    (hp : ∀ s ∈ Icc a b, μ.real {z | t < |centeredKernelStatistic μ (Y s) z|} ≤ ε) :
    μ.real {z | (b-a)*t + τ <
      |centeredKernelStatistic μ (X b) z - centeredKernelStatistic μ (X a) z|} ≤
      (b-a)*M*ε/τ := by
  simpa only [x.centered_integral μ y hab hd] using
    (y.centered μ).transfer μ hab he hτ hm ht hb hp

end Critical.Shield.Alarm.Mass.Moment
