import Critical.FastSection
import Critical.AlarmMassMoment
import Critical.AlarmMassCov

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Shield.Alarm.Mass
open scoped NNReal
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic}

variable {V T X Y : ℝ → Ω → ℝ}

theorem endpoint {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, |g t| ≤ B) :
    |f 1 - f 0| ≤ B := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc hd
  simpa only [slope_def_field,sub_zero,div_one,he] using h t ht

def sumMoment (x : Moment 0 1 X) (y : Moment 0 1 Y) : Moment 0 1 (fun s z => X s z + Y s z) where
  bound := x.bound+y.bound
  nonneg := add_nonneg x.nonneg y.nonneg
  size t ht z := (abs_add_le _ _).trans (add_le_add (x.size t ht z) (y.size t ht z))
  meas t ht := (x.meas t ht).add (y.meas t ht)
  cont z := (x.cont z).add (y.cont z)

theorem drift_eq (μ : Measure Ω) (x y : Ω → ℝ) :
    Moment.drift μ x y = 2*cov μ x y := by
  rw [Moment.drift,integral_const_mul,cov]
  ring

theorem cov_swap (μ : Measure Ω) (x y : Ω → ℝ) : cov μ x y = cov μ y x := by
  unfold cov
  simp only [mul_comm (x _),mul_comm (∫ z, x z ∂μ)]

variable (μ) (v : Moment 0 1 V) (w : Moment 0 1 T) (x : Moment 0 1 X) (y : Moment 0 1 Y)
  (hv : ∀ s ∈ Ioo (0:ℝ) 1, ∀ z, HasDerivAt (fun r => V r z) (X s z) s)
  (hw : ∀ s ∈ Ioo (0:ℝ) 1, ∀ z, HasDerivAt (fun r => T r z) (Y s z) s)

include v w x y hv hw in
theorem mixed_derivative (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => Moment.drift μ (V r) (T r))
      (2*cov μ (Y t) (V t)+2*cov μ (X t) (T t)) t := by
  have he := v.mean_deriv x (μ := μ) hv ht
  have hf := w.mean_deriv y (μ := μ) hw ht
  have hg := (v.mul w).mean_deriv (sumMoment (x.mul w) (v.mul y)) (μ := μ)
    (fun r hr z => (hv r hr z).mul (hw r hr z)) ht
  have hj := Ioo_subset_Icc_self ht
  rw [integral_add ((x.mul w).int hj) ((v.mul y).int hj)] at hg
  rw [cov_swap μ (Y t)]
  simp_rw [drift_eq,cov]
  convert (hg.sub (he.mul hf)).const_mul 2 using 1
  ring

include v x hv in
theorem variance_bound (h : ∀ t ∈ Ioo (0:ℝ) 1, |2*cov μ (V t) (X t)| ≤ B) :
    |ProbabilityTheory.variance (V 1) μ - ProbabilityTheory.variance (V 0) μ| ≤ B :=
  endpoint v.variance_cont (fun _ ht => v.variance_deriv x hv ht)
    (fun _ ht => by rw [drift_eq]; exact h _ ht)

include v w x y hv hw in
theorem mixed_bound (h : ∀ t ∈ Ioo (0:ℝ) 1,
    |2*cov μ (Y t) (V t)+2*cov μ (X t) (T t)| ≤ B) :
    |Moment.drift μ (V 1) (T 1) - Moment.drift μ (V 0) (T 0)| ≤ B :=
  endpoint (v.drift_cont w) (fun _ ht => mixed_derivative μ v w x y hv hw ht) h

end Critical.LinearFlow.Meter

