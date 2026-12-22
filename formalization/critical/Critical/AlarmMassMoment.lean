import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Variance

/-! Differentiation of the real variance on a closed arc. The
dominating constants depend on the frozen cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {a b : ℝ} {μ : Measure Z} [IsProbabilityMeasure μ]

structure Moment (a b : ℝ) (X : ℝ → Z → ℝ) where
  bound : ℝ
  nonneg : 0 ≤ bound
  size : ∀ t ∈ Icc a b, ∀ z, |X t z| ≤ bound
  meas : ∀ t ∈ Icc a b, Measurable (X t)
  cont : ∀ z, ContinuousOn (fun t => X t z) (Icc a b)

namespace Moment
variable {X Y : ℝ → Z → ℝ} (x : Moment a b X) (y : Moment a b Y)

def mul : Moment a b (fun t z => X t z * Y t z) where
  bound := x.bound*y.bound
  nonneg := mul_nonneg x.nonneg y.nonneg
  size t ht z := by
    rw [abs_mul]
    exact mul_le_mul (x.size t ht z) (y.size t ht z) (abs_nonneg _) x.nonneg
  meas t ht := (x.meas t ht).mul (y.meas t ht)
  cont z := (x.cont z).mul (y.cont z)

def scale (c : ℝ) : Moment a b (fun t z => c * X t z) where
  bound := |c| * x.bound
  nonneg := mul_nonneg (abs_nonneg _) x.nonneg
  size t ht z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (x.size t ht z) (abs_nonneg _)
  meas t ht := measurable_const.mul (x.meas t ht)
  cont z := continuousOn_const.mul (x.cont z)

include x

theorem int {t : ℝ} (ht : t ∈ Icc a b) : Integrable (X t) μ :=
  (integrable_const x.bound).mono' (x.meas t ht).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact x.size t ht z)

theorem mean_cont : ContinuousOn (fun t => ∫ z, X t z ∂μ) (Icc a b) := by
  apply continuousOn_of_dominated (bound := fun _ => x.bound)
  · exact fun t ht => (x.meas t ht).aestronglyMeasurable
  · intro t ht
    exact .of_forall fun z => by rw [Real.norm_eq_abs]; exact x.size t ht z
  · exact integrable_const _
  · exact .of_forall x.cont

include y in
theorem mean_deriv
    (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ z, X s z ∂μ) (∫ z, Y t z ∂μ) t := by
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht)
  have he := Ioo_subset_Icc_self ht
  have hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (X u) μ :=
    (show ∀ᶠ u in 𝓝 t, u ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono
      fun u h => (x.meas u h).aestronglyMeasurable
  have hb (z : Z) (u : ℝ) (h : u ∈ Metric.ball t ε) : ‖Y u z‖ ≤ y.bound := by
    rw [Real.norm_eq_abs]
    exact y.size _ (Ioo_subset_Icc_self (hu h)) z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := X) (F' := Y)
    hε hm (x.int he) (y.meas t he).aestronglyMeasurable (.of_forall hb)
    (integrable_const _) (.of_forall fun z u h => hd u (hu h) z)).2

theorem variance_eq {t : ℝ} (ht : t ∈ Icc a b) :
    variance (X t) μ =
      (∫ z, X t z*X t z ∂μ) - (∫ z, X t z ∂μ)*(∫ z, X t z ∂μ) := by
  let c := ∫ z, X t z ∂μ
  have hh := (x.mul x).int (μ := μ) ht
  have hk := (x.int (μ := μ) ht).const_mul (2*c)
  rw [variance_eq_integral (x.meas _ ht).aemeasurable]
  change (∫ z, (X t z-c)^2 ∂μ) = (∫ z, X t z*X t z ∂μ) - c*c
  have he (z : Z) : (X t z-c)^2 = X t z*X t z - 2*c*X t z + c*c := by ring
  simp_rw [he]
  have hs : Integrable (fun z => X t z*X t z - 2*c*X t z) μ := hh.sub hk
  rw [integral_add hs (integrable_const _),integral_sub hh hk,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  unfold c
  ring

theorem variance_cont : ContinuousOn (fun t => variance (X t) μ) (Icc a b) := by
  have hm := x.mean_cont (μ := μ)
  exact ((x.mul x).mean_cont.sub (hm.mul hm)).congr (fun _ ht => x.variance_eq ht)

def drift (μ : Measure Z) (X Y : Z → ℝ) :=
  (∫ z, 2*(X z*Y z) ∂μ) - ((∫ z, Y z ∂μ)*(∫ z, X z ∂μ) +
    (∫ z, X z ∂μ)*(∫ z, Y z ∂μ))

include y

theorem drift_cont :
    ContinuousOn (fun t => drift μ (X t) (Y t)) (Icc a b) := by
  have hx := x.mean_cont (μ := μ)
  have hy := y.mean_cont (μ := μ)
  exact ((x.mul y).scale 2).mean_cont.sub ((hy.mul hx).add (hx.mul hy))

theorem variance_deriv
    (hd : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => X s z) (Y t z) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => variance (X s) μ) (drift μ (X t) (Y t)) t := by
  have hh := x.mean_deriv y (μ := μ) hd ht
  have hk := (x.mul x).mean_deriv ((x.mul y).scale 2) (μ := μ)
    (fun s hs z => by
      convert (hd s hs z).mul (hd s hs z) using 1
      ring) ht
  apply (hk.sub (hh.mul hh)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact x.variance_eq hs

end Moment
end Critical.Shield.Alarm.Mass
