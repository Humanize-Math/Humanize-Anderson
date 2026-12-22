import Critical.AlarmMeanFrame

/-! Bilinear relative correlation as a real bounded map on the column
space. This permits ordinary differentiation under the Bochner integral
at each finite cutoff, without pointwise differentiation of L² functions. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 920000

theorem cross_bound (u v : UnitTorusL2) : ‖correlation u v‖ ≤ ‖u‖ * ‖v‖ := by
  apply Stay.Source.supBall_norm (by positivity)
  filter_upwards [correlation_ae u v] with x hx
  rw [hx]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

def cross : UnitTorusL2 →L[ℝ] UnitTorusL2 →L[ℝ] UnitTorusL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun u => (correlation u).restrictScalars ℝ
       map_add' := by
         intro u v
         apply ContinuousLinearMap.ext
         intro w
         change correlation (u+v) w = correlation u w + correlation v w
         apply Lp.ext
         filter_upwards [correlation_ae (u+v) w,correlation_ae u w,correlation_ae v w,
           Lp.coeFn_add (correlation u w) (correlation v w)] with z h h₁ h₂ h₃
         rw [h,h₃,Pi.add_apply,h₁,h₂,map_add,inner_add_left]
       map_smul' := by
         intro c u
         apply ContinuousLinearMap.ext
         intro w
         change correlation (c • u) w = c • correlation u w
         apply Lp.ext
         filter_upwards [correlation_ae (c • u) w,correlation_ae u w,
           Lp.coeFn_smul c (correlation u w)] with z h h₁ h₂
         rw [h,h₂,Pi.smul_apply,h₁,← Complex.coe_smul,map_smul,inner_smul_left,Complex.conj_ofReal,← Complex.coe_smul,smul_eq_mul] } :
      UnitTorusL2 →ₗ[ℝ] UnitTorusL2 →L[ℝ] UnitTorusL2)
    1 (fun u => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) (cross_bound u))

theorem cross_apply (u v : UnitTorusL2) : cross u v = correlation u v := rfl

variable {Z : Type} [MeasurableSpace Z] {a b : ℝ} {μ : Measure Z} [IsProbabilityMeasure μ]

structure VectorMoment (a b : ℝ) (X : ℝ → Z → UnitTorusL2) where
  bound : ℝ
  nonneg : 0 ≤ bound
  size : ∀ t ∈ Icc a b, ∀ z, ‖X t z‖ ≤ bound
  meas : ∀ t ∈ Icc a b, Measurable (X t)
  cont : ∀ z, ContinuousOn (fun t => X t z) (Icc a b)

namespace VectorMoment
variable {X Y : ℝ → Z → UnitTorusL2} (x : VectorMoment a b X) (y : VectorMoment a b Y)

def add : VectorMoment a b (fun t z => X t z + Y t z) where
  bound := x.bound + y.bound
  nonneg := add_nonneg x.nonneg y.nonneg
  size t ht z := (norm_add_le _ _).trans (add_le_add (x.size t ht z) (y.size t ht z))
  meas _ ht := (x.meas _ ht).add (y.meas _ ht)
  cont z := (x.cont z).add (y.cont z)

def pair : VectorMoment a b (fun t z => correlation (X t z) (Y t z)) where
  bound := x.bound * y.bound
  nonneg := mul_nonneg x.nonneg y.nonneg
  size t ht z := (cross_bound _ _).trans
    (mul_le_mul (x.size _ ht _) (y.size _ ht _) (norm_nonneg _) x.nonneg)
  meas t ht := by
    apply Stay.Source.measurable_by_fourier
    intro k
    let f := innerSL ℂ (torusOperatorFourierBasis 1 k)
    have he (z : Z) : (torusOperatorFourierBasis 1).repr (correlation (X t z) (Y t z)) k =
        star (f (X t z)) * f (Y t z) := by
      have hh := correlation_repr (X t z) (Y t z) k
      simpa only [HilbertBasis.repr_apply_apply,f,innerSL_apply] using hh
    simp only [he]
    exact (continuous_star.measurable.comp (f.measurable.comp (x.meas t ht))).mul (f.measurable.comp (y.meas t ht))
  cont z := by
    have hc : ContinuousOn (fun t => cross (X t z) (Y t z)) (Icc a b) :=
      (cross.continuous.comp_continuousOn (x.cont z)).clm_apply (y.cont z)
    simpa only [cross_apply] using hc

def weight {w : ℝ → Z → ℝ} (h : Moment a b w) :
    VectorMoment a b (fun t z => (w t z:ℂ) • X t z) where
  bound := h.bound*x.bound
  nonneg := mul_nonneg h.nonneg x.nonneg
  size t ht z := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (h.size _ ht _) (x.size _ ht _) (norm_nonneg _) h.nonneg
  meas _ ht := (Complex.continuous_ofReal.measurable.comp (h.meas _ ht)).smul (x.meas _ ht)
  cont z := (Complex.continuous_ofReal.comp_continuousOn (h.cont z)).smul (x.cont z)

include x

theorem int {t : ℝ} (ht : t ∈ Icc a b) : Integrable (X t) μ :=
  (integrable_const x.bound).mono' (x.meas t ht).aestronglyMeasurable
    (.of_forall fun z => x.size t ht z)

theorem mean_cont : ContinuousOn (fun t => ∫ z, X t z ∂μ) (Icc a b) := by
  apply continuousOn_of_dominated (bound := fun _ => x.bound)
  · exact fun t ht => (x.meas t ht).aestronglyMeasurable
  · intro t ht
    exact .of_forall fun z => x.size t ht z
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
    exact y.size _ (Ioo_subset_Icc_self (hu h)) z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := X) (F' := Y)
    hε hm (x.int he) (y.meas t he).aestronglyMeasurable (.of_forall hb)
    (integrable_const _) (.of_forall fun z u h => hd u (hu h) z)).2


end VectorMoment

end Critical.Shield.Alarm.Mass
