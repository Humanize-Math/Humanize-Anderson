import Critical.AlarmColumnMix

/-! Weighted Fubini for the insertion of a quadratic kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {M A B : ℝ} {X Y : Z → ℂ}
    {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    {F : Z → E → ℂ} {K : E → ℂ}


def covariance (μ : Measure Z) (X Y : Z → ℂ) :=
  (∫ z, X z * Y z ∂μ) - (∫ z, X z ∂μ) * ∫ z, Y z ∂μ

structure Mixed (F : Z → E → ℂ) (A : ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  nonneg : 0 ≤ A
  bound : ∀ z y, ‖F z y‖ ≤ A

namespace Mixed

variable (f : Mixed F A)
include f

theorem section₂ (z : Z) : CBound (F z) A :=
  ⟨f.meas.comp (measurable_const.prodMk measurable_id),f.nonneg,f.bound z⟩

theorem section₁ (y : E) : CBound (fun z => F z y) A :=
  ⟨f.meas.comp (measurable_id.prodMk measurable_const),f.nonneg,fun z => f.bound z y⟩

def against (K : E → ℂ) (F : Z → E → ℂ) (ν : Measure E) (z : Z) :=
  ∫ y, K y * F z y ∂ν

theorem product {G : Z → E → ℂ} (g : Mixed G M) :
    Mixed (fun z y => F z y * G z y) (A*M) :=
  ⟨f.meas.mul g.meas,mul_nonneg f.nonneg g.nonneg,
    fun z y => ((f.section₂ z).product (g.section₂ z)).size y⟩

theorem average (μ : Measure Z) [IsProbabilityMeasure μ] :
    CBound (fun y => ∫ z, F z y ∂μ) A :=
  ⟨(f.meas.stronglyMeasurable.integral_prod_left (μ := μ)).measurable,f.nonneg,fun y => (f.section₁ y).average⟩

theorem unweighted (k : CBound K B) :
    (∫ z, against K F ν z ∂μ) = ∫ y, K y * (∫ z, F z y ∂μ) ∂ν := by
  have hc : Integrable (fun z : Z × E => K z.2 * F z.1 z.2) (μ.prod ν) := by
    refine (integrable_const (B*A)).mono'
      (((k.meas.comp measurable_snd).mul f.meas).aestronglyMeasurable)
      (.of_forall fun z => (k.product (f.section₂ z.1)).size _)
  exact (integral_integral_swap hc).trans (integral_congr_ae
    (.of_forall fun y => integral_const_mul _ _))

theorem contracted (k : CBound K B) (ν : Measure E) [IsProbabilityMeasure ν] :
    CBound (against K F ν) (B*A) := by
  have hm : Measurable (fun z : Z × E => K z.2 * F z.1 z.2) :=
    (k.meas.comp measurable_snd).mul f.meas
  exact ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,mul_nonneg k.nonneg f.nonneg,
    fun z => (k.product (f.section₂ z)).average⟩

theorem weight (h : CBound X M) : Mixed (fun z y => F z y * X z) (A*M) :=
  f.product ⟨h.meas.comp measurable_fst,h.nonneg,fun z _ => h.size z⟩

theorem weighted (k : CBound K B) (h : CBound X M) :
    (∫ z, against K F ν z * X z ∂μ) =
      ∫ y, K y * (∫ z, F z y * X z ∂μ) ∂ν := by
  refine Eq.trans ?_ ((f.weight h).unweighted k)
  apply integral_congr_ae
  filter_upwards with z
  rw [against,against,← integral_mul_const]
  simp only [mul_assoc]

theorem centered (k : CBound K B) (h : CBound X M) {c : ℂ}
    (he : ∀ z, Y z = against K F ν z - c) (hy : (∫ z, Y z ∂μ) = 0) :
    (∫ z, Y z * X z ∂μ) =
      ∫ y, K y * covariance μ (fun z => F z y) X ∂ν := by
  have hc : c = ∫ z, against K F ν z ∂μ := by
    simp_rw [he] at hy
    rw [integral_sub (f.contracted k ν).integrable (integrable_const c),integral_const,
      measureReal_univ_eq_one,one_smul,sub_eq_zero] at hy
    exact hy.symm
  simp_rw [he,sub_mul]
  rw [integral_sub ((f.contracted k ν).product h).integrable (h.integrable.const_mul _),
    integral_const_mul,hc,f.weighted k h,f.unweighted k,← integral_mul_const,
    ← integral_sub (k.product ((f.weight h).average μ)).integrable
      ((k.product (f.average μ)).integrable.mul_const _)]
  simp only [covariance,mul_sub,mul_assoc]

end Mixed
end Critical.Shield.Alarm.Mass.Force
