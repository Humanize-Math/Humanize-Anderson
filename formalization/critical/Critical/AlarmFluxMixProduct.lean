import Critical.AlarmFluxMixReadRms
import Critical.JointScanCross

/-! Quadratic products of heat-smoothed kernels. A second moment
of the product is paid by fourth moments of the two random ends. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B K L : ℝ} {F G : Z → ℝ}

theorem four_product (h : ∀ z, |F z| ≤ A) (g : ∀ z, |G z| ≤ B)
    (hf : Measurable F) (hg : Measurable G) (hK : 0 < K) (hL : 0 < L)
    (hu : (∫ z, |F z|^4 ∂μ) ≤ K^4) (hv : (∫ z, |G z|^4 ∂μ) ≤ L^4) :
    (∫ z, |F z*G z|^2 ∂μ) ≤ (K*L)^2 := by
  let X (z) := ((|F z|^2:ℝ):ℂ)
  let Y (z) := ((|G z|^2:ℝ):ℂ)
  have hx : CBound X (A^2) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (hf.abs.pow_const _),sq_nonneg _,?_⟩
    intro z
    unfold X
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h z) _
  have hy : CBound Y (B^2) := by
    refine ⟨Complex.continuous_ofReal.measurable.comp (hg.abs.pow_const _),sq_nonneg _,?_⟩
    intro z
    unfold Y
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (g z) _
  have hs := column_product (μ := μ) hx hy (sq_pos_of_pos hK) (sq_pos_of_pos hL)
  simp only [X,Y,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← pow_mul,
    show (2:ℕ)*2 = 4 from rfl,Complex.conj_ofReal,← Complex.ofReal_mul,← mul_pow,
    ← abs_mul,integral_complex_ofReal,Real.norm_of_nonneg
      (integral_nonneg (μ := μ) (fun z => sq_nonneg |F z*G z|))] at hs
  exact hs hu hv

theorem avg_square {E : Type} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {F : Z → E → ℝ} {U : E → ℝ} {Y : Z → ℝ}
    (hu : Integrable U ν) (hp : ∀ u, 0 < U u)
    (hm : Measurable (Function.uncurry F)) (hf : ∀ z u, |F z u| ≤ A)
    (hy : Measurable Y) (hg : ∀ z, |Y z| ≤ B)
    (he : ∀ z, Y z = ∫ u, F z u ∂ν)
    (h₂ : ∀ u, (∫ z, |F z u|^2 ∂μ) ≤ U u ^ 2) :
    (∫ z, |Y z|^2 ∂μ) ≤ (∫ u, U u ∂ν)^2 := by
  let S := Real.sqrt (∫ z, |Y z|^2 ∂μ)
  have hs : S^2 = (∫ z, |Y z|^2 ∂μ) := Real.sq_sqrt (integral_nonneg (fun z => sq_nonneg _))
  have hs' : 0 ≤ S := Real.sqrt_nonneg _
  rw [← hs]
  rcases hs'.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae μ) (fun _ => trivial)).exists
  have hb := (abs_nonneg _).trans (hg z)
  have hc : Integrable (fun a : Z × E => F a.1 a.2 * Y a.1) (μ.prod ν) := by
    refine (integrable_const (A*B)).mono' (hm.mul
      (hy.comp measurable_fst)).aestronglyMeasurable (.of_forall ?_)
    intro a
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hf _ _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf a.1 a.2))
  have ha : (∫ z, (∫ u, F z u * Y z ∂ν) ∂μ) = S^2 := by
    rw [hs]
    apply integral_congr_ae
    filter_upwards with z
    rw [integral_mul_const,← he z,sq_abs,sq]
  rw [integral_integral_swap hc] at ha
  have hz : S^2 ≤ (∫ u, U u ∂ν)*S := by
    rw [← integral_mul_const,← ha]
    refine integral_mono hc.integral_prod_right (hu.mul_const S) ?_
    intro u
    have hX : CBound (fun z => (F z u:ℂ)) A :=
      ⟨Complex.continuous_ofReal.measurable.comp (hm.comp (measurable_id.prodMk measurable_const)),
        (abs_nonneg _).trans (hf z u),fun z => by simpa using hf z u⟩
    have hY : CBound (fun z => (Y z:ℂ)) B :=
      ⟨Complex.continuous_ofReal.measurable.comp hy,hb,fun z => by simpa using hg z⟩
    have hh := column_product (μ := μ) hX hY (hp u) h
    simp only [Complex.norm_real,Real.norm_eq_abs,Complex.conj_ofReal,← Complex.ofReal_mul,
      integral_complex_ofReal] at hh
    exact (le_abs_self _).trans (hh (h₂ u) hs.ge)
  rw [sq] at hz
  exact pow_le_pow_left₀ hs' (le_of_mul_le_mul_right hz h) _

end Critical.Shield.Alarm.OffBall.Source.Mark
