import PaperAlignment.WaveAverageRaw

/-! Uniform integrability at a fixed cutoff, centering, and removal
of the mean by stationarity at each nonzero cosine. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)


local instance addPairEdge {X : Type*} [MeasurableSpace X] [Add X] [MeasurableAdd X] :
    MeasurableAdd (X × X) :=
  ⟨fun z => (measurable_fst.const_add z.1).prodMk (measurable_snd.const_add z.2),
    fun z => (measurable_fst.add_const z.1).prodMk (measurable_snd.add_const z.2)⟩
local instance : endpointVolume.IsAddLeftInvariant := by
  unfold endpointVolume
  exact Measure.prod.instIsAddLeftInvariant

namespace Width
variable {y} (w : Width y)

theorem measured_centered (Q : ProbabilityMeasure Ω) :
    Measurable (Function.uncurry (w.centered Q)) := by
  have hm : Measurable (fun p => ∫ ω, w.raw ω p ∂(Q : Measure Ω)) :=
    ((w.measured_raw.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  exact w.measured_raw.sub (hm.comp measurable_snd)

theorem field (hs : Covariant Q y.unsmoothed) : Field Q (w.centered Q) := by
  obtain ⟨U,hu,hb⟩ := w.raw_bound
  have hm := w.measured_centered Q
  have hc (ω : Ω) (z : Edge) : ‖w.centered Q ω z‖ ≤ U+U := by
    refine (norm_sub_le _ _).trans (add_le_add (hb ω z) ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    exact (integral_mono (w.raw_point Q z).norm (integrable_const U)
      (fun a => hb a z)).trans_eq (by simp)
  have hi (ω : Ω) : Integrable (w.centered Q ω) νₑ :=
    (integrable_const (U+U)).mono' (hm.comp ((measurable_const (a:=ω)).prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hc ω))
  refine ⟨(w.raw_stationary hs).center,hm,hi,?_,?_⟩
  · have hf : Measurable (mass νₑ (w.centered Q)) :=
      hm.norm.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_const ((U+U)^4)).mono' (hf.pow_const 4).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (mass νₑ (w.centered Q) ω)^4)]
    apply pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _))
    exact (integral_mono (hi ω).norm (integrable_const (U+U)) (hc ω)).trans_eq
      (by simp [endpointVolume])
  · intro p
    rw [show (fun ω => w.centered Q ω p) =
      fun ω => w.raw ω p - ∫ x, w.raw x p ∂μ₀ from rfl,
      integral_sub (w.raw_point Q p) (integrable_const _)]
    simp

theorem recenter (Q : ProbabilityMeasure Ω) {X : Ω → ℝ} {a : Edge → ℂ} {A : ℝ}
    (hX : Represents νₑ w.raw X a) (hm : Measurable a) (ha : ∀ p, ‖a p‖ ≤ A) :
    Represents νₑ (w.centered Q) (fun ω => X ω - ∫ x, X x ∂(Q : Measure Ω)) a := by
  intro ω
  rw [Complex.ofReal_sub,← integral_complex_ofReal]
  simp_rw [hX _,swap hm ha (w.raw_integrable Q),centered,mul_sub]
  exact (integral_sub (weighted hm ha (w.raw_sample ω))
    (weighted hm ha (w.raw_integrable Q).integral_prod_right)).symm

theorem off_mean (hs : Covariant Q y.unsmoothed) {X : Ω → ℝ} {k : WaveIndex n} {u : ℝ}
    (hX : Represents νₑ w.raw X (legTest k u)) (hu : |u| ≤ 2) :
    (∫ ω, X ω ∂μ₀) = 0 := by
  have hr := w.raw_stationary hs
  have hm : Measurable (fun z : UnitTorus × Edge => legTest k u ((z.1,z.1) + z.2)) :=
    (leg_cont k u).measurable.comp (by
      change Measurable (fun z : UnitTorus × Edge => (z.1+z.2.1,z.1+z.2.2))
      fun_prop)
  have hi : Integrable (fun p => ∫ ω, w.raw ω p ∂μ₀) νₑ :=
    (w.raw_integrable Q).integral_prod_right
  have ht := averaging (leg_price k hu) hi
    (fun z => (z,z)) hr.mean hm
  have hz (x : Edge) : (∫ z, legTest k u ((z,z) + x)) = 0 := by
    change (∫ z, (u:ℂ)*test (momentum k) (z + x.1)) = 0
    simp_rw [add_comm _ x.1,integral_const_mul,test_mean,mul_zero]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hX _,swap (leg_cont _ _).measurable (leg_price _ hu) (w.raw_integrable Q)]
  erw [ht]
  simp_rw [hz,zero_mul,integral_zero,Complex.ofReal_zero]
end Width

end Kernel
end Critical.Waves
end
