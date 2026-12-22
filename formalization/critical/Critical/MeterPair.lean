import FixedMass.QuadraticTightnessBoundary

/-! Termwise admissibility of the motion in T:Z.  Pull out a single
Gaussian coordinate from the second region. The scalar test on that line
uses a continuous version, since the original sample space may omit
Gaussian-null sets. The centered factor remains
in the first region. No derivative of that factor is used. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B Y N H Q : Ω → ℝ}
local notation "γ" => gaussianReal 0 1

structure Slice (μ : Measure Ω) (B Y N H Q : Ω → ℝ) where
  α : Type
  [m : MeasurableSpace α]
  ν : Measure α
  [prob : IsProbabilityMeasure ν]
  sample : α × ℝ → Ω
  meas : Measurable sample
  law : (ν.prod γ).map sample = μ
  y : α → ℝ
  disjoint : ∀ᵐ a ∂ν, ∀ᵐ t ∂γ, Y (sample (a,t)) = y a ∧ N (sample (a,t)) = t
  line : α → ℝ → ℝ
  version : ∀ᵐ a ∂ν, ∀ᵐ t ∂γ, B (sample (a,t)) = line a t
  continuous : ∀ᵐ a ∂ν, Continuous (line a)
  partialD : ∀ᵐ a ∂ν, ∀ᵐ t : ℝ, HasDerivAt (line a) (H (sample (a,t))) t
  bound : ∀ᵐ a ∂ν, ∃ M : ℝ, ∀ t, ‖line a t‖ ≤ M
  lip : ∀ᵐ a ∂ν, ∀ u v : ℝ, ∃ K : ℝ≥0,
    LipschitzOnWith K (fun t => gaussianPDFReal 0 1 t * line a t) (Icc u v)
  finite : ∀ᵐ a ∂ν, Integrable (fun t => gaussianPDFReal 0 1 t * H (sample (a,t)))
  primitive : ∀ᵐ t ∂γ, (∫ a, Q (sample (a,t)) ∂ν) =
    ∫ a, Y (sample (a,t)) * B (sample (a,t)) ∂ν
  coord : ∀ᵐ t ∂γ, ∀ᵐ a ∂ν, N (sample (a,t)) = t
  middle : Integrable (fun z => N z * (Y z * B z)) μ
  left : Integrable (fun z => Y z * H z) μ
  right : Integrable (fun z => N z * Q z) μ

namespace Slice
attribute [local instance] m prob
variable (s : Slice μ B Y N H Q)

private theorem row {F : Ω → ℝ} (hf : Integrable F μ) :
    (∫ z, F z ∂μ) = ∫ a, ∫ t, F (s.sample (a,t)) ∂γ ∂s.ν := by
  rw [← s.law] at hf
  conv_lhs => rw [← s.law]
  rw [integral_map s.meas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_aemeasurable s.meas.aemeasurable)

private theorem col {F : Ω → ℝ} (hf : Integrable F μ) :
    (∫ z, F z ∂μ) = ∫ t, ∫ a, F (s.sample (a,t)) ∂s.ν ∂γ := by
  rw [← s.law] at hf
  conv_lhs => rw [← s.law]
  rw [integral_map s.meas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm _ (hf.comp_aemeasurable s.meas.aemeasurable)

include s in
theorem gaussian :
    (∫ z, Y z * H z ∂μ) = ∫ z, N z * (Y z * B z) ∂μ := by
  rw [s.row s.left,s.row s.middle]
  apply integral_congr_ae
  filter_upwards [s.continuous,s.partialD,s.bound,s.lip,s.finite,s.disjoint,s.version]
    with a hc hd hb hl hi hs hv
  obtain ⟨M,hM⟩ := hb
  have he := FixedMass.gaussianReal_integral_mul_eq_ae_derivative hc hd hM hl hi
  calc
    _ = ∫ t, s.y a * H (s.sample (a,t)) ∂γ :=
      integral_congr_ae (hs.mono fun t ht => by rw [ht.1])
    _ = ∫ t, s.y a * (t * s.line a t) ∂γ := by rw [integral_const_mul,
        integral_const_mul,he]
    _ = _ := integral_congr_ae ((hs.and hv).mono fun t ht => by rw [ht.1.1,ht.1.2,ht.2]; ring)

include s in
theorem ou : (∫ z, N z * Q z ∂μ) = ∫ z, N z * (Y z * B z) ∂μ := by
  rw [s.col s.right,s.col s.middle]
  apply integral_congr_ae
  filter_upwards [s.primitive,s.coord] with t hp hn
  calc
    _ = ∫ a, t * Q (s.sample (a,t)) ∂s.ν :=
      integral_congr_ae (hn.mono fun a ha => by rw [ha])
    _ = ∫ a, t * (Y (s.sample (a,t)) * B (s.sample (a,t))) ∂s.ν := by
      rw [integral_const_mul,integral_const_mul,hp]
    _ = _ := integral_congr_ae (hn.mono fun a ha => by rw [ha])

include s in
theorem joint : Integrable (fun z => Y z*H z - N z*Q z) μ ∧
    (∫ z, Y z*H z - N z*Q z ∂μ) = 0 := by
  refine ⟨s.left.sub s.right,?_⟩
  rw [integral_sub s.left s.right,s.gaussian,s.ou,sub_self]

end Slice
end Critical.Tangent

