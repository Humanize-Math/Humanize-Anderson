import Critical.ShortAnchorMasses
import Critical.AlarmForceFactor
import Critical.AlarmEndWindow

/-! The two real centered endpoint integrands coincide with the
ordered third and fourth cumulants. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


namespace Ordered
open Alarm.Mass

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  (r : Density μ endpointLaw)

def sample (p : Ends) (u : X) := (r.w u p : ℂ)

structure Centered : Prop where
  bounded : ∃ K : ℝ, ∀ p : Ends, CBound (sample r p) K
  zero : ∀ p : Ends, (∫ u, sample r p u ∂μ) = 0

variable {r}

omit [IsProbabilityMeasure μ] in
theorem Centered.two (h : Centered r) (p q : Ends) :
    uvOrderedCumulant μ ![sample r p,sample r q] = (r.moment₂ (p,q) : ℂ) := by
  rw [uvOrderedCumulant_two]
  change _ - (∫ u, sample r p u ∂μ)*_ = _
  rw [h.zero,zero_mul,sub_zero]
  change (∫ u, sample r p u * sample r q u ∂μ) = _
  simp only [sample,← Complex.ofReal_mul,integral_complex_ofReal]
  rfl

theorem Centered.three (h : Centered r) (p q v : Ends) :
    uvOrderedCumulant μ ![sample r p,sample r q,sample r v] =
      (r.moment₃ ((p,q),v) : ℂ) := by
  obtain ⟨K,hK⟩ := h.bounded
  have he := Force.split_two μ (hK p) (hK q) (hK v)
  rw [h.zero,h.zero,zero_mul,mul_zero,add_zero,add_zero] at he
  rw [← he,Force.covariance,h.zero,mul_zero,sub_zero]
  simp only [sample,Pi.mul_apply,← Complex.ofReal_mul,integral_complex_ofReal]
  rfl

theorem Centered.four (h : Centered r) (p q u v : Ends) :
    uvOrderedCumulant μ ![sample r p,sample r q,sample r u,sample r v] =
      (r.connected ((p,q),(u,v)) : ℂ) := by
  obtain ⟨K,hK⟩ := h.bounded
  have he := Force.split_four (hK p) (hK q) (hK u) (hK v) (h.zero _) (h.zero _)
  rw [h.zero,h.zero,zero_mul,mul_zero,add_zero,add_zero,h.two,h.two,h.two,h.two] at he
  have ha (p q : Ends) : (∫ z, (sample r p*sample r q) z ∂μ) =
      (r.moment₂ (p,q):ℂ) := by
    simp only [sample,Pi.mul_apply,← Complex.ofReal_mul,integral_complex_ofReal]
    rfl
  have hb : (∫ z, (sample r p*sample r q) z * (sample r u*sample r v) z ∂μ) =
      (r.moment₄ ((p,q),(u,v)):ℂ) := by
    simp only [sample,Pi.mul_apply,← Complex.ofReal_mul,integral_complex_ofReal]
    rfl
  rw [Force.covariance,ha,ha,hb] at he
  simp only [Density.connected,Density.direct,Density.exchanged,slotProd,
    Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination -he

omit [IsProbabilityMeasure μ] in
private theorem centered_of {K : ℝ} (hK : 0 ≤ K) (hb : ∀ u p, ‖r.w u p‖ ≤ K)
    (hz : ∀ p, (∫ u, r.w u p ∂μ) = 0) : Centered r := by
  refine ⟨⟨K,fun p => ⟨?_,hK,?_⟩⟩,?_⟩
  · have hm : Measurable (fun u => r.w u p) :=
      r.measurable.comp (measurable_id.prodMk (measurable_const (a := p)))
    exact Complex.continuous_ofReal.measurable.comp hm
  · intro u
    rw [sample,Complex.norm_real]
    exact hb u p
  · intro p
    simp only [sample,integral_complex_ofReal,hz,Complex.ofReal_zero]

theorem centered : Centered (r₀) := by
  obtain ⟨C,hC,hb⟩ := centeredField_bound hw (μ₀) (d₀) (y.V_bound hw h₁ z)
  exact centered_of (r := r₀) hC hb (physicalDensity_center hw (μ₀) (d₀) (y.V_bound hw h₁ z))

end Ordered
end Critical.ShortTest.ShortAt
