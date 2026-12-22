import Critical.ConvexField
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local uniformity of a parameter direction, as needed for gluing by
a partition of unity. Only the good samples have to agree with their
classical differential. The admissible Gaussian motion has mean zero
on the full sample space. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 650000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]

def quotient (f : E → Ω → ℝ) (v : E) (d : Ω → ℝ) (p : E × ℝ) (z : Ω) : ℝ :=
  if p.2 = 0 then d z else (f (p.1+p.2 • v) z - f p.1 z) / p.2

structure Window (μ : Measure Ω) (f : E → Ω → ℝ) (x v : E) where
  good : Set Ω
  meas : MeasurableSet good
  d : Ω → ℝ
  motion : Ω → ℝ
  major : Ω → ℝ
  int : ∀ y, Integrable (f y) μ
  deriv : Integrable d μ
  move : Integrable motion μ
  zero : (∫ z, motion z ∂μ) = 0
  finite : Integrable major μ
  classical_limit : ∀ᵐ z ∂μ.restrict good,
    Tendsto (fun p => quotient f v d p z) (𝓝 (x,(0:ℝ))) (𝓝 (d z))
  uniform : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ᵐ z ∂μ,
    |quotient f v d p z + motion z| ≤ major z

namespace Window
variable {μ : Measure Ω} {f : E → Ω → ℝ} {x v : E} (h : Window μ f x v)

def value (p : E × ℝ) (z : Ω) := quotient f v h.d p z + h.motion z

theorem integrable (p : E × ℝ) : Integrable (h.value p) μ := by
  refine Integrable.add (f := quotient f v h.d p) ?_ h.move
  change Integrable (fun z => quotient f v h.d p z) μ
  by_cases hp : p.2 = 0
  · simpa only [quotient,hp,if_true] using h.deriv
  · simpa only [quotient,hp,if_false,Pi.sub_apply] using
      ((h.int (p.1+p.2 • v)).sub (h.int p.1)).div_const p.2

theorem difference (p : E × ℝ) (hp : p.2 ≠ 0) :
    (∫ z, h.value p z ∂μ) =
      ((∫ z, f (p.1+p.2 • v) z ∂μ) - (∫ z, f p.1 z ∂μ))/p.2 := by
  simp only [value,quotient,hp,if_false]
  have hs : Integrable (fun z => (f (p.1+p.2 • v) z - f p.1 z) / p.2) μ :=
    ((h.int _).sub (h.int _)).div_const _
  rw [integral_add hs h.move,h.zero,add_zero,integral_div,integral_sub (h.int _) (h.int _)]

def tangent := ∫ z in h.good, |h.d z + h.motion z| ∂μ
def exceptional := ∫ z in h.goodᶜ, h.major z ∂μ

theorem good_limit :
    Tendsto (fun p => ∫ z in h.good, |h.value p z| ∂μ) (𝓝 (x,(0:ℝ))) (𝓝 h.tangent) := by
  refine tendsto_integral_filter_of_dominated_convergence h.major ?_ ?_
    h.finite.integrableOn ?_
  · exact .of_forall fun p => ((h.integrable p).abs.integrableOn).aestronglyMeasurable
  · filter_upwards [h.uniform] with p hp
    filter_upwards [ae_restrict_of_ae hp] with z hz
    rw [Real.norm_eq_abs,abs_abs]
    exact hz
  · filter_upwards [h.classical_limit] with z hz
    exact (hz.add_const (h.motion z)).abs

theorem direction {B : ℝ} (hb : h.tangent + h.exceptional < B) :
    Secant.Direction (fun y => ∫ z, f y z ∂μ) x v B := by
  have he := h.good_limit.eventually (gt_mem_nhds (lt_sub_iff_add_lt.mpr hb))
  filter_upwards [he,h.uniform] with p hp hu
  by_cases hn : p.2 = 0
  · simp [hn]
  have hm := integral_mono_ae ((h.integrable p).abs.integrableOn (s := h.goodᶜ))
    h.finite.integrableOn (ae_restrict_of_ae hu)
  have hc : |∫ z, h.value p z ∂μ| ≤ B := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_add_compl h.meas (h.integrable p).abs]
    exact (add_le_add (le_of_lt hp) hm).trans_eq (sub_add_cancel _ _)
  rw [h.difference p hn,abs_div] at hc
  exact (div_le_iff₀ (abs_pos.mpr hn)).mp hc

end Window
end Critical.Tangent
