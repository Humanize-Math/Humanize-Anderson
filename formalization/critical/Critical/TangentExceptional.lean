import Critical.TangentWindow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Payment for the complement of the good event. A quadratic moment
at the fixed cutoff suffices even if its bound grows exponentially. -/
noncomputable section
namespace Critical.Tangent.Window
open Filter MeasureTheory Set Topology

set_option maxHeartbeats 590000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : E → Ω → ℝ} {x v : E} (h : Window μ f x v)

theorem tail (t : ℝ)
    (hi : Integrable (fun z => h.major z ^ 2) μ) :
    2*t*h.exceptional ≤ (∫ z, h.major z ^ 2 ∂μ) + μ.real h.goodᶜ * t^2 := by
  have ha := h.finite.integrableOn (s := h.goodᶜ)
  have hh : (∫ z in h.goodᶜ, (2*t)*h.major z ∂μ) ≤
      ∫ z in h.goodᶜ, h.major z^2 + t^2 ∂μ := by
    refine integral_mono (ha.const_mul _) (hi.integrableOn.add (integrable_const _)) ?_
    intro z
    dsimp only
    nlinarith only [sq_nonneg (h.major z-t)]
  rw [integral_const_mul,integral_add hi.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul] at hh
  exact hh.trans (add_le_add (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun _ => sq_nonneg _) hi) le_rfl)

theorem exponential {n K c : ℝ}
    (hi : Integrable (fun z => h.major z ^ 2) μ)
    (hs : (∫ z, h.major z ^ 2 ∂μ) ≤ Real.exp (K*n))
    (hb : μ.real h.goodᶜ ≤ Real.exp (-(K+2*c)*n)) :
    h.exceptional ≤ Real.exp (-c*n) := by
  let t := Real.exp ((K+c)*n)
  have ht : 0 < t := Real.exp_pos _
  have hp := mul_le_mul_of_nonneg_right hb (sq_nonneg t)
  have he : Real.exp (-(K+2*c)*n)*t^2 = Real.exp (K*n) := by
    unfold t
    rw [sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he] at hp
  have hu : t*Real.exp (-c*n) = Real.exp (K*n) := by
    unfold t
    rw [← Real.exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_left _ (mul_pos zero_lt_two ht)
  rw [mul_assoc 2 t (Real.exp (-c*n)),hu]
  exact ((h.tail t hi).trans (add_le_add hs hp)).trans_eq (by ring)

theorem compare {n K c J M : ℝ} (hJ : 0 ≤ J)
    (hi : Integrable (fun z => h.major z ^ 2) μ)
    (hs : (∫ z, h.major z ^ 2 ∂μ) ≤ Real.exp (K*n))
    (hb : μ.real h.goodᶜ ≤ Real.exp (-(K+2*c)*n))
    (Y : Ω → ℝ) (hy : Integrable Y μ) (hn : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hd : ∀ᵐ z ∂μ.restrict h.good, |h.d z + h.motion z| ≤ J*Y z)
    (hm : J*(∫ z, Y z ∂μ) ≤ M*Real.exp (-c*n)) :
    Secant.Direction (fun y => ∫ z, f y z ∂μ) x v ((M+2)*Real.exp (-c*n)) := by
  have hh : h.tangent ≤ J*(∫ z, Y z ∂μ) := by
    have hu : Integrable (fun z => |h.d z + h.motion z|) μ :=
      (h.deriv.add h.move).abs
    refine le_trans (integral_mono_ae hu.integrableOn (hy.const_mul J).integrableOn hd) ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hy hn) hJ
  apply h.direction
  linarith only [hh,hm,h.exponential hi hs hb,Real.exp_pos (-c*n)]

end Critical.Tangent.Window
