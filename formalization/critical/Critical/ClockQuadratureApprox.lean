import Critical.ClockQuadratureInsert
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Summable quadrature and parameter integration with certified error. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set

structure Approx (w : ℝ) (F : Grid 4 → ℝ) (A E : ℝ) : Prop where
  summable : Summable F
  error : |w*(∑' k, F k)-A| ≤ E

namespace Approx

variable {F H : Grid 4 → ℝ} {a w A E B R : ℝ}

theorem mono (hf : Approx w F A E) (he : E ≤ R) : Approx w F A R :=
  ⟨hf.summable,hf.error.trans he⟩

theorem add (hf : Approx w F A E) (hh : Approx w H B R) :
    Approx w (fun k => F k + H k) (A+B) (E+R) := by
  refine ⟨hf.summable.add hh.summable,?_⟩
  rw [hf.summable.tsum_add hh.summable,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hf.error hh.error)

theorem sub (hf : Approx w F A E) (hh : Approx w H B R) :
    Approx w (fun k => F k - H k) (A-B) (E+R) := by
  refine ⟨hf.summable.sub hh.summable,?_⟩
  rw [hf.summable.tsum_sub hh.summable,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hf.error hh.error)

theorem scale (hf : Approx w F A E) (c : ℝ) :
    Approx w (fun k => c*F k) (c*A) (|c| * E) := by
  refine ⟨hf.summable.mul_left c,?_⟩
  rw [tsum_mul_left,mul_left_comm,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hf.error (abs_nonneg _)

theorem integral {f : Grid 4 → ℝ → ℝ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (hc : ∀ k, Continuous (f k)) (hg : ContinuousOn g (Icc 0 a))
    (hH : Summable H) (h : ∀ k, ∀ x ∈ Icc 0 a, |f k x| ≤ H k)
    (hf : ∀ x ∈ Icc 0 a, Approx w (fun k => f k x) (g x) E) :
    Approx w (fun k => ∫ x in (0:ℝ)..a, f k x) (∫ x in (0:ℝ)..a, g x) (E*a) := by
  have hp (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) a) : x ∈ Icc 0 a := by
    rw [Set.uIoc_of_le ha] at hx
    exact ⟨hx.1.le,hx.2⟩
  have h₀ : HasSum (fun k => ∫ x in (0:ℝ)..a, f k x)
      (∫ x in (0:ℝ)..a, ∑' k, f k x) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => H k)
      (fun k => (hc k).aestronglyMeasurable)
      (fun k => .of_forall fun x hx => by rw [Real.norm_eq_abs]; exact h k x (hp x hx))
      (.of_forall fun _ _ => hH) intervalIntegrable_const
      (.of_forall fun x hx => (hf x (hp x hx)).summable.hasSum)
  have hc' : ContinuousOn (fun x => ∑' k, f k x) (Icc 0 a) :=
    continuousOn_tsum (fun k => (hc k).continuousOn) hH fun k x hx => by
      rw [Real.norm_eq_abs]; exact h k x hx
  have hi := (continuousOn_const (c := w)).mul hc'
  rw [← Set.uIcc_of_le ha] at hi hg
  refine ⟨h₀.summable,?_⟩
  rw [h₀.tsum_eq,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi.intervalIntegrable hg.intervalIntegrable,
    ← Real.norm_eq_abs]
  have hb : ∀ x ∈ Set.uIoc (0:ℝ) a, ‖w * (∑' k, f k x) - g x‖ ≤ E :=
    fun x hx => by rw [Real.norm_eq_abs]; exact (hf x (hp x hx)).error
  simpa only [sub_zero,abs_of_nonneg ha] using intervalIntegral.norm_integral_le_of_norm_le_const hb

end Approx

end Critical.TwoLoop.Quadrature

