import PaperAlignment.FiniteBudget

/-! Differentiation and quantitative estimates of every order under the integral. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 620000

variable {Z E F : Type} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {S : Set E} {L : Z → E →L[ℝ] ℝ} {R W : Z → ℝ} {x : E} {k : ℕ} {u : Z → F}

namespace Budget
variable (h : Budget μ S L R W) (hu : Order μ R W k u)
include h hu

omit [CompleteSpace F] in
theorem differential (hx : x ∈ S) :
    HasFDerivAt (laplace μ L u) (laplace μ L (rise L u) x) x := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp h.region x hx
  have hr := h.raised hu
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ)
    (F:=term L u) (F':=term L (rise L u)) hε (.of_forall (h.meas hu))
      (h.finite hu hx) (h.meas hr x) ?_ (h.major.const_mul (loss (k+1))) ?_
  · filter_upwards [h.majorant hr] with z hz y hy
    exact hz _ (he hy)
  refine .of_forall fun z y _ => ?_
  have hd := ((L z).hasFDerivAt.exp.smul_const (u z) (x:=y))
  have heq : (Real.exp (L z y) • L z).smulRight (u z) = term L (rise L u) y z := by
    ext d
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_smul]
    rfl
  rwa [heq] at hd

theorem every_order (n : ℕ) :
    ContDiffOn ℝ n (laplace μ L u) S ∧ ∀ x ∈ S,
    ‖iteratedFDeriv ℝ n (laplace μ L u) x‖ ≤ loss (k+n) * (∫ z, W z*Real.exp (-R z/4) ∂μ) := by
  induction n generalizing F k with
  | zero =>
    refine ⟨contDiffOn_zero.mpr ?_,?_⟩
    · exact fun x hx => (h.differential hu hx).continuousAt.continuousWithinAt
    intro x hx
    rw [norm_iteratedFDeriv_zero,Nat.add_zero,← integral_const_mul]
    exact norm_integral_le_of_norm_le (h.major.const_mul (loss k))
      ((h.majorant hu).mono fun _ hz => hz x hx)
  | succ n ih =>
    have he : EqOn (fderiv ℝ (laplace μ L u)) (laplace μ L (rise L u)) S :=
      fun x hx => (h.differential hu hx).fderiv
    obtain ⟨hc,hn⟩ := ih (h.raised hu)
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen h.region]
      exact ⟨fun x hx => (h.differential hu hx).differentiableAt.differentiableWithinAt,
        by simp,hc.congr he⟩
    intro x hx
    have hh := iteratedFDerivWithin_congr (𝕜:=ℝ) he hx n
    rw [iteratedFDerivWithin_of_isOpen n h.region hx,iteratedFDerivWithin_of_isOpen n h.region hx] at hh
    rw [← norm_iteratedFDeriv_fderiv,hh,show k+n.succ = k+1+n by omega]
    exact hn x hx

theorem smooth : ContDiffOn ℝ ∞ (laplace μ L u) S :=
  contDiffOn_infty.mpr fun n => (h.every_order hu n).1

end Budget
end Critical.TwoLoop.Return.FinitePart
