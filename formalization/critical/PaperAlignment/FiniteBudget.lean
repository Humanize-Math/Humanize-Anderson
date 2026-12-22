import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! A single integrable exponential dominates each order of the Laplace integral.
The bound is recorded in operator norm for use on the full kinetic cube. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 620000

variable {Z E F : Type} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {L : Z → E →L[ℝ] ℝ} {R W : Z → ℝ} {x : E} {k : ℕ} {u : Z → F}

def loss (k : ℕ) : ℝ := 16^k * k.factorial

theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by unfold loss; positivity

theorem weighted_exp {t y : ℝ} (ht : 0 ≤ t) (hy : y ≤ -t/2) (k : ℕ) :
    Real.exp y * (4*t)^k ≤ loss k * Real.exp (-t/4) := by
  have hp := Real.pow_div_factorial_le_exp (t/4) (show 0 ≤ t/4 by positivity) k
  rw [div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))] at hp
  rw [show 4*t = 16*(t/4) by ring,mul_pow,loss]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (16:ℝ)^k))
    (Real.exp_pos _).le).trans ?_
  calc
    _ = 16^k*(k.factorial:ℝ) * (Real.exp y * Real.exp (t/4)) := by ring
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

structure Budget (μ : Measure Z) (S : Set E) (L : Z → E →L[ℝ] ℝ) (R W : Z → ℝ) : Prop where
  region : IsOpen S
  linear : AEStronglyMeasurable L μ
  major : Integrable (fun z => W z * Real.exp (-R z/4)) μ
  positive : ∀ᵐ z ∂μ, 0 ≤ R z ∧ 0 ≤ W z
  op : ∀ᵐ z ∂μ, ‖L z‖ ≤ 4*R z
  solid : ∀ᵐ z ∂μ, ∀ x ∈ S, L z x ≤ -R z/2

structure Order (μ : Measure Z) (R W : Z → ℝ) (k : ℕ) (u : Z → F) : Prop where
  measurable : AEStronglyMeasurable u μ
  bound : ∀ᵐ z ∂μ, ‖u z‖ ≤ W z * (4*R z)^k

def rise (L : Z → E →L[ℝ] ℝ) (u : Z → F) (z : Z) := (L z).smulRight (u z)
def term (L : Z → E →L[ℝ] ℝ) (u : Z → F) (x : E) (z : Z) := Real.exp (L z x) • u z
def laplace (μ : Measure Z) (L : Z → E →L[ℝ] ℝ) (u : Z → F) (x : E) :=
  ∫ z, term L u x z ∂μ

namespace Budget
variable (h : Budget μ S L R W) (hu : Order μ R W k u)
include h hu

theorem raised : Order μ R W (k+1) (rise L u) := by
  constructor
  · exact (ContinuousLinearMap.smulRightL ℝ E F).continuous₂.comp_aestronglyMeasurable₂
      h.linear hu.measurable
  filter_upwards [h.op,h.positive,hu.bound] with z hz hp hh
  rw [rise,ContinuousLinearMap.norm_smulRight_apply]
  refine (mul_le_mul hz hh (norm_nonneg _) ((norm_nonneg _).trans hz)).trans_eq ?_
  rw [pow_succ];ring

theorem meas (x : E) : AEStronglyMeasurable (term L u x) μ :=
  (Real.continuous_exp.comp_aestronglyMeasurable
    ((show Continuous (fun f : E →L[ℝ] ℝ => f x) by fun_prop).comp_aestronglyMeasurable h.linear)).smul hu.measurable

theorem majorant : ∀ᵐ z ∂μ, ∀ x ∈ S,
    ‖term L u x z‖ ≤ loss k * (W z * Real.exp (-R z/4)) := by
  filter_upwards [h.solid,h.positive,hu.bound] with z hs hp hb x hx
  rw [term,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (weighted_exp hp.1 (hs x hx) k) hp.2).trans_eq (by ring)

theorem finite (hx : x ∈ S) : Integrable (term L u x) μ :=
  (h.major.const_mul (loss k)).mono' (h.meas hu x) (h.majorant hu |>.mono fun _ hz => hz x hx)

end Budget
end Critical.TwoLoop.Return.FinitePart
