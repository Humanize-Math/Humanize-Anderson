import Critical.FastGainBound
import Critical.FastWaveVariance
import Critical.TransitArcLowRate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N A B E m : ℝ} {V W : Grid 4 → Ω → ℝ} {X Y : Ω → ℝ}

theorem variance_perturbation (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ha : 0 < A) (hb : 0 < B) (hV : variance Y μ ≤ A^2)
    (h : (∫ z, (X z - Y z - m)^2 ∂μ) ≤ B^2) :
    |variance X μ - variance Y μ| ≤ 2*A*B + B^2 := by
  have hd : variance (X-Y) μ ≤ B^2 :=
    (variance_from_square (hx.sub hy) m).trans h
  have he (z) : X z = Y z+(X-Y) z := (add_sub_cancel _ _).symm
  have hc := cov_product hy (hx.sub hy) ha hb
    ((cov_self hy).trans_le hV) ((cov_self (hx.sub hy)).trans_le hd)
  rw [← cov_self hx,← cov_self hy,gain_eq hy (hx.sub hy) he,add_sub_cancel_left,gain,
    cov_self (hx.sub hy)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  rw [abs_of_nonneg (variance_nonneg _ _)]
  exact hd

theorem cosine_centered {f : Grid 4 → ℝ} {i j : Fin 4} (he : 0 ≤ E)
    (h : |f 0 - m| ≤ E/4)
    (h₁ : |f (direction i j) - m| ≤ E/4)
    (h₂ : |f (-direction i j) - m| ≤ E/4) :
    |cosine f i j| ≤ E/2 := by
  have hu := zero_lt_one.trans_le unit_range.1
  rw [cosine,abs_div,abs_of_pos hu,div_le_iff₀ hu]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ E/2) unit_range.1)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,abs_le.mp h₁,abs_le.mp h₂]

/-- A common additive shift of all modes drops out. The scalar mode
needs the centered second moment, the remaining modes only their means. -/
theorem LowChange.of_pair (hn : 0 < N) (ha : 0 < A) (hb : 0 < B)
    (hv : MemLp (V 0) 2 μ) (hw : MemLp (W 0) 2 μ)
    (hW : ProbabilityTheory.variance (W 0) μ ≤ A^2)
    (h₀ : (∫ z, (V 0 z - W 0 z - m)^2 ∂μ) ≤ B^2)
    (he : N*(2*A*B+B^2) ≤ E)
    (h : |mean μ V 0 - mean μ W 0 - m| ≤ E/4)
    (h₁ : ∀ i j, |mean μ V (direction i j) - mean μ W (direction i j) - m| ≤ E/4)
    (h₂ : ∀ i j, |mean μ V (-direction i j) - mean μ W (-direction i j) - m| ≤ E/4) :
    LowChange μ N V W E := by
  refine ⟨(mul_le_mul_of_nonneg_left (variance_perturbation hv hw ha hb hW h₀) hn.le).trans he,?_⟩
  intro i j
  exact cosine_centered ((by positivity : 0 ≤ N*(2*A*B+B^2)).trans he) h (h₁ i j) (h₂ i j)

end Critical.LinearFlow.Meter
