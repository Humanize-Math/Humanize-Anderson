import PaperAlignment.WaveMean
import PaperAlignment.BoundedTests

/-! A finite criterion. Before passage to the limit the field Z and
the reconstructed kernel K need only be coupled on the same space.
The kernel law itself need not have moments. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

attribute [local instance] Critical.fourier_separable
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {j k : ℕ} {K : Ω → Fourier} {μ : Law}
  {b q L t A E D F C : ℝ} {Z : WaveIndex (2^k) → Ω → ℝ}

def measured (j k : ℕ) (K : Ω → Fourier) (p : WaveIndex (2^k)) :=
  offDiag j k (momentum p) ∘ K

def cost (A E D F : ℝ) := 2*F + D + Real.sqrt (2*A^2+E)

theorem measured_error (hK : Measurable K) (hμ : P.map K = (μ : Measure Fourier))
    (h : ScaledMoments P Z b A E D)
    (hi : ∀ p, Integrable (measured j k K p) P)
    (hf : ∀ p, (∫ x, |measured j k K p x - Z p x| ∂P) ≤ F/(scale k)^5)
    (hl : 1/(scale k)^2 ≤ b) (hu : b ≤ 1) :
    (∫ x, |variance j k x-b| ∂(μ : Measure Fourier)) ≤ cost A E D F / (scale k)^3 := by
  rw [← hμ, integral_map hK.aemeasurable
    ((variance_continuous j k).sub continuous_const).abs.aestronglyMeasurable]
  have hs : ((2^k:ℕ):ℝ) = scale k := by simp [scale]
  have hh := h.varianceone (by positivity) hi (by rw [hs]; exact hf)
    (by rw [hs]; exact hl) hu
  rw [hs] at hh
  exact hh

def loss (j k : ℕ) (t : ℝ) (x : Fourier) := min 1 |theta j k x-t|

theorem loss_bound (j k : ℕ) (t : ℝ) (x : Fourier) : |loss j k t x| ≤ 1 := by
  rw [loss,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
  exact min_le_left _ _

theorem loss_cont (j k : ℕ) (t : ℝ) : Continuous (loss j k t) :=
  continuous_const.min ((theta_continuous _ _).sub continuous_const).abs

theorem comparison (μ ρ : Law) (hc : 1 ≤ C)
    (hl : ∀ x y, |loss j k t x-loss j k t y| ≤ C * dist x y) :
    Single.clipped μ (theta j k) t ≤ Single.clipped ρ (theta j k) t +
      C * Paper.BL.ld μ ρ := by
  have hc' := zero_lt_one.trans_le hc
  have ht : Paper.BL.Test (fun x => loss j k t x / C) := by
    constructor
    · intro x
      rw [abs_div,abs_of_pos hc',div_le_iff₀ hc',one_mul]
      exact (loss_bound _ _ _ _).trans hc
    · intro x y
      rw [← sub_div,abs_div,abs_of_pos hc',div_le_iff₀ hc',mul_comm]
      exact hl x y
  have hh := Paper.BL.test_le μ ρ ht
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hc',
    div_le_iff₀ hc',mul_comm] at hh
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hh)

theorem loss_weak {ρ : ℕ → Law} (hw : Tendsto ρ atTop (𝓝 μ)) (j k : ℕ) (t : ℝ) :
    Tendsto (fun n => Single.clipped (ρ n) (theta j k) t) atTop
      (𝓝 (Single.clipped μ (theta j k) t)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (loss j k t) (loss_cont j k t) 1
    (fun x => (Real.norm_eq_abs _).trans_le (loss_bound _ _ _ x))
  exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto _).comp hw

end Critical.Waves
