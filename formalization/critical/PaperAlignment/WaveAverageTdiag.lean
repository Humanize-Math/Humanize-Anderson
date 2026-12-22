import PaperAlignment.WaveAverageTmatrix
import PaperAlignment.WavePriceEntry
import PaperAlignment.SingleInterpolation

/-! Reconstruction with the measured diagonal. Each of the two measured
slots pays its own absolute error, and the centered gap is paid once. -/
noncomputable section
namespace Critical.Shield.Reset.Reference
open PAM4D FixedMass MeasureTheory Waves Readout Trajectory.FirstContact
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact (Space Ω) β}
  (v : Reference y) (Q : ProbabilityMeasure (Space Ω)) {j k : ℕ}
  {K : Space Ω → Fourier} {ρ : Law} {D E : ℝ}

local notation "μ₀" => (Q : Measure (Space Ω))

theorem fixed_diagonal_error {p : Grid 4} (hp : p ∈ directions)
    (hK : Measurable K) (hρ : (μ₀).map K = (ρ : Measure Fourier))
    (hD : ∀ l ∈ ({0,p} : Finset (Grid 4)),
      Absolute.err μ₀ (diag j k l ∘ K) (v.measureAt 1 l) ≤ D)
    (hE : (∫ ω, |v.diagGap p ω - ∫ x, v.diagGap p x ∂μ₀| ∂μ₀) ≤ E) :
    (∫ x, diagonalError j k (v.fixedTensor Q) p x ∂(ρ : Measure Fourier)) ≤ 2*D+E := by
  let f (l : Grid 4) := diag j k l ∘ K
  have hf (l : Grid 4) : Integrable (f l) μ₀ := by
    refine (integrable_const (diagPrice j k l)).mono'
      (((diag_continuous j k l).measurable.comp hK).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (diag_priced j k l).bound (K x)
  have hg (l : Grid 4) : Integrable (v.measureAt 1 l) μ₀ := v.measure_integrable Q l
  have he (l : Grid 4) := ((hf l).sub (hg l)).abs
  have hx : Integrable (v.diagGap p) μ₀ := (hg 0).sub' (hg p)
  have ht : Absolute.err μ₀ (f 0 - f p) (v.diagGap p) ≤ 2*D := by
    rw [two_mul]
    refine le_trans (integral_mono (((hf 0).sub (hf p)).sub hx).abs
      ((he 0).add (he p)) (fun ω => ?_)) ?_
    · change |f 0 ω - f p ω - (v.measureAt 1 0 ω - v.measureAt 1 p ω)| ≤ _
      rw [sub_sub_sub_comm]
      exact abs_sub _ _
    rw [integral_add' (he 0) (he p)]
    exact add_le_add (hD 0 (by simp)) (hD p (by simp))
  have hc : Continuous (diagonalError j k (v.fixedTensor Q) p) :=
    (((diag_continuous j k 0).sub (diag_continuous j k p)).sub continuous_const).abs
  rw [← hρ,integral_map hK.aemeasurable hc.aestronglyMeasurable]
  simp only [diagonalError,v.fixed_coord Q hp]
  exact Absolute.triangle ((hf 0).sub (hf p)) hx
    (integrable_const (∫ x, v.diagGap p x ∂μ₀)) ht hE

end Critical.Shield.Reset.Reference
end