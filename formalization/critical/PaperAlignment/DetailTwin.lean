import PaperAlignment.TwinObserve
import PaperAlignment.WaveAnchorDirections
import PaperAlignment.WaveRowShift

/-! The finite two-copy inequality and symmetry are independent of
the asymptotic comparison in Proposition 1.15. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Readout Waves
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Twin
theorem two_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    0 ≤ two P X ∧ two P X ≤ 1/2 := by
  have hn (t : ℝ) : 0 ≤ row P X t :=
    integral_nonneg (fun _ => le_min (sq_nonneg _) zero_le_one)
  have hl := row_test hX
  have hu : (∫ x, row P X (X x) ∂P) ≤ 1 := by
    refine le_trans (integral_mono (hl.integrable hX) (integrable_const (1:ℝ))
      (fun x => (le_abs_self _).trans (hl.1 (X x)))) ?_
    simp
  unfold two
  exact ⟨mul_nonneg (by norm_num) (integral_nonneg (fun x => hn (X x))),
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (mul_one _)⟩

theorem clipped_bounds (μ : Law) (j k : ℕ) :
    0 ≤ clippedVariance μ j k ∧ clippedVariance μ j k ≤ 1/2 :=
  two_bounds (P := (μ : Measure Fourier)) (diag_continuous j k 0).measurable.aemeasurable

end Twin

namespace Trajectory.Chart.WaveRow
open Shield.Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {j : ℕ} (a : WaveRow φ W j u)
  {k : ℕ} {p : Record.Point (scale k) a.q.L}

theorem native_symmetry (w : a.Point k p) (i l : Fin 4) :
    a.nativeTensor w i l = a.nativeTensor w l i := by
  unfold nativeTensor
  rw [← native_reconstruct p.symm]
  exact reconstruct_symmetric _ i l

end Trajectory.Chart.WaveRow
end Critical
