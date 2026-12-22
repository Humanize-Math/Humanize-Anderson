import PaperAlignment.WaveCancelMeterVariance
import PaperAlignment.WaveAnchorRecord

/-! The kinetic comparison on the same variable-matrix records. -/
noncomputable section
namespace Critical.Trajectory.Chart.MatrixMeter
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Waves
open Reset Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α : ℝ} {j : ℕ} (a : MatrixMeter φ W α j)

theorem kinetic_shift [StandardBorelSpace Ω] [Nonempty Ω] (K : ℝ) (_hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ p : Record.Point (scale k) 2,
      ∀ w : a.Point k p, a.Active w → Modes.matrixCube p.G (K/scale k) →
      ∀ i l, |w.v.fixedTensor (Shield.law P) i l - a.nativeTensor w i l| ≤
        D*scale k^(-(1/20:ℝ))/scale k := by
  obtain ⟨J,_,hJ⟩ := a.interior_entries
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hJ,scale_tendsto.eventually
    (recorded_kinetic W φ a.m 2 a.B K J)] with k he hk
  intro p w hw hn l r
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  have hf : y.field = a.nativeField w := a.interior_field w
  have he' := he w hw 2 (by decide)
  rw [←hf] at he'
  have hg : diagonalMean P y =
      (fun z => ∫ ω, TwoLoop.Physical.obs z (a.nativeField w ω) ∂supply P) := by
    unfold diagonalMean
    rw [hf]
  have h := hk p w.r w.h w.ht w.hp w.hd w.w w.hw hn he' w.v w.hv l r
  change |w.v.fixedTensor (Shield.law P) l r -
    (p.G + TwoLoop.Physical.matrix (diagonalMean P y)) l r| ≤ _ at h
  rw [hg] at h
  exact h

end Critical.Trajectory.Chart.MatrixMeter
end