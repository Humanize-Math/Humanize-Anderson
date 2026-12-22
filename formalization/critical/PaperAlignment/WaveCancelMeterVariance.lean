import PaperAlignment.WaveCancelRow
import PaperAlignment.VaryEndpointMeterPoint

/-! No endpoint chart is needed for the variance comparison. The same
constants work for every admissible active section at a dyadic scale. -/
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

theorem variance_quarter [StandardBorelSpace Ω] [Nonempty Ω] (K : ℝ) (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ p : Record.Point (scale k) 2,
      ∀ w : a.Point k p, a.Active w → Modes.matrixCube p.G (K/scale k) →
      a.nativeVariance w ≤ (4*Real.pi^2/Single.beta j)/scale k →
      |w.v.fixedVariance (Shield.law P) - a.nativeVariance w| ≤
        D*scale k^(-(1/4:ℝ))/(scale k)^2 := by
  obtain ⟨C,_,he⟩ := a.interior_entries
  have hb : 0 < Single.beta j := by rw [←a.hβ]; exact a.s.beta
  obtain ⟨D,hD,hr⟩ := cancel_record W φ a.m 2 a.B
    (cancel_record_fall W φ a.m 2 a.B a.g.profiles) hK
    (by positivity : 0 < 4*Real.pi^2/Single.beta j) C
  refine ⟨D,hD,?_⟩
  filter_upwards [he,scale_tendsto.eventually hr] with k he' hr'
  intro p w ha hn hv
  have hentry := he' w ha
  have hf' := a.interior_field w
  rw [←hf'] at hentry
  have hh := hr' p w.r w.h w.ht w.hp w.hd w.w w.v w.hv hn hentry
  rw [hf'] at hh
  exact hh hv

end Critical.Trajectory.Chart.MatrixMeter
end