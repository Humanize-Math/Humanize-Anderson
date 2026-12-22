import PaperAlignment.VaryEndpointMeterClock
import PaperAlignment.VaryEndpointMeterTest
import PaperAlignment.WaveCancelMeterTensor

/-! One calibration of the identity observables on each physical record. -/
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
  {α u : ℝ} {j : ℕ} (a : MatrixMeter φ W α j)
variable {k : ℕ} {p : Record.Point (scale k) 2}


variable [StandardBorelSpace Ω] [Nonempty Ω] {r : Rules} {ν : Law}

theorem calibrated (h : TunedLimit φ W a.m a.B a.J a.A α u r ν) :
    a.Calibrated ν (u+Shape.correction φ) := by
  obtain ⟨D,δ,hd,h⟩ := a.native_rate h
  have hK : 0 < 4*r.accumulated := mul_pos (by norm_num) r.positive
  obtain ⟨C,_,h₁⟩ := a.kinetic_shift _ hK
  obtain ⟨E,_,h₂⟩ := a.variance_quarter _ hK
  let R := max |D| (max |C| |E|)
  let η := min δ (min (1/20:ℝ) (1/4:ℝ))
  have hr : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  have hη : 0 < η := lt_min hd (by norm_num)
  refine ⟨shiftPrice R+R,η,hη,?_⟩
  filter_upwards [h,h₁,h₂,a.native_tensor,
    clock_window j (D:=D) (t:=u+Shape.correction φ) hd,
    shift_window j (D:=R) (t:=u+Shape.correction φ) hη] with k hk h₁k h₂k hG hw hs
  have hn := scale_pos k
  have hb {X d : ℝ} (hX : |X| ≤ R) (hd' : η ≤ d) :
      X*scale k^(-d) ≤ R*scale k^(-η) :=
    (WaveRow.row_price hd' k).trans (mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hn.le _))
  have hd' := hb (X:=D) (d:=δ) (le_max_left _ _) (min_le_left _ _)
  have hc' := hb (X:=C) (d:=1/20) ((le_max_left _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
  have he' := hb (X:=E) (d:=1/4) ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hz,hg,hν,w,ha,hy,ht⟩ := hk
  have htensor := hG w ha
  have hu := (hw (G:=a.nativeTensor w) (v:=a.nativeVariance w)
    (fun l r => (htensor l r).trans (by norm_num)) hy ht).2
  refine ⟨z,hz,hν,w,hs htensor hy (ht.trans hd') ?_ ?_⟩
  · intro l r
    rw [abs_of_nonneg hr]
    exact (h₁k _ w ha hg l r).trans (div_le_div_of_nonneg_right hc' hn.le)
  · rw [abs_of_nonneg hr]
    exact (h₂k _ w ha hg hu).trans (div_le_div_of_nonneg_right he' (sq_nonneg _))

end Critical.Trajectory.Chart.MatrixMeter
