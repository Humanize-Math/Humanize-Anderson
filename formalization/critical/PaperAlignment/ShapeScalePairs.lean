import PaperAlignment.ShapeSeparation

/-! No matrix or matching premise. Dilations share a single calibration.
At the same uncorrected coupling nontrivial changes of scale separate
the laws even if the two mass parameters are allowed to vary. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

open Single Trajectory.Chart
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

open TwoLoop.Return.FinitePart

theorem raw_concentration (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u m : ℝ) :
    Waves.Accurate (laws φ W u m) (u + correction φ) := by
  simpa only [criticalLaw,corrected,add_sub_cancel_right] using
    concentration φ W (u + correction φ) m

theorem necessary_correction {u v m n : ℝ} :
    (laws φ W u m = laws ψ V v n → u+correction φ = v+correction ψ) ∧
    (u+correction φ ≠ v+correction ψ →
      ((laws φ W u m : Measure Fourier) ⟂ₘ (laws ψ V v n : Measure Fourier)) ∧
      ∀ t : ℝ, 0 < t →
        (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
        (orderLaw t (laws ψ V v n) : Measure Fourier)) := by
  refine ⟨Waves.coupling_unique (raw_concentration φ W u m) (raw_concentration ψ V v n),?_⟩
  intro h
  simpa only [criticalLaw,corrected,add_sub_cancel_right] using
    (corrected_separation (φ := φ) (ψ := ψ) (W := W) (V := V) h m n)

theorem scale_separates {a : ℝ} (ha : 0 < a) (hne : a ≠ 1) (u m n : ℝ) :
    ((laws (scaled φ ha) W u m : Measure Fourier) ⟂ₘ (laws φ V u n : Measure Fourier)) ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (laws (scaled φ ha) W u m) : Measure Fourier) ⟂ₘ
      (orderLaw t (laws φ V u n) : Measure Fourier) := by
  apply necessary_correction.2
  rw [correction_scaled]
  intro he
  have hz : Real.log a = 0 := by linarith only [he]
  exact hne (by rw [←Real.exp_log ha,hz,Real.exp_zero])

theorem scale_decoder {a : ℝ} (ha : 0 < a) :
    KernelRecovers (criticalLaw (scaled φ ha) V) (decoder φ W) := by
  rw [dilate φ W V ha]
  exact recover_fixed φ W

theorem scale_pairs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ m θ' m' : ℝ) :
    (criticalLaw (scaled φ ha) W θ m = criticalLaw (scaled φ hb) V θ' m' ↔ θ = θ' ∧ m = m') ∧
    ((θ,m) ≠ (θ',m') →
      (criticalLaw (scaled φ ha) W θ m : Measure Fourier) ⟂ₘ (criticalLaw (scaled φ hb) V θ' m' : Measure Fourier)) ∧
    ∀ t : ℝ, 0 < t →
      (orderLaw t (criticalLaw (scaled φ ha) W θ m) = orderLaw t (criticalLaw (scaled φ hb) V θ' m') ↔
        θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw (scaled φ ha) W θ m) : Measure Fourier) ⟂ₘ
        (orderLaw t (criticalLaw (scaled φ hb) V θ' m') : Measure Fourier)) := by
  rw [dilate φ W W ha,dilate φ W V hb]
  exact fixed_joint θ m θ' m'

end Critical.Shape
