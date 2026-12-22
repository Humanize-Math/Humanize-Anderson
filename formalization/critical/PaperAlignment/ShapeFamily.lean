import PaperAlignment.ShapeMatch
import PaperAlignment.ShapeDilation
import PaperAlignment.ShapeJoint
import PaperAlignment.RealFiniteClosed
import PaperAlignment.SingleKernel

/-! The same countable instruments work for two arbitrary shapes and two
different white noise spaces. The transfer argument uses no readout or
calibration hypothesis. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open TwoLoop.Return.FinitePart
variable {ν ρ : ℝ → ℝ → Law} {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y} {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

def correction (φ : UnitTorusMollifier) := Trajectory.paperCoefficient φ 0

theorem correction_scaled (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a) :
    correction (scaled φ ha) = correction φ + Real.log a := by
  simp only [correction,Trajectory.paperCoefficient,Function.comp_apply,Trajectory.clockMatrix_zero]
  exact scaled_C φ ha origin_mem

theorem dilation_corrected {a : ℝ} (ha : 0 < a)
    (hν : ∀ u, KernelFamily (scaled φ ha) V u (ν u))
    (hρ : ∀ u, KernelFamily φ W u (ρ u)) :
    corrected ν (correction (scaled φ ha)) = corrected ρ (correction φ) := by
  funext θ
  unfold corrected
  have hh := (hν (θ - correction (scaled φ ha))).windowLimit.change_noise W
  have he := dilation ha hh (hρ _).windowLimit
  rw [correction_scaled,show θ - (correction φ + Real.log a) + Real.log a =
    θ - correction φ by ring] at he
  rwa [correction_scaled]

def read (j k : ℕ) (μ : Law) := ∫ x, Single.massReadout j k x ∂(μ : Measure Fourier)

theorem instruments (hν : ∀ u, KernelFamily φ W u (ν u)) :
    ∀ᶠ j in atTop, ∀ u, Reads (read j) (ν u) :=
  Single.differences (shift := id) hν

theorem compare (hν : ∀ u, KernelFamily φ V u (ν u))
    (hρ : ∀ u, KernelFamily ψ W u (ρ u)) {u v : ℝ}
    (hl : VaryEndpoint.Limit ψ W v (ρ v)) (hc : Comparison φ ψ W u v) :
    ν u = ρ v := by
  obtain ⟨j,hj,hj'⟩ := ((instruments hν).and (instruments hρ)).exists
  exact comparison_equal ((hν u).windowLimit.change_noise W) (hρ v).windowLimit
    (hj u) (hj' v) hl hc

theorem joint_corrected (hν : ∀ u, KernelFamily φ W u (ν u)) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => orderLaw t (corrected ν (correction φ) p.1 p.2)) :=
  (joint_orders hν ht).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)

theorem recover (hν : ∀ u, KernelFamily φ W u (ν u)) {T : ℕ → ℕ → Fourier → ℝ}
    (ht : ∀ j k, Measurable (T j k))
    (hc : ∀ θ m, ∀ᶠ j in atTop, Single.ThetaRate (corrected ν (correction φ) θ m) (T j) θ)
    (hm : ∀ θ m, ∀ᶠ j in atTop, Single.MassRate (corrected ν (correction φ) θ m) j) :
    Single.KernelRecovers (corrected ν (correction φ))
      (Single.decode (corrected ν (correction φ)) T Single.massReadout) :=
  Single.kernel_of_concentration (shift := fun θ => θ-correction φ)
    (fun θ => hν (θ-correction φ)) ht
    (fun j k => (mass_calibration hν (correction φ) j k).measurable) hc hm

end Critical.Shape
