import PaperAlignment.WaveCalibration
import PaperAlignment.WaveShiftWindow

/-! The two readings use the same physical sample at the same mesh
section. The first is made in the recorded matrix and the second at I. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield

open Waves

open Method

namespace WaveRow
open Reset Reset.Comparison
variable {j : ℕ} (a : WaveRow φ W j u)

open ProbabilityTheory TwoLoop.Physical

variable {k : ℕ} {p : Record.Point (scale k) a.q.L}

def nativeField (w : a.Point k p) :=
  courseField (Tilt.course W φ a.m p w.r w.h p.c) w.w.k (-w.w.s)

def nativeVariance (w : a.Point k p) :=
  ProbabilityTheory.variance (Alarm.Kernel.constant (a.nativeField w)) (supply P)

def nativeTensor (w : a.Point k p) :=
  p.G + TwoLoop.Physical.matrix
    (fun l => ∫ ω, TwoLoop.Physical.obs l (a.nativeField w ω) ∂supply P)

def Paired (w : a.Point k p) (t D δ : ℝ) : Prop :=
  let v := a.nativeVariance w
  let G := a.nativeTensor w
  let y := centerClock G v
  let d := |D| * scale k^(-δ)
  Modes.matrixCube G (1/64) ∧ 1 ≤ y ∧
    |Waves.clock y - 2*Single.beta j*scale k - t| ≤ D*scale k^(-δ) ∧
    (∀ i l, |w.v.fixedTensor (Shield.law P) i l - G i l| ≤ d/scale k) ∧
    |w.v.fixedVariance (Shield.law P) - v| ≤ d/(scale k)^2

def Shifted (t : ℝ) : Prop :=
  ∀ (i : ℕ → Cutoff) (b : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto b atTop (𝓝 x) →
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ w : a.Point k (a.q.Mark (i n) (b n) k), a.Paired w t D δ

theorem calibrated_of_shifted {t : ℝ} (h : a.Shifted t) : a.Calibrated t := by
  intro i b x hi hx
  obtain ⟨D,δ,hd,h⟩ := h i b x hi hx
  refine ⟨shiftPrice D+D,δ,hd,?_⟩
  filter_upwards [h,shift_window j (D:=D) (t:=t) hd] with k hk hr
  filter_upwards [hk] with n hn
  obtain ⟨w,hG,hy,hc,hg,hv⟩ := hn
  exact ⟨w,hr hG hy hc hg hv⟩

end WaveRow
end Trajectory.Chart
end Critical
