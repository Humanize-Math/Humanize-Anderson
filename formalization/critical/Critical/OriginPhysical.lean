import Critical.OriginWindow
import Critical.PivotPoint

/-! The leading scalar slopes at a physical center. The determinant
coefficient is computed from its actual kinetic matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Return

namespace Gauge

theorem leading_det {x : State} (h : 0 < leading x) :
    leading x * Real.sqrt (G x).det = d₀ := by
  have hn := inv_pos.mp h
  have ht := pos_of_mul_pos_right hn (by positivity)
  rw [leading,d₀]
  field_simp
  ring

def initialTerms (φ : UnitTorusMollifier) (w : Input) (N A θ : ℝ) :=
  contractions φ (G w.2.1) (Real.exp (-(-w.1))) (stretch N A θ (-w.1)) w.2.1.1

theorem Plate.origin (h : w ∈ Plate β J A) (hv : Tangent.Origin.Window φ J C N)
    (hu : β ≤ 1/100000000) (p : Fit N A θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) :
    let ℓ := stretch N A θ (-w.1)
    Small (root N) w.2.1.2.1 ℓ ∧
      (initialTerms φ w N A θ).Bounds C (root N) w.2.1.2.1 ℓ (leading w.2.1) := by
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hh⟩ := Plate.limits h (hn.le.trans p.low)
  have he := p.low.trans hl
  have hd := leading_le h.2.2 (by linarith only [hu]) (hn.trans_le he)
  have hG : matrixCube (G w.2.1) (2/Real.sqrt N) := by
    apply Trajectory.Body.cube
    exact h.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt he)).trans (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  exact hv p hl hh hg hq h.2.2.bound.le hG hG hd.1
    ((le_abs_self _).trans hd.2) (leading_det hd.1)

theorem Plate.matching {f b : Row MatrixData} (h : w ∈ Plate β J A) (hv : Tangent.Origin.Window φ J C N)
    (hu : β ≤ 1/100000000) (p : Fit N A θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64)
    (hr : Remainders (initialTerms φ w N A θ) f b C (root N) w.2.1.2.1 (stretch N A θ (-w.1))) :
    Leading f b C (leading w.2.1) N w.2.1.2.1 (Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1) := by
  obtain ⟨hs,hp⟩ := Plate.origin h hv hu p hg hq
  exact hr.leading hp hs (zero_lt_one.trans p.positive) rfl

end Gauge
end Critical.Shield.Method.Vary
