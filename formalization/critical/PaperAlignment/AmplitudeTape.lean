import PaperAlignment.AmplitudeNoise
import Critical.AnnulusFreeMovedTape

/-! All levels of the tape are coupled simultaneously, including the
real auxiliary mollifier and the restored constant mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Critical.Amplitude FreeSum Pulse
variable {r : Axes} {z z' : ℕ → Ω}

def rotateTape (r : Axes) {j : ℕ} (u : Fin j → C(UnitTorus,ℂ)) : Fin j → C(UnitTorus,ℂ) :=
  fun i => (u i).comp (onTorus r)

def RotatedTape (r : Axes) (z z' : ℕ → Ω) : Prop :=
  ∀ k, h.deck k (restore W z') = rotateTape r (h.deck k (restore W z))

theorem rotated_data (π : Coupling W (rotateNoise r)) (hφ : SymmetricKernel φ)
    (hd : SymmetricKernel m.d.φ) : ∀ᵐ z ∂π.law, h.RotatedTape r z.1 z.2 := by
  refine ae_all_iff.mpr fun k => ?_
  have hl (i : Fin (k+2)) :
      ∀ᵐ z ∂π.law, h.deck k (restore W z.2) i =
        (h.deck k (restore W z.1) i).comp (onTorus r) := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      have hu := Seed.copy_sample W φ 0 h.data.i.positive
      filter_upwards [π.left.quasiMeasurePreserving.ae hu,
        π.right.quasiMeasurePreserving.ae hu,sample_action π 0 hφ h.data.i.positive] with z h₁ h₂ h₃
      have hh (u : ℕ → Ω) : h.deck k (restore W u) ⟨0,hi⟩ =
          φ.sample (Seed.copy W 0) h.data.i.ε u := restore_field W φ _ _
      rw [hh,hh,h₁,h₂]
      exact h₃
    | succ i =>
      have hu := Seed.copy_sample W m.d.φ (i+1) (Real.sqrt_pos.mpr (s.grid.pos (i+1)))
      filter_upwards [π.left.quasiMeasurePreserving.ae hu,
        π.right.quasiMeasurePreserving.ae hu,sample_action π (i+1) hd
          (Real.sqrt_pos.mpr (s.grid.pos (i+1)))] with z h₁ h₂ h₃
      have hh (u : ℕ → Ω) : h.deck k (restore W u) ⟨i+1,hi⟩ =
          m.d.φ.sample (Seed.copy W (i+1)) (Real.sqrt (s.grid.t (i+1))) u := rfl
      rw [hh,hh,h₁,h₂]
      exact h₃
  filter_upwards [ae_all_iff.mpr hl] with z hz
  exact funext hz

#print axioms rotated_data
end Room
end Gauge
end Critical.Shield.Method.Vary
