import Critical.TangentFlowSpacePairSpeed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairDebitInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairDebitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Outer.Block Outer.Start Metric
local notation "ν₁" => Seed.product P

namespace Room

variable (h : s.Room w)
local notation "r" => Real.sqrt (s.grid.t (j+1))
local notation "F" => h.safe (j+1)


local notation "τ₀" => s.grid.logPoint (j+1)
local notation "a₀" => Readout.reference h.data
variable (U V : (ℕ → Ω) → Op) (c σ : ℝ) (X : Bloc)

theorem pulse_marked (hj : j < s.grid.k)
    (ha : h.Activation (j+1) τ) (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^4)
    {i k : I} {d₀ d₁ b₀ b₁ : ℝ} (hs : h.pulseSpeed U c j (forward σ w.2.1.2.1 X) (F) C)
    (he' : h.AlignedJets U V c j (forward σ w.2.1.2.1 X))
    (hi : PatchBound (ν₁) (F) (r) d₀ (fun z => h.inWave j z k))
    (ho : PatchBound (ν₁) (F) (r) d₁ (fun z => h.outWave j z i))
    (pi' : PatchBound (ν₁) (F) (r) b₀ (fun z =>
      Cubic.pushed (a₀) (h.fixedField j) (τ₀) (forward σ w.2.1.2.1 X).2.1 (h.correctedJet U c j (forward σ w.2.1.2.1 X) z) z k))
    (po' : PatchBound (ν₁) (F) (r) b₁ (fun z =>
      Cubic.pushed (a₀) (h.fixedField (j+1)) (τ₀) (forward σ w.2.1.2.1 X).2.1
        (h.correctedJet V c (j+1) (forward σ w.2.1.2.1 X) z).adjoint z i)) :
    Major (ν₁) (F) 1 (fun z => ‖(h.rotatedBand U V c hj σ X i k).tangent z‖)
      (Shot.priceAt s j*ρ*(b₀*d₁+d₀*b₁+C*d₀*d₁)) := by
  have he := h.mark_value (E:=F) hj ha hp (sq_nonneg ρ) (hr'.trans_eq (by ring))
  have hl := h.mark_pulse U c hj ha hp (sq_nonneg ρ) (hr'.trans_eq (by ring)) hs
  have hu : (r) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hj).trans_eq (one_pow _).symm⟩
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have ha₁ := he.vector ht hu hr pi' ho
  have ha₂ := he.vector ht hu hr hi po'
  have ha₃ := hl.vector ht hu hr hi ho
  refine ((ha₁.add ha₂ (by decide)).add ha₃ (by decide)).mono (le_of_eq (by ring)) ?_
  refine (ae_restrict_iff' (h.safe_meas hj)).mpr ?_
  filter_upwards [he'] with z hz
  intro hf
  rw [h.rotated_safe U V c hj σ X hf]
  simp only [Cubic.markChange,h.jump_value,hz hf]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
  rw [norm_neg]
  exact le_rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
