import Critical.SpatialRestartMacroPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroTraceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroTraceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

theorem terminal_reach (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (hi : i < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe i →
      Room.Reach s i (h.correctedJet ((b.terminalMotion k X).response i) a i v z) := by
  have hh := (ae_restrict_iff' (h.safe_meas hi.le)).mp (h.tangentJet_eq b.room hi.le v)
  filter_upwards [h.reach_jet b.room v hi,h.reach_noise (π₁) hi,hh] with z hz hn ht hu
  intro x y r f g hf hg he
  let V := (b.terminalMotion k X).perturb
  rw [correctedJet,ht hu,ContinuousLinearMap.sub_apply,inner_sub_left,ContinuousLinearMap.smul_apply,
    inner_smul_left,hz hu hf hg he]
  change 0 - _ * ⟪h.jointRate (π₁) i z (V.average volume z) f,g⟫_ℂ = 0
  rw [hn _ hf hg he,mul_zero,sub_zero]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_width (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hL : L ≤ A) (hR : A^8*(t₀) ≤ R) : 163850*(w₀) ≤ R := by
  have ht' : Real.exp t ≤ (t₀) := by
    have hu := ht.2
    rw [Mesh.logPoint,min_eq_left hi] at hu
    exact (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)))
  have hp := s.pos
  have h₂ : 163850 ≤ A^6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10)
      (by linarith only [s.large] : 10 ≤ A) 6
    exact le_trans (by norm_num) this
  calc
    _ ≤ 163850*(A*A*(t₀)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hL hp.le) ht' (Real.exp_pos _).le
        (mul_self_nonneg _)) (by norm_num)
    _ ≤ A^6*(A*A*(t₀)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = A^8*(t₀) := by ring
    _ ≤ R := hR

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
