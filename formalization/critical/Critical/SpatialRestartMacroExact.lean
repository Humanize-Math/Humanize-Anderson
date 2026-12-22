import Critical.SpatialRestartMacroLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroExactSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroExactBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

local notation "past" => (t - 32*Real.log A)
local notation "head₀" => s.grid.firstFace (past)


local notation "r₁" => A^(θ/2)
theorem terminal_agree (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (hw : A ≤ -w.1) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hh : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm : m.d.φ.radius ≤ (r₁)) (ha : m.dependency ≤ A)
    (hR : 80*(r₁)*Real.exp t ≤ R) (x : UnitTorus)
    (f : s.Shot (past)) (hr : R ≤ A^3*Real.exp t) :
    ∀ᵐ z ∂twins W (testing R x),
        z.1 ∈ h.safe l → z.2 ∈ h.safe l →
        Rest h (head₀) l x (A^3*Real.exp t) z.1 → Rest h (head₀) l x (A^3*Real.exp t) z.2 →
        ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
          s.potentialAt l w z.1 (u:H₀) = s.potentialAt l w z.2 (u:H₀) ∧
          h.correctedJet ((b.terminalMotion k X).response l) a l v z.1 (u:H₀) =
          h.correctedJet ((b.terminalMotion k X).response l) a l v z.2 (u:H₀) := by

  obtain ⟨i,hi,hu,_,he⟩ := b.terminal_clear hd hs k X v a hw hl ht hh hθ hφ hm ha hR x
  have hh' := (terminal_past_time hl ht f).2.2 i hi hu
  have hr' : R/5 ≤ A^3*Real.exp t := by
    have := s.pos
    linarith only [hr,show 0 ≤ A^3*Real.exp t by positivity]
  have sub {z : ℕ → Ω} (hz : Rest h (head₀) l x (A^3*Real.exp t) z) :
      Rest h i l x (R/5) z :=
    fun j hj y hy => hz j (Finset.mem_Ico.mpr
      ⟨hh'.trans (Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2⟩) y
        (hy.trans (add_le_add hr' le_rfl))
  filter_upwards [he] with z hz h₁ h₂ h₃ h₄
  exact hz h₁ h₂ (sub h₃) (sub h₄)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
