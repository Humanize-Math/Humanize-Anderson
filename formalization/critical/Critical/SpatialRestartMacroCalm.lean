import Critical.SpatialRestartMacroLinear
import Critical.TangentSlotNearQuiet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroCalmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroCalmSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroCalmBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

theorem terminal_calm (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hi : i ≤ l) (hl : l ≤ s.grid.k) (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (x : UnitTorus) (R : ℝ) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe l → Rest h i l x R z →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing R x) →
        s.potentialAt l w z (u:H₀) = s.potentialAt i w z (u:H₀) ∧
        h.correctedJet ((b.terminalMotion k X).response l) a l v z (u:H₀) = h.correctedJet ((b.terminalMotion k X).response i) a i v z (u:H₀) := by
  have he : ∀ᵐ z ∂ν₀, ∀ j ≤ l, z ∈ h.safe j →
      h.tangentJet j z v = h.jet v s.surface j z := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
    exact (ae_restrict_iff' (h.safe_meas (hj.trans hl))).mp
      (h.tangentJet_eq b.room (hj.trans hl) v)
  have hc : ∀ᵐ z ∂ν₀, ∀ j < l, h.FrozenClean j z → ∀ e : D₁,
      h.frozenNoise (π₁) (j+1) z e = h.frozenNoise (π₁) j z e +
        s.update j (h.incidence (π₁) j z e) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
      h.incidence_step (π₁) (hj.trans_le hl)
  filter_upwards [he,hc] with z hz hc
  intro hz' hr u hu
  have hg := h.frozenSafe_good (k:=l) (z:=z) (by rwa [(hd h hl).2.1])
  have he' (j : ℕ) (hj : j ≤ l) : h.tangentJet j z v = h.jet v s.surface j z :=
    hz j hj (Shot.later_safe h hj hz')
  have hstep (j : ℕ) (hj : j ∈ Finset.Ico i l) :
      s.potentialAt (j+1) w z (u:H₀) = s.potentialAt j w z (u:H₀) ∧
      h.correctedJet ((b.terminalMotion k X).response (j+1)) a (j+1) v z (u:H₀) = h.correctedJet ((b.terminalMotion k X).response j) a j v z (u:H₀) := by
    have hu' := (Finset.mem_Ico.mp hj).2
    have hh := hu'.trans_le hl
    have hh' : j+1 ≤ s.grid.k := hh
    have h₁ := quiet_insert s j (h.mask j z) hu (hr j hj)
    have h₂ := h.quiet_rate j z v (h.jet v s.surface j z) hu (hr j hj)
    let e := (b.terminalMotion k X).perturb.average volume z
    have h₃ := hc j hu' (hg.2 j hu') e
    have h₄ := quiet_insert s j (h.incidence (π₁) j z e) hu (fun y hy =>
      h.incidence_silent (π₁) j z e y (by rw [←hs j hh];exact hr j hj y hy))
    rw [(hd h hh').2.2,(hd h hh.le).2.2] at h₃
    constructor
    · rw [h.evolve j z,ContinuousLinearMap.add_apply,h₁,add_zero]
    have hn : (b.terminalMotion k X).response (j+1) z (u:H₀) =
        (b.terminalMotion k X).response j z (u:H₀) := by
      change (h.jointRate (π₁) (j+1) z e) (u:H₀) = (h.jointRate (π₁) j z e) (u:H₀)
      rw [h₃,ContinuousLinearMap.add_apply,h₄,add_zero]
    have hv : h.jet v s.surface (j+1) z (u:H₀) = h.jet v s.surface j z (u:H₀) := by
      simp only [Room.jet,Room.velocity,ContinuousLinearMap.add_apply]
      exact add_eq_left.mpr h₂
    simp only [correctedJet,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,hn]
    rw [he' (j+1) hu',he' j hu'.le,hv]
  have hmain (j : ℕ) (hj : i ≤ j) (ht : j ≤ l) :
      s.potentialAt j w z (u:H₀) = s.potentialAt i w z (u:H₀) ∧
      h.correctedJet ((b.terminalMotion k X).response j) a j v z (u:H₀) = h.correctedJet ((b.terminalMotion k X).response i) a i v z (u:H₀) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ k h₁ ih =>
      have h₂ := hstep k (Finset.mem_Ico.mpr ⟨h₁,ht⟩)
      have h₃ := ih (Nat.le_of_succ_le ht)
      exact ⟨h₂.1.trans h₃.1,h₂.2.trans h₃.2⟩
  exact hmain l hi le_rfl


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
