import Critical.SpatialRestartMacroFilter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroStepsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroStepsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroStepsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i

/-- Two conditional samples which share their raw noise on an enlarged ball
give the same potential, physical derivative and compensated derivative on its interior. -/
theorem terminal_steps (hd : DecisionJets W φ m B) (k : ℕ) (X : Column)
    (hi : i < s.grid.k) (hw : A ≤ -w.1) {δ : ℝ}
    (hu : Tangent.Radii.window A D₀ + 2*annulus A θ + 1 ≤ δ/2)
    (hφ : 8*φ.radius ≤ δ) (hm : 4*m.d.φ.radius ≤ δ)
    (x : UnitTorus) (v : Input)
    (hr : 0 < R + (cost₀))
    (hp : 2*(R+(cost₀))+2*m.padding φ h.data.i s.grid i ≤ ρ)
    (hn : ∀ a : Fin (endIndex), a.val < k → ρ/2 + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ ρ) :
    ∀ᵐ z ∂twins W (testing ρ x),
      (∀ u : UnitTorusL2, Inside u x R → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ h.safe i → z.2 ∈ h.safe i →
        ∀ u : UnitTorusL2, Inside u x R →
          h.tangentJet i z.1 v u = h.tangentJet i z.2 v u ∧
          (b.terminalMotion k X).response i z.1 u = (b.terminalMotion k X).response i z.2 u) := by
  have hp₀ : 0 ≤ m.padding φ h.data.i s.grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have he := h.twin_match hi x hr (show _ ≤ ρ by linarith only [hp,hp₀])
  have hg := (ae_restrict_iff' (h.safe_meas hi.le)).mp (h.tangentJet_eq b.room hi.le v)
  have hn' : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  let U := testing ρ x
  have ha := (Twin.first ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving
  have hb := (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving
  filter_upwards [he,h.twin_jet b.room v hi x hr hp,ha.ae hg,hb.ae hg,h.match_rate (π₁) hi.le U,
    b.terminal_dir k X hi hw hu hφ hm hn x,ha.ae (h.frozen_zero_on (π₁) hi.le hn')] with z hz hjet h₁ h₂ hv hm' hs
  refine ⟨fun u h' => h.match_potential hz h',?_⟩
  intro h₃ h₄ u hf
  rw [h₁ h₃,h₂ h₄]
  refine ⟨hjet h₃ h₄ u hf,?_⟩
  let V := (b.terminalMotion k X).perturb
  obtain ⟨_,hsafe,hn''⟩ := hd h hi.le
  have hgood := h.frozenSafe_good (show z.1 ∈ h.frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x R
    (fun j hj y hy => hm' j hj y (hy.trans (by linarith only [hp,hp₀]))) u hf
  rw [hn'',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
