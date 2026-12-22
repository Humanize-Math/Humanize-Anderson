import Critical.TangentDuoRouteTerm
import Critical.SpatialRestartMacroSensor
import Critical.OriginMassSlope
import Critical.AnnulusFrozenTrade

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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
local instance routePanelFirstSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelFirstBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}


/-- Only indices strictly preceding k appear in the motion used on the last interval. -/
theorem posted_off (X : Column) (hl : (level) i ≤ l) :
    (b.terminalMotion (i+1) X).off (l+1) := by
  intro u hu
  obtain ⟨hl',he⟩ := FlatTape.pair_before b.grid b.ready h (i+1) u hu
  exact Nat.lt_succ.mpr (he.le.trans ((b.terminal_levels (Nat.le_of_lt_succ hl')).trans hl))

theorem posted_follows (hd : DecisionJets W φ m B)
    (hj : ∀ i ≤ s.grid.k, ∀ z, h.jet v s.surface i z = h.frozenJet v s.surface i z)
    (X : Column) (a : ℝ) (hl : l ≤ s.grid.k) (hk : ∀ j, i ≤ j → (b.terminalMotion k X).off (j+1)) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe l),
      h.FrozenFollows z v (fun j => b.earlierJet k X v a j z) i l := by
  let d := b.terminalMotion k X
  let Y := fun z => (-a) • d.perturb.average (d.offset : Measure UnitTorus) z
  have he : ∀ᵐ z ∂(ν₀).restrict (h.safe l), ∀ j ≤ l,
      b.earlierJet k X v a j z = h.frozenJet v s.surface j z + h.frozenNoise (π₁) j z (Y z) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj' => ?_
    have ht := ae_mono (Measure.restrict_mono (Shot.later_safe h hj') le_rfl)
      (h.tangentJet_eq b.room (hj'.trans hl) v)
    filter_upwards [ht] with z hz
    rw [earlierJet,correctedJet,hz,hj j (hj'.trans hl),(hd h (hj'.trans hl)).2.2]
    have h₁ : ∀ T : Op, (a:ℂ) • T = a • T := by
      intro T
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rw [h₁,sub_eq_add_neg]
    unfold Y
    rw [map_smul,neg_smul]
    rfl
  have h₀ (j) (hj' : j ∈ Finset.Ico i l) :
      ∀ᵐ z ∂ν₀, (π₁) (j+1) (Y z) = 0 := by
    have hu := hk j (Finset.mem_Ico.mp hj').1
    filter_upwards [d.silent (by linarith only [s.large]) hu] with z hz
    unfold Y
    rw [map_smul,hz,smul_zero]
  have h₁ : ∀ᵐ z ∂ν₀, ∀ j ∈ Finset.Ico i l, h.FrozenClean j z →
      h.frozenNoise (π₁) (j+1) z (Y z) = h.frozenNoise (π₁) j z (Y z) +
        s.update j (h.frozenRate j z 0 (h.frozenNoise (π₁) j z (Y z))) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj' => ?_
    have ht := (Finset.mem_Ico.mp hj').2.trans_le hl
    filter_upwards [h.frozen_joint_step (π₁) ht,h₀ j hj'] with z hz hq
    exact hz (Y z) hq
  filter_upwards [he,ae_restrict_of_ae h₁,ae_restrict_mem (h.safe_meas hl)] with z hz hu hz'
  have hg := h.frozenSafe_good (k:=l) (z:=z) (by rwa [(hd h hl).2.1])
  have hf : h.FrozenFollows z 0 (fun j => h.frozenNoise (π₁) j z (Y z)) i l :=
    fun j hj' => hu j hj' (hg.2 j (Finset.mem_Ico.mp hj').2)
  intro j hj'
  have ht := (Finset.mem_Ico.mp hj').2
  dsimp only
  rw [hz (j+1) ht,hz j ht.le]
  exact h.frozen_augmented hl z v _ hf j hj'



end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

