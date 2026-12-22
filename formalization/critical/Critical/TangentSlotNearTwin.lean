import Critical.TangentSlotPair
import Critical.TangentSlotLongTwin
import Critical.TangentSlotLongZero
import Critical.TangentSlotNearZone
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearTwinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearTwinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



theorem near_twin (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hi : i < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (x : UnitTorus) (v : Input)
    (hR : 0 < R/5+(cost₀))
    (hP : 2*(R/5+(cost₀))+2*m.padding φ (h₀).data.i s.grid i ≤ R) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
        ∀ u : H₀, Inside u x (R/5) →
          (h₀).tangentJet i z.1 v u = (h₀).tangentJet i z.2 v u ∧
          (d.motion hk X).response i z.1 u = (d.motion hk X).response i z.2 u) := by
  have hp : 0 ≤ m.padding φ (h₀).data.i s.grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg (h₀).data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have he := (h₀).twin_match hi x hR (show _ ≤ R by linarith only [hP,hp])
  have hg := (ae_restrict_iff' ((h₀).safe_meas hi.le)).mp ((h₀).tangentJet_eq d.room hi.le v)
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  let hU := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [he,(h₀).twin_jet d.room v hi x hR hP,(Twin.first ν₀ hU).quasiMeasurePreserving.ae hg,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hg,(h₀).match_rate (π₀) hi.le (testing R x),
    d.near_zone h hθ hk X hi hw ht hF hr x,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae ((h₀).frozen_zero_on (π₀) hi.le hn)]
    with z hz hj h₁ h₂ hv hm' hs
  refine ⟨fun u h => (h₀).match_potential hz h,?_⟩
  intro h₃ h₄ u hf
  rw [h₁ h₃,h₂ h₄]
  refine ⟨hj h₃ h₄ u hf,?_⟩
  let V := (d.motion hk X).perturb
  obtain ⟨_,hsafe,hn'⟩ := hd (h₀) hi.le
  have hgood := (h₀).frozenSafe_good (show z.1 ∈ (h₀).frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x (R/5)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hp]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)

end Board
end Gauge
end Critical.Shield.Method.Vary

