import Critical.TangentSlotNearStart
import Critical.TangentSlotSignals
import Critical.SpatialFourthNoisePath
import Critical.TransitEndSilent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearQuietFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearQuietSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearQuietBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




def Rest (h : s.Room w) (i l : ℕ) (x : UnitTorus) (R : ℝ) (z : ℕ → Ω) :=
  ∀ j ∈ Finset.Ico i l, ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (j+1))/10 → h.mask j z y = 0

/-- On a region with no active insertion, the marked potential acts exactly
as it did at the first face. This includes the auxiliary Gaussian coordinates. -/
theorem near_quiet (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hi : i ≤ l) (hl : l ≤ s.grid.k) (hk : k ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (R : ℝ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → Rest (h₀) i l x R z →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing R x) →
        s.potentialAt l w z (u:H₀) = s.potentialAt i w z (u:H₀) ∧
        d.supplied X hk l z (u:H₀) = d.supplied X hk i z (u:H₀) := by
  let v := forward (r₀) w.2.1.2.1 X
  have he : ∀ᵐ z ∂ν₀, ∀ j ≤ l, z ∈ (h₀).safe j →
      (h₀).tangentJet j z v = (h₀).jet v s.surface j z := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
    exact (ae_restrict_iff' ((h₀).safe_meas (hj.trans hl))).mp
      ((h₀).tangentJet_eq d.room (hj.trans hl) v)
  have hc : ∀ᵐ z ∂ν₀, ∀ j < l, (h₀).FrozenClean j z → ∀ e : D₀,
      (h₀).frozenNoise (π₀) (j+1) z e = (h₀).frozenNoise (π₀) j z e +
        s.update j ((h₀).incidence (π₀) j z e) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
      (h₀).incidence_step (π₀) (hj.trans_le hl)
  filter_upwards [he,hc] with z hz hc
  intro hz' hr u hu
  have hg := (h₀).frozenSafe_good (k:=l) (z:=z) (by rwa [hs.safe hl])
  have he' (j : ℕ) (hj : j ≤ l) : (h₀).tangentJet j z v = (h₀).jet v s.surface j z :=
    hz j hj (Shot.later_safe (h₀) hj hz')
  have hstep (j : ℕ) (hj : j ∈ Finset.Ico i l) :
      s.potentialAt (j+1) w z (u:H₀) = s.potentialAt j w z (u:H₀) ∧
      d.supplied X hk (j+1) z (u:H₀) = d.supplied X hk j z (u:H₀) := by
    have hu' := (Finset.mem_Ico.mp hj).2
    have hh := hu'.trans_le hl
    have hh' : j+1 ≤ s.grid.k := hh
    have h₁ := quiet_insert s j ((h₀).mask j z) hu (hr j hj)
    have h₂ := (h₀).quiet_rate j z v ((h₀).jet v s.surface j z) hu (hr j hj)
    let e := (d.motion hk X).perturb.average volume z
    have h₃ := hc j hu' (hg.2 j hu') e
    have h₄ := quiet_insert s j ((h₀).incidence (π₀) j z e) hu (fun y hy =>
      (h₀).incidence_silent (π₀) j z e y (by rw [←hs.mask hh];exact hr j hj y hy))
    rw [(hd (h₀) hh').2.2,(hd (h₀) hh.le).2.2] at h₃
    constructor
    · rw [(h₀).evolve j z,ContinuousLinearMap.add_apply,h₁,add_zero]
    have hn : (d.motion hk X).response (j+1) z (u:H₀) =
        (d.motion hk X).response j z (u:H₀) := by
      change ((h₀).jointRate (π₀) (j+1) z e) (u:H₀) = ((h₀).jointRate (π₀) j z e) (u:H₀)
      rw [h₃,ContinuousLinearMap.add_apply,h₄,add_zero]
    have hv : (h₀).jet v s.surface (j+1) z (u:H₀) = (h₀).jet v s.surface j z (u:H₀) := by
      simp only [Room.jet,Room.velocity,ContinuousLinearMap.add_apply]
      exact add_eq_left.mpr h₂
    simp only [supplied,correctedJet,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,hn]
    rw [he' (j+1) hu',he' j hu'.le,hv]
  have hmain (j : ℕ) (hj : i ≤ j) (ht : j ≤ l) :
      s.potentialAt j w z (u:H₀) = s.potentialAt i w z (u:H₀) ∧
      d.supplied X hk j z (u:H₀) = d.supplied X hk i z (u:H₀) := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ k h₁ ih =>
      have h₂ := hstep k (Finset.mem_Ico.mpr ⟨h₁,ht⟩)
      have h₃ := ih (Nat.le_of_succ_le ht)
      exact ⟨h₂.1.trans h₃.1,h₂.2.trans h₃.2⟩
  exact hmain l hi le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
