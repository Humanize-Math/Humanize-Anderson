import PaperAlignment.FixedPatchRead
import PaperAlignment.FieldDiagonal

/-! The reference is common along a trajectory. Only its kinetic coordinates enter. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal


open TwoLoop.Physical
variable {x₀ : State}

def ReferenceSite (s : Gauge W φ m B A) (N J R L η : ℝ) (n : ℕ)
    (x₀ : State) (p : StripPoint) : Prop :=
  interiorSite W φ m B J R N L A η n p ∧ ‖kinetic x₀‖ ≤ 1/16 ∧
  (∀ i j, |G (fromPaper p).2.1 i j - G x₀ i j| ≤ β/1024) ∧
  matrixCube (s.frozenMatrix N (fromPaper p) x₀) (1/64) ∧
  1/(8*N) ≤ s.frozenVar N (fromPaper p) x₀

theorem Gauge.PatchTests.kinetic (h : Gauge.PatchTests W φ m B J R N r)
    (s : Gauge W φ m B A) (he : ⌊A⌋₊ = n) (ha : N ≤ A)
    (hl : A < -w.1) (hu : -w.1 < (n:ℝ)+1) (hs : Site W φ m B J R N L n w)
    (v : State) (hv : v ∈ (r.tests N n).good w)
    (hk : ‖kinetic x₀‖ ≤ 1/16) (hc : ∀ i j, |G w.2.1 i j - G x₀ i j| ≤ β/1024)
    (hG : matrixCube (s.frozenMatrix N w x₀) (1/64)) (hb : 1/(8*N) ≤ s.frozenVar N w x₀) :
    s.LocalReadings N w (direction v) x₀ (fieldCost 1280 N (1/24000)) := by
  let x : State := (0,0,x₀.2.2)
  have hn : ‖x‖ ≤ 1 := by
    change ‖x₀.2.2‖ ≤ 1/16 at hk
    simp only [x,Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨zero_le_one,zero_le_one,hk.trans (by norm_num)⟩
  exact h s he ha hl hu hs v hv x ⟨hn,hk,hc⟩ hG hb

def ReferenceTrack (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N η : ℝ) (n : ℕ)
    (r : Rules) (v : PaperField r N n η) : Prop :=
  ∀ {A} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L x₀,
    let S := ReferenceSite s N J R L η n x₀
    v.Controls S (fun u => s.frozenClock N u x₀) (fieldCost 1280 N (1/24000)) ∧
    ∀ i j, v.Controls S (fun u => s.frozenMatrix N u x₀ i j) (fieldCost 1280 N (1/24000))

theorem Gauge.PatchTests.track (h : Gauge.PatchTests W φ m B J R N r)
    (ho : ObservesMean W φ m B J R N r)
    (v : PaperField r N n η) : ReferenceTrack W φ m B J R N η n r v := by
  intro A s he ha L x₀ S
  let Y := fieldCost 1280 N (1/24000)
  have hy : 0 ≤ Y := by unfold Y fieldCost;positivity
  have hd (p : StripPoint) (hp : S p) : PaperField.Region r N n η p :=
    ⟨ho.covers _ hp.1.1.1.range,hp.1.1.2⟩
  have ht (p : StripPoint) (hp : S p) (a : State) (hx : a ∈ (r.tests N n).good (fromPaper p)) :
      s.LocalReadings N (fromPaper p) (direction a) x₀ Y := by
    obtain ⟨⟨⟨hs,_⟩,hl,hu⟩,hk,hc,hG,hb⟩ := hp
    exact h.kinetic s he ha (by simpa [fromPaper] using hl) (by simpa [fromPaper] using hu)
      hs a hx hk hc hG hb
  have hl (p : StripPoint) (hp : S p) : ∃ a : State,
      s.LocalReadings N (fromPaper p) (direction a) x₀ Y := by
    obtain ⟨hw,hh,hq⟩ := hd p hp
    obtain ⟨a,hx,_⟩ := v.match_direction hw hh hq
    exact ⟨a,ht p hp a hx⟩
  constructor
  · exact v.controls hy hd (fun p hp => (hl p hp).choose_spec.1.1)
      (fun p hp a hx => (ht p hp a hx).1.2)
  intro i j
  exact v.controls hy hd (fun p hp => ((hl p hp).choose_spec.2 i j).1)
    (fun p hp a hx => ((ht p hp a hx).2 i j).2)

end Critical.Shield.Method.Vary
