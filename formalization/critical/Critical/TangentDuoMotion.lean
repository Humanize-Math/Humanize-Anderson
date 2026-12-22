import Critical.TransitArcDuoZones
import Critical.TangentFlowPulseBoard
import Critical.AnnulusHeatFirst

noncomputable section

namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance pulseMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N c c' d d' s θ A H g : ℝ} {p : Ends}
  {X : (ℕ → Ω) → ℂ} {U : Tap → Slot (ℕ → Ω)}


/-- Both the cutoff radius and the error budget may be increased. -/
theorem Window.enlarge {θ' B : ℝ} (h : Window W X p N θ c d s A)
    (hn : 1 ≤ N) (hc : c' ≤ c) (hd : d ≤ d') (hp : 0 ≤ d')
    (hθ : θ ≤ θ') (hB : A ≤ B) :
    Window W X p N θ' c' d' s B := by
  have hw := h.weaken hn hc hd hp
  have hz : zone N d' θ s ≤ zone N d' θ' s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hθ] : θ/2 ≤ θ'/2)) _) hp)
      (Real.sqrt_nonneg _)
  have he (R : ℝ) : A*loss N c' d' s R ≤ B*loss N c' d' s R := by
    have := zero_lt_one.trans_le hn
    exact mul_le_mul_of_nonneg_right hB (by unfold loss; positivity)
  refine ⟨hw.entry.mono (by linarith only [hB]),
    fun R hr hR => (hw.long R (hz.trans hr) hR).mono (he R),?_⟩
  intro R hr
  obtain ⟨Y,hy,hY,hb⟩ := hw.keep R (hz.trans hr)
  exact ⟨Y,hy,hY,hb.mono (he R)⟩

end Critical.Tangent.Cubic.Warm

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)

theorem direction_probe {j : ℕ} (hj : j < endIndex)
    (h : d.DirectionMoments X hj g H c F)
    (hn : 1 ≤ N) (hθ : θ ≤ η₁) (hf : f ≤ c) (hd : F ≤ D₁) (hd' : 0 ≤ D₁)
    (hH : H ≤ duoScale N σ) (he : forward (r₀) x.2.1 X = (0,e,0))
    (hl : l ∈ Set.Icc (indices j) (indices (j+1))) (hl' : l ≤ s.grid.k)
    (hy : y ∈ s.grid.arc l) (ht : y ∈ Set.Icc (rtime j) (rtime (j+1))) :
    d.room.self_of_nhds.DuoProbe hl' hy (0,e,0) N σ f D₁ := by
  let a := Shot.factor A (r₀) x.2.1 X
  refine ⟨_,_,_,_,d.motion (lagged hj) X,a,?_⟩
  rw [← he]
  intro p
  apply (h.1 l hl y hy ht p).enlarge hn hf hd hd' hθ
  have := zero_lt_one.trans_le hn
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by unfold Cubic.Warm.reach; positivity))
    (pow_nonneg (Alarm.Mass.pos y).le _)


/- Cover a face, including either reading at a common endpoint. -/
omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem probe_cover
    (hl : l ∈ Set.Icc (indices 0) (indices endIndex))
    (hy : y ∈ s.grid.arc l) (ht : y ∈ Set.Icc (rtime 0) (rtime endIndex)) :
    ∃ j < endIndex, l ∈ Set.Icc (indices j) (indices (j+1)) ∧
      y ∈ Set.Icc (rtime j) (rtime (j+1)) := by
  have cmp (i : ℕ) (hi : i ≤ endIndex) :
      indices i ≤ l ∧ rtime i ≤ y ∨ l ≤ indices i ∧ y ≤ rtime i := by
    have hu := (s.scheduled d.fit d.small hi).arc
    rcases lt_trichotomy (indices i) l with h|h|h
    · exact .inl ⟨h.le,hu.2.trans ((s.grid.logPoint_mono h).trans hy.1)⟩
    · rcases le_total (rtime i) y with hh|hh
      · exact .inl ⟨h.le,hh⟩
      · exact .inr ⟨h.ge,hh⟩
    · exact .inr ⟨h.le,hy.2.trans ((s.grid.logPoint_mono h).trans hu.1)⟩
  have aux (n : ℕ) (hn : 0 < n) (hu : n ≤ endIndex)
      (h : l ≤ indices n ∧ y ≤ rtime n) :
      ∃ j < endIndex, l ∈ Set.Icc (indices j) (indices (j+1)) ∧
        y ∈ Set.Icc (rtime j) (rtime (j+1)) := by
    induction n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with hi|hi
      · subst i
        exact ⟨0,hu,⟨hl.1,h.1⟩,ht.1,h.2⟩
      rcases cmp i (Nat.le_of_succ_le hu) with h'|h'
      · exact ⟨i,hu,⟨h'.1,h.1⟩,h'.2,h.2⟩
      exact ih hi (Nat.le_of_succ_le hu) h'
  exact aux endIndex (by exact_mod_cast d.fit.blocks) le_rfl ⟨hl.2,ht.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
