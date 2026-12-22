import PaperAlignment.CrudeRow

/-! A common estimate holds simultaneously for any retained number of
motions, at all radii, and for all spatial pairs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


def crudeRowRate (β : ℝ) :=
  max ((4/β^2)*(8*(β+1))) (sandwichPrice β)

theorem input_bound (h : d.Higher X p H c) (hp : p ≠ 0) (hk : k ≤ endIndex)
    (hj : j ≤ s.grid.k) :
    let v := forward (r₀) w.2.1.2.1 X
    Capped ν₀ p (fun z => s.reserve*‖v.2.1‖ +
      ‖(h₀).tangentJet j z v - d.U hk X j z‖)
      ((s.reserve+2)*(Real.exp (c*A)*H)) := by
  intro v
  let L := Real.exp (c*A)*H
  have hh : ‖v.2.1‖ ≤ L :=
    ((norm_fst_le v.2).trans (norm_snd_le v)).trans h.1
  have h₀' := s.reserve_pos
  have hh' : Capped ν₀ p (fun _ => s.reserve*‖v.2.1‖) (s.reserve*L) := by
    refine (Bound.constant ?_).capped
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ s.reserve*‖v.2.1‖)]
    exact mul_le_mul_of_nonneg_left hh h₀'.le
  have hu := (h.2.1 j hj).sub (h.2.2 hk j hj) hp
  have hu' : Capped ν₀ p (fun z => ‖(h₀).tangentJet j z v - d.U hk X j z‖) (L+L) := by
    refine hu.major (.of_forall fun z => ?_)
    exact (Real.norm_of_nonneg (norm_nonneg _)).le
  exact (hh'.add hu' hp).mono (by unfold L; ring_nf; exact le_rfl)

def AllRadii (X : TangentV) (p : ℕ) (D : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ endIndex) {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
    Capped ν₀ p (d.rawDerivative hk X hj ht) D ∧
    ∀ x, Capped ν₀ p (d.rowEntry hk X hj ht x) D

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem factor_bound (s : Gauge W φ m B A)
    (hr : Room.crudeReserve q B ≤ Real.exp A)
    (hc : 3*crudeRowRate β ≤ Real.exp A)
    (hh : 0 ≤ H) (c : ℝ) :
    crudeRowRate β*((s.reserve+2)*(Real.exp (c*A)*H)) ≤ Real.exp ((c+4)*A)*H := by
  have hp := q.beta
  have hn : 0 ≤ crudeRowRate β := le_trans (by positivity : 0 ≤ (4/β^2)*(8*(β+1))) (le_max_left _ _)
  have he : 1 ≤ Real.exp (3*A) := Real.one_le_exp_iff.mpr (by have := s.pos; positivity)
  have hu : s.reserve ≤ Real.exp (3*A) := by
    refine (Room.crude_reserve s).trans ((mul_le_mul_of_nonneg_right hr
      (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add]
    ring_nf
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show crudeRowRate β*(s.reserve+2) ≤
      Real.exp A*Real.exp (3*A) from ?_) (by positivity : 0 ≤ Real.exp (c*A)*H)).trans_eq ?_
  · have hh' := mul_le_mul_of_nonneg_left
      (show s.reserve+2 ≤ 3*Real.exp (3*A) by linarith only [hu,he]) hn
    linarith only [hh',mul_le_mul_of_nonneg_right hc (Real.exp_pos (3*A)).le]
  · rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf

theorem all_radii (h : d.Higher X p H c) (hp : p ≠ 0)
    (hr : Room.crudeReserve q B ≤ Real.exp A)
    (hc : 3*crudeRowRate β ≤ Real.exp A) :
    d.AllRadii X p (Real.exp ((c+4)*A)*H) := by
  intro k hk j hj t ht
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.1) (Real.exp_pos _)
  have hf := factor_bound s hr hc hy c
  have hb := q.beta
  have hn : 0 ≤ crudeRowRate β := le_trans (by positivity : 0 ≤ (4/β^2)*(8*(β+1))) (le_max_left _ _)
  have hh := d.input_bound h hp hk hj
  let a := (h₀).contact hj ht
  let v := forward (r₀) w.2.1.2.1 X
  let D := fun z => (h₀).tangentJet j z v - d.U hk X j z
  have hu : a.S ≤ 1 := (h₀).observation_time hj ht
  have hs : s.startTime ≤ a.S := (s.grid.first j hj).trans (s.grid.onArc hj ht).before
  have ha := a.positive
  have h₀' := s.reserve_pos
  constructor
  · refine (hh.weighted hn (.of_forall fun z => ?_)).mono hf
    refine (d.rawDerivative_norm hk X hj ht z).trans ?_
    have hw := s.sandwich_size a z hu hs ((h₀).bounded hj (restore W z)) v.2.1 (D z)
    refine hw.trans ?_
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ s.reserve*‖v.2.1‖ + ‖D z‖)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro x
  refine (hh.weighted hn (.of_forall fun z => ?_)).mono hf
  have hw := (h₀).sandwich_contact hj ht z v.2.1 (D z) x
  refine hw.trans ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ s.reserve*‖v.2.1‖ + ‖D z‖)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
    (sandwichPrice_nonneg hb) hu).trans (le_max_right _ _)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
