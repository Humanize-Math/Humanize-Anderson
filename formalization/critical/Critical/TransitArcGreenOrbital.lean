import Critical.AnnulusBallCurrent
import Critical.TangentDuoSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenOrbitalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {p o : ℕ}

theorem packed_change {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (hp : p ≠ 0)
    (hS : (d.site hj).S ≤ A^o*s.startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) (D/s.startTime))
    (hU : Even.Capped μ p (d.U hk X (level s N θ j)) (D/s.startTime)) :
    Even.Capped μ p (d.current hj hk X) ((4/β^2 / (d.site hj).S)*(orbital s o *D)) := by
  let a := d.site hj
  let V := forward (r₀) w.2.1.2.1 X
  have hu : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hi := a.positive
  have h₁ := s.pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := s.startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/s.startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/s.startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/s.startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.sub hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/s.startTime + D/s.startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖d.current hj hk X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)
  rw [d.current_eq hj hk X z]
  let r := s.scheduled d.fit d.small hj
  refine (Reading.short_sandwich a z hu ((h₀).bounded r.bound (restore W z))
    V.2.1 (d.force hj hk X z)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem orbital_upper (s : Gauge W φ m B A) (hq : q.setup.potential ≤ A) (o : ℕ) :
    orbital s o ≤ A^(2+o) := by
  have ha := s.large
  have hp := s.pos
  have hv : 1 ≤ A^o := one_le_pow₀ (by linarith only [ha])
  have h₂ : β ≤ 1 := by linarith only [q.short]
  have h₃ : β+q.setup.potential*A^o+1 ≤ (A+2)*A^o := by
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ A^o),h₂,hv]
  rw [pow_add,orbital]
  nlinarith only [h₃,mul_le_mul_of_nonneg_right
    (show 8*(A+2)+2 ≤ A^2 by nlinarith only [ha]) (by positivity : 0 ≤ A^o)]

variable {D₁ : ℕ}

theorem early_report {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (hS : (d.site hj).S ≤ A^o*s.startTime) (hd : 0 ≤ H)
    (hR : Reading.report_bound.choose ≤ A) (hβ : 3*(4/β^2) ≤ A) (hq : q.setup.potential ≤ A)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ A^D₁*H)
    (hT : Even.Capped μ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) (A^D₁*H/s.startTime))
    (hU : Even.Capped μ 256 (d.U hk X (level s N θ j)) (A^D₁*H/s.startTime))
    (p : PT) :
    Even.Capped μ 256 (fun z => Reading.report (d.site hj).positive (d.current hj hk X z) p)
      (A^(4+o+D₁)*H) := by
  have ha := s.pos
  have ht := (d.site hj).positive
  have hβ' := q.beta
  have hu : (d.site hj).S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hY := d.packed_change hμ hj hk X (by decide : (256:ℕ) ≠ 0) hS (by positivity) hb hT hU
  have hc := Reading.report_bound.choose_spec.1
  refine Even.Capped.mono (hY.weighted (mul_nonneg hc ht.le) ?_) ?_
  · exact .of_forall fun z => Reading.report_bound.choose_spec.2 ht hu _ _
  have hv : 4/β^2 ≤ A := by linarith only [hβ,ha]
  have hw := orbital_nn s o
  rw [←mul_assoc (Reading.report_bound.choose * _),show
    Reading.report_bound.choose * (d.site hj).S * (4/β^2 / (d.site hj).S) =
    Reading.report_bound.choose * (4/β^2) by field_simp;ring]
  refine (mul_le_mul (mul_le_mul hR hv (by positivity) ha.le)
    (mul_le_mul_of_nonneg_right (orbital_upper s hq o) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  simp only [pow_add]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
