import PaperAlignment.PowerLensFirstScale
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensFirstIncomingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot
open scoped ProbabilityTheory
variable {δ : ℝ} (hδ : 0 < δ)

theorem first_transfer {M₁ : ℝ} (d' : Board s w N θ M₁)
    {a : ℕ} {τ K₁ : ℝ} (hj : 0 < endIndex) (X : TangentV) (hr : Regime C N θ)
    (hn : 2 ≤ N) (ha : A ≤ 2*N) (hH : 0 ≤ H) (hK : 0 ≤ K₁)
    (h : let e := s.scheduled d.fit d.small hj.le
         ∀ (p : PT) (v : ℝ), 0 ≤ v →
            let Z := d'.shortRowEntry hδ (Nat.zero_le _) X e.bound e.arc p
            let S := A^a * Real.exp (-(τ*v)) * H + Real.exp (-K₁*A)*H
            (v * (r₀) ≤ dist p.1 p.2 → Bound ν₀ 128 Z S) ∧
            Bound ν₀ 128 (fun z => Z z - (ν₀)[Z | (rawInfo W (testing (v*(r₀)) p.1)).space] z)
              S) :
    d.ShortIncoming hδ hj X (2*(a:ℝ)+1) τ K₁ H H := by
  let e := s.scheduled d.fit d.small hj.le
  let D := 2*(a:ℝ)+1
  have hh : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hb : A^a ≤ N^(2*(a:ℝ)) := by
    have he : A ≤ N^2 := by nlinarith only [hn,ha]
    refine (pow_le_pow_left₀ s.pos.le he a).trans_eq ?_
    rw [←pow_mul,←Real.rpow_natCast]
    push_cast <;> rfl
  have hN : 0 < N := by linarith
  have hp := Real.rpow_pos_of_pos hN (2*(a:ℝ))
  have he : A^a + Real.exp (-K₁*A) ≤ N^D := by
    have hm : Real.exp (-K₁*A) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) s.pos.le)
    have hu := Real.one_le_rpow (by linarith : 1 ≤ N) (show 0 ≤ 2*(a:ℝ) by positivity)
    rw [show D = 2*(a:ℝ)+1 from rfl,Real.rpow_add hN,Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hn hp.le,hu,hb,hm]
  refine d.short_incoming_transfer hδ hj X hr ?_
  intro p V
  have hv : V = d'.shortRowEntry hδ (Nat.zero_le _) X e.bound e.arc p :=
    d.first_entry_eq hδ d' hj X p
  rw [hv]
  constructor
  · have hs := (h p 0 le_rfl).1 (by rw [zero_mul]; exact dist_nonneg)
    refine hs.mono ?_
    rw [mul_zero,neg_zero,Real.exp_zero,mul_one,←add_mul]
    exact mul_le_mul_of_nonneg_right he hH
  intro u hu S
  have hh' : A^a ≤ D*N^D := ((le_add_of_nonneg_right (Real.exp_pos _).le).trans he).trans
    (le_mul_of_one_le_left (by positivity) hh)
  have hc : A^a*Real.exp (-(τ*u))*H + Real.exp (-K₁*A)*H ≤ S := by
    unfold S
    rw [neg_mul τ]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le) hH)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left d.fit.low (neg_nonpos.mpr hK))) hH)
  exact ⟨fun hvv => ((h p u hu.le).1 hvv.le).mono hc,fun _ => ((h p u hu.le).2).mono hc⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
