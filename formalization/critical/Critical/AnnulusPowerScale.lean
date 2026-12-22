import Critical.AnnulusPowerTerminal
import Critical.AnnulusFreeGradientRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryApertureRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Tangent.Cylindrical.Channel


open Shot Board
variable {γ c ξ : ℝ}

def radiusFactor16 (φ : UnitTorusMollifier) (B : ℝ) :=
  max 1 (|φ.radius| * Real.exp (1+Real.log (8*(2+1+B+1))/2))

theorem first_radius16 {x : State} (h : s.Room (-A,x,0)) (hB : 0 < B) {t : ℝ}
    (ht : t ∈ s.grid.arc k) :
    h.data.i.ε * φ.radius ≤ radiusFactor16 φ B * Real.exp t := by
  let D := 8*(2+1+B+1)
  have hp : 0 < D := by unfold D; positivity
  have he := (s.grid.logPoint_mono (Nat.zero_le k)).trans ht.1
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Real.log_sqrt (s.grid.pos 0).le,
    s.grid.start,micro,record_length,Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp] at he
  have h₀ : Real.exp (-A) ≤ Real.exp (1+Real.log D/2) * Real.exp t := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold D at he ⊢
    linarith only [he,Nat.floor_le s.pos.le]
  have hi : h.data.i.ε = Real.exp (-A) := by
    simpa only [neg_neg] using record_scale h.pos x
  rw [hi]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le) ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem beam_shift16 {n : ℕ} {d : ℝ} {L G : ℝ}
    (hb : h.beamLedger n k z (κ/8) (d*r) G L) :
    h.beamLedger n k z (κ/d/8) r G L := by
  intro x v hv i hi
  have hf (Q : C(UnitTorus,ℝ)) :
      weightedEnergy (-(4*(κ/d/8))) r x Q = weightedEnergy (-(4*(κ/8))) (d*r) x Q := by
    unfold weightedEnergy
    congr 1
    ext y
    simp only [ContinuousMap.coe_mk]
    rw [show - -(4*(κ/d/8))*(dist y x/r) = - -(4*(κ/8))*(dist y x/(d*r)) by
      simp only [div_eq_mul_inv,mul_inv]
      ring]
  rw [hf,show 2*(κ/d/8)*(L/r) = 2*(κ/8)*(L/(d*r)) by
    simp only [div_eq_mul_inv,mul_inv]
    ring]
  exact hb x v hv i hi

end Room
end Gauge
end Critical.Shield.Method.Vary
