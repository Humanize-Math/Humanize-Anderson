import Critical.TransitArcGreenSpeed
import Critical.DecaySupportFlow
import Critical.TransitArcGreenLengths
import Critical.TangentStartTape
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenFirstSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain


variable {k n : ℕ} {x : UnitTorus} {z : ℕ → Ω} {r : ℝ}


open Critical.Collar.Profile

theorem short_stage (hk : k ≤ s.grid.k) {b : ℝ} (hb : 0 < b)
    (ht : s.grid.t k ≤ b^2) (hτ : s.startTime ≤ (b/A^10)^2) :
    ∃ j ≤ k, s.grid.t j ≤ (b/A^10)^2 ∧
      ∀ i, j ≤ i → i < k → s.grid.t k ≤ A^24*s.grid.t (i+1) := by
  classical
  have ha : 1 ≤ A := by linarith only [s.large]
  have hp := s.pos
  have hex : ∃ i : ℕ, k ≤ i ∨ s.grid.t k ≤ A^24*s.grid.t (i+1) := ⟨k,Or.inl le_rfl⟩
  let l := Nat.find hex
  have hl : l ≤ k := Nat.find_min' hex (Or.inl le_rfl)
  refine ⟨l,hl,?_,?_⟩
  · rcases Nat.eq_zero_or_pos l with h₀|h₀
    · rw [h₀,s.grid.start]
      exact hτ
    have hh := Nat.find_min hex (show l-1 < l by omega)
    have h₁ := not_le.mp (not_or.mp hh).2
    rw [Nat.sub_add_cancel h₀] at h₁
    have h₂ := (finer ha hb (s.grid.pos _) ht h₁).trans
      (div_le_div_of_nonneg_left hb.le (by positivity) (pow_le_pow_right₀ ha (by decide : 10 ≤ 12)))
    exact (Real.sqrt_le_iff.mp h₂).2
  · intro i hi hi'
    have h₀ : s.grid.t k ≤ A^24*s.grid.t (l+1) :=
      (Nat.find_spec hex).resolve_left (not_le.mpr (hi.trans_lt hi'))
    exact h₀.trans (mul_le_mul_of_nonneg_left (s.grid.increasing (Nat.succ_le_succ hi)
      (Nat.le_trans hi' hk)) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
