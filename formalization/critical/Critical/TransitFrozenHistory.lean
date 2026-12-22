import Critical.TransitFrozenGate
import Critical.AnnulusHistory

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (h : s.Room w) (hj : j < s.grid.k) (z z' : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem frozen_update {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.frozenV j z - h.frozenV j z'‖ ≤ η)
    (hy : ∀ x, |m.input W s.grid ⌊A⌋₊ j (restore W z) x -
      m.input W s.grid ⌊A⌋₊ j (restore W z') x| ≤ τ*ρ) :
    ‖s.update j (h.frozenMask j z) - s.update j (h.frozenMask j z')‖ ≤
      amplification m * η + q.setup.M*jitterRate*ρ := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Screen.CutHeat.operator
    (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos s.rolling_good.2.1.1))
    (Seed.χ_measurable τ) (Seed.χ_range τ)
  have he := (norm_nonneg _).trans hv
  have ht := s.grid.pos (j+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 :=
    (Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1))
      (by positivity : 0 < Real.sqrt τ/20) (χ_measurable _) (χ_range _) (χ_inner ht)).contract
  have h₁ := multiplication_variation (h.frozenMask j z) (h.frozenMask j z')
    (add_nonneg (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
      (mul_nonneg jitter_nonneg (mul_nonneg ht.le hρ)))
    (frozen_gate_mask h hj z z' hv hy)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.frozenMask j z))
    (Screen.multiplication (h.frozenMask j z'))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · unfold amplification
    field_simp
    ring


theorem frozen_history (hj : j ≤ s.grid.k) {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.source.V (restore W z) - h.source.V (restore W z')‖ ≤ η)
    (hy : ∀ i < j, ∀ x, |m.input W s.grid ⌊A⌋₊ i (restore W z) x -
      m.input W s.grid ⌊A⌋₊ i (restore W z') x| ≤ s.grid.t (i+1)*ρ) :
    ‖h.frozenV j z - h.frozenV j z'‖ ≤
      (1+amplification m)^j * (η + j*(q.setup.M*jitterRate*ρ)) := by
  have hA := amplification_nonneg m
  have hh := mul_nonneg (mul_nonneg q.setup.nonneg jitter_nonneg) hρ
  induction j with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,h.frozen_zero,h.frozen_zero,h.potential,h.potential]
    exact hv
  | succ k ih =>
    have h₁ := ih (Nat.le_of_succ_le hj) (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    have ht := frozen_update h hj z z' hρ h₁ (hy k (Nat.lt_succ_self _))
    rw [h.frozen_evolve,h.frozen_evolve,add_sub_add_comm,Nat.cast_succ]
    refine (norm_add_le _ _).trans ((add_le_add h₁ ht).trans ?_)
    have hx : 1 ≤ (1+amplification m)^(k+1) := one_le_pow₀ (le_add_of_nonneg_right hA)
    have he := le_mul_of_one_le_left hh hx
    rw [pow_succ'] at he ⊢
    linarith only [he]

theorem frozen_exp (hj : j ≤ s.grid.k) {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.source.V (restore W z) - h.source.V (restore W z')‖ ≤ η)
    (hy : ∀ i < j, ∀ x, |m.input W s.grid ⌊A⌋₊ i (restore W z) x -
      m.input W s.grid ⌊A⌋₊ i (restore W z') x| ≤ s.grid.t (i+1)*ρ) :
    ‖h.frozenV j z - h.frozenV j z'‖ ≤
      Real.exp (historyExponent m*A) * (η + j*(q.setup.M*jitterRate*ρ)) := by
  refine (frozen_history h z z' hj hρ hv hy).trans
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg ((norm_nonneg _).trans hv)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg q.setup.nonneg jitter_nonneg) hρ))))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans s.grid.count) hA

end Gauge
end Critical.Shield.Method.Vary
