import Critical.MeterOneStep

/-! Scale cancellation in every insertion gives an exponential bound
with an exponent independent of the test list and the cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open scoped ContinuousMap

def amplification (m : Method q.setup) :=
  q.setup.M * gateRate m switch_exists.choose

theorem amplification_nonneg (m : Method q.setup) : 0 ≤ amplification m :=
  mul_nonneg q.setup.nonneg (gateRate_nonneg m switch_exists.choose_spec.1.le)

def historyExponent (m : Method q.setup) := amplification m * q.setup.loss.K

theorem historyExponent_nonneg (m : Method q.setup) : 0 ≤ historyExponent m :=
  mul_nonneg (amplification_nonneg m) q.setup.loss.pos.le

variable (h : s.Room w) (g : s.Room u) (hj : j < s.grid.k) (z : ℕ → Ω)
local notation "τ" => s.grid.t (j+1)

include hj in
theorem update_scaled {η : ℝ} (hk : dist w u*s.reserve ≤ η)
    (hv : ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ η) :
    ‖s.update j (h.mask j z) - s.update j (g.mask j z)‖ ≤ amplification m * η := by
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
  have h₁ := multiplication_variation (h.mask j z) (g.mask j z)
    (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
    (mask_scaled h g hj z hl hh.2 hk hv)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.mask j z))
    (Screen.multiplication (g.mask j z))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · change q.setup.M/τ * (gateRate m L*τ*η) = q.setup.M * gateRate m L * η
    field_simp
    ring

theorem history_scaled (hj : j ≤ s.grid.k) {η : ℝ} (hk : dist w u*s.reserve ≤ η)
    (hv : ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ η) :
    ‖s.potentialAt j w z - s.potentialAt j u z‖ ≤ (1+amplification m)^j * η := by
  have hη := (norm_nonneg _).trans hv
  have hA := amplification_nonneg m
  induction j with
  | zero =>
    rw [pow_zero,one_mul,h.potential,g.potential]
    exact hv
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj)
    have h₁ : dist w u*s.reserve ≤ (1+amplification m)^k * η :=
      hk.trans (le_mul_of_one_le_left hη (one_le_pow₀ (le_add_of_nonneg_right hA)))
    have ht := update_scaled h g hj z h₁ hh
    rw [h.evolve,g.evolve,add_sub_add_comm,pow_succ',mul_assoc,add_mul (1:ℝ),one_mul]
    exact (norm_add_le _ _).trans (add_le_add hh ht)

theorem history_exp (hj : j ≤ s.grid.k) {η : ℝ} (hk : dist w u*s.reserve ≤ η)
    (hv : ‖h.source.V (restore W z) - g.source.V (restore W z)‖ ≤ η) :
    ‖(h.stage j).V (restore W z) - (g.stage j).V (restore W z)‖ ≤
      Real.exp (historyExponent m*A) * η := by
  rw [← h.potential,← g.potential]
  refine (history_scaled h g z hj hk hv).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hv))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans s.grid.count) hA

end Gauge
end Critical.Shield.Method.Vary
