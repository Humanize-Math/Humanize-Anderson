import Critical.AnnulusBallPrefix

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallPrefixCostGauge : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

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
local instance annularBallPrefixCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularBallPrefixCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem price_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {z : E} {D : E →L[ℝ] Operator} {C : ℝ≥0}
    (hd : Derivative V z D) (hl : LipschitzWith C V) (x : E) :
    ‖D x‖ ≤ C * ‖x‖ := by
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖Cylindrical.trial V z t x‖ ≤ C * ‖x‖ := by
    filter_upwards [self_mem_nhdsWithin] with t he
    simpa only [Cylindrical.trial,zero_smul,add_zero,sub_self,smul_zero,dist_zero_right] using
      trial_lip hl z (show t ≠ 0 from he) x 0
  obtain ⟨L,hL,h₁⟩ := weak_exists hh fun u v => ⟨_,hd x u v⟩
  exact (congrArg norm ((hd x).unique h₁)).trans_le hL

theorem prefix_cost {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ x, ‖h.jointRate π j z x‖ ≤ prefixRate m j * ‖h.combined π j x‖ := by
  filter_upwards [(h.jointInput π hj).derivative] with z hz
  intro x
  rw [jointRate,dif_pos hj]
  have hh := price_part hz (h.prefix_lip hj) (h.combined π j x)
  rw [Real.coe_toNNReal _ (prefixRate_nn _ _)] at hh
  exact hh

theorem prefix_polynomial (q : Plan β) (m : Method q.setup) :
    ∃ r : ℕ, ∀ {A B : ℝ} {s : Gauge W φ m B A} {j o : ℕ},
      j < s.grid.k → s.grid.t (j+1) ≤ A^o*s.grid.t 0 →
      responseRate m ≤ A → prefixRate m j ≤ A^(o*r+1) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  refine ⟨r,?_⟩
  intro A B s j o hj ht ha
  have he : (1+q.setup.g)^j*s.grid.t 0 = s.grid.t j := by
    clear ht
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,ih (Nat.lt_of_succ_lt hj),s.grid.full j hj]
  have hu : (1+q.setup.g)^j ≤ A^o := le_of_mul_le_mul_right
    (he.trans_le ((s.grid.step j hj).1.trans ht)) (s.grid.pos 0)
  rw [pow_succ,pow_mul]
  have hh := amplification_nonneg m
  have hq := q.setup.ratio
  have hA := s.pos
  refine mul_le_mul ?_ ha (responseRate_nn _) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hr.le j).trans ?_
  rw [←pow_mul,mul_comm r,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hu _

end Room
end Gauge
end Critical.Shield.Method.Vary

