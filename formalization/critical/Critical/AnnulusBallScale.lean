import Critical.AnnulusBallPrefixCost
import Critical.AnnulusBallAverage
import Critical.AnnulusWindow

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallScaleGauge : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annularBallScaleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularBallScaleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open Tangent.Cylindrical.Local.Lattice

theorem packed_scale (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      A ≤ -w.1 → ∀ {l : ℕ}, l ≤ s.grid.k → ∀ n : ℕ,
      ‖push n (h.channels l)‖ ≤ A/s.startTime := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.beta)
  have he : Tendsto (fun A : ℝ => Real.exp (-(β*A))*m.d.φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const m.d.φ.radius
  have hf : Tendsto (fun A : ℝ => Real.exp (-A)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius
  filter_upwards [eventually_ge_atTop (sizeRate φ / B),eventually_ge_atTop (sizeRate m.d.φ),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with A h₁ h₂ h₃ h₄
  intro s w h hi l hl n
  have ha := s.pos
  have hp := s.startTime_pos
  refine h.combined_bound l (coord (n+1)) (coord_le _) (by positivity) ?_
  intro i
  by_cases hu : i.val = 0
  · rw [channels,if_pos hu]
    have hc : h.data.i.ε * φ.radius < 1/2 := by
      rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hi))
        φ.radius_nonneg).trans_lt h₄
    refine (Channel.lift_bound _).trans ((test_bound h.data.i hc).trans ?_)
    rw [div_eq_mul_inv,← one_div,Seed.inv_sq,data,record_length,le_div_iff₀ hp]
    have h₅ := h.clip
    have h₆ : s.startTime*(B*Real.exp (2*(-w.1))) ≤ 1/8 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hp.le).trans h₅
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hB).mp h₁) (Real.exp_pos _).le) hp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₆ ha.le,ha]
  rw [channels,if_neg hu]
  have hid : i.val ≤ s.grid.k := (Nat.le_of_lt_succ i.isLt).trans hl
  have hs : Real.sqrt (s.grid.t i) ≤ Real.exp (-(β*A)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,(s.grid.last _ hid).trans_eq ?_⟩
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hs' : Real.sqrt (s.grid.t i)*m.d.φ.radius < 1/2 :=
    (mul_le_mul_of_nonneg_right hs m.d.φ.radius_nonneg).trans_lt h₃
  refine (Channel.lift_bound _).trans
    ((scale_test (Real.sqrt_pos.mpr (s.grid.pos _)) hs').trans ?_)
  rw [Real.sq_sqrt (s.grid.pos _).le]
  exact div_le_div₀ ha.le h₂ hp (s.grid.first _ hid)

end Room
end Gauge
end Critical.Shield.Method.Vary

