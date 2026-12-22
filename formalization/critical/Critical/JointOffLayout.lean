import Critical.JointOffPrices

/-! A logarithmic mesh truncated at both ends. The number of whole
steps and the logarithmic loss of every test are paid by the distance
of the first mesh point from the endpoint scale. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000



namespace Suffix
variable {τ : ℕ → ℝ} {n : ℕ} {R δ b L H : ℝ}

def allowance (H δ : ℝ) := H + H/δ + 1

structure Layout (τ : ℕ → ℝ) (n : ℕ) (R δ b L H : ℝ) : Prop where
  start : 1+|Real.log (Real.exp (τ 0)/R)| ≤ H*(1+Real.log L)
  whole : ∀ i < n, τ (i+1) = τ i + δ
  stop : τ n ≤ b
  radius : Real.exp b ≤ R
  step : 0 < δ
  unit : 1 ≤ L
  bound : 1 ≤ H

namespace Layout
variable (h : Layout τ n R δ b L H)
include h

theorem pos : 0 < R := (Real.exp_pos b).trans_le h.radius

theorem formula (i : ℕ) (hi : i ≤ n) : τ i = τ 0 + δ*(i:ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h.whole i hi,ih (Nat.le_of_succ_le hi)]
    push_cast
    ring

theorem reverse (i : Fin n) : Real.exp (τ (i.val+1))/R =
    Real.exp (τ n)/R * Real.exp (-δ*((Fin.rev i).val:ℝ)) := by
  have he : n = (i.val+1)+(Fin.rev i).val := by
    change n = (i.val+1)+(n-(i.val+1))
    omega
  have hr : (n:ℝ) = i.val+1+((Fin.rev i).val:ℝ) := by exact_mod_cast he
  rw [h.formula _ i.isLt,h.formula n le_rfl,div_mul_eq_mul_div,← Real.exp_add]
  push_cast
  congr 2
  rw [hr]
  ring

theorem logs {x : ℝ} (hl : τ 0 ≤ x) (hu : x ≤ b) :
    1+|Real.log (Real.exp x/R)| ≤ H*(1+Real.log L) := by
  have hr := h.pos
  have he : Real.log (Real.exp x/R) ≤ 0 := Real.log_nonpos (by positivity)
    ((div_le_one hr).mpr ((Real.exp_le_exp.mpr hu).trans h.radius))
  have hs : Real.log (Real.exp (τ 0)/R) ≤ Real.log (Real.exp x/R) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hl) hr.le)
  rw [abs_of_nonpos he]
  exact (add_le_add_left ((neg_le_neg hs).trans (neg_le_abs _)) _).trans h.start

theorem limits (i : ℕ) (hi : i ≤ n) : τ 0 ≤ τ i ∧ τ i ≤ b := by
  have hd := h.step
  rw [h.formula i hi]
  refine ⟨le_add_of_nonneg_right (by positivity),le_trans ?_ h.stop⟩
  rw [h.formula n le_rfl]
  gcongr

theorem count : (n:ℝ)+1 ≤ allowance H δ*(1+Real.log L) := by
  have hr := h.pos
  have hd := h.step
  have hl := Real.log_nonneg h.unit
  have hs := h.start
  rw [Real.log_div (Real.exp_pos _).ne' hr.ne',Real.log_exp] at hs
  have he := h.stop.trans (Real.le_log_iff_exp_le hr |>.mpr h.radius)
  rw [h.formula n le_rfl] at he
  have hn : (n:ℝ) ≤ H/δ*(1+Real.log L) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hs,he,neg_le_abs (τ 0-Real.log R)]
  have hh : 0 < H := zero_lt_one.trans_le h.bound
  unfold allowance
  linarith only [hn,hl,show 0 ≤ H*(1+Real.log L) by positivity]

end Layout
end Suffix

end Critical.Shield.Alarm.OffBall
