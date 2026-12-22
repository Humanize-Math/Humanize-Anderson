import Critical.JointOffRough

/-! Geometric levels for the rough statistic. Its deterministic
completion costs one extra factor proportional to the logarithm
of the reciprocal threshold. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {D H b c G A : ℝ} {k : ℕ}

def level (k : ℕ) := Real.exp (-(k:ℝ))
theorem level_pos (k : ℕ) : 0 < level k := Real.exp_pos _
theorem level_le (k : ℕ) : level k ≤ 1 := Real.exp_le_one_iff.mpr (by simp)

theorem reach (hH : 0 ≤ H) (hb : 0 < b) :
    ∃ D : ℝ, 1024 ≤ D ∧ ∀ k : ℕ,
      2*H*loss (b/2)*Real.exp (-(b/512*(D*(1+k)))) ≤ level k := by
  let C := 2*H*loss (b/2)
  have hc : 0 ≤ C := mul_nonneg (by positivity) (loss_nonneg _)
  let D := 1024 + (C+1)*512/b
  have hd : 1024 ≤ D := le_add_of_nonneg_right (by positivity)
  have hh : C+1 ≤ b/512*D := by
    unfold D
    rw [mul_add,show b/512*((C+1)*512/b) = C+1 by field_simp; ring]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨D,hd,fun k => ?_⟩
  have h₀ : C ≤ Real.exp (b/512*D) := by
    linarith only [hh,Real.add_one_le_exp (b/512*D)]
  refine (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans ?_
  unfold level
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx : 1 ≤ b/512*D := by linarith only [hc,hh]
  linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) k)]

def quota (G c : ℝ) (k : ℕ) := ⌈(G+2)/(c*level k^2)⌉₊

theorem quota_ge (hc : 0 < c) (G : ℝ) (k : ℕ) :
    G+2 ≤ c*level k^2*(quota G c k) := by
  have h := level_pos k
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < c*level k^2)]
  exact Nat.le_ceil _

theorem quota_le (hc : 0 < c) (hg : 0 ≤ G) (k : ℕ) :
    level k^2*(quota G c k) ≤ (G+2)/c+1 := by
  have h := level_pos k
  have hi := Nat.ceil_lt_add_one (show 0 ≤ (G+2)/(c*level k^2) by positivity)
  refine (mul_le_mul_of_nonneg_left hi.le (sq_nonneg _)).trans ?_
  rw [mul_add,mul_one,show level k^2*((G+2)/(c*level k^2)) = (G+2)/c by field_simp; ring]
  exact add_le_add le_rfl (pow_le_one₀ h.le (level_le k))

def price (D A : ℝ) (k : ℕ) := 4*(D*(1+k))+A

theorem price_pos (hd : 1024 ≤ D) (ha : 0 ≤ A) (k : ℕ) : 0 ≤ price D A k := by
  have h : 0 ≤ D := by linarith
  unfold price
  positivity

theorem counted (hc : 0 < c) (hg : 0 ≤ G) (hd : 1024 ≤ D) (ha : 0 ≤ A) (k : ℕ) :
    level k^2*((quota G c k:ℝ)*(2*(price D A k+1)+1)^4) ≤
      ((G+2)/c+1)*(2*(4*D+A+1)+1)^4 * (1+(k:ℝ))^4 := by
  have hp := price_pos hd ha k
  rw [← mul_assoc,mul_assoc (((G+2)/c)+1),← mul_pow]
  refine mul_le_mul (quota_le hc hg k) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    (by positivity)
  unfold price
  linarith only [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]

end Critical.Shield.Alarm.OffBall.Source.Rows