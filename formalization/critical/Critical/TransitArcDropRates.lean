import Critical.FastDropCosts

noncomputable section
namespace Critical.Shield.Method.Vary.GridDrop
open Filter Topology MeasureTheory ProbabilityTheory Alarm.Mass
open LinearFlow.Meter Seed
set_option maxHeartbeats 240000

variable {β N ρ C Z κ : ℝ}

structure Rates (β C Z κ : ℝ) : Prop where
  positive : 0 < β
  sep : 0 < Z
  decay : 0 < κ
  spare : 2*C+β ≤ κ/16*Z

def Rates.atScale (h : Rates β C Z κ) (hn : 0 < N) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    Budget ρ where
  D := 4
  J := 2*Real.exp (-β*N)
  α := Real.exp (β/2*N)
  U := Real.exp (β/4*N)
  E := Real.exp (C*N)
  K := Real.exp (C*N)
  H := Z*N
  κ := κ
  lower := hr
  upper := hr'
  radius := by norm_num
  rare := by positivity
  level := by positivity
  moment := by positivity
  small := by positivity
  size := by positivity
  sep := mul_pos h.sep hn
  decay := h.decay

private theorem scale_second (h : Rates β C Z κ) (hn : 0 < N) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    (h.atScale hn hr hr').second ≤ 13123 * Real.exp (-(β/4)*N) := by
  change Real.exp (β/4*N) / Real.exp (β/2*N) +
    Real.exp (β/2*N) * ((2*4+1)^4 * (2*Real.exp (-β*N))) ≤ _
  rw [← Real.exp_sub,show β/4*N-β/2*N=-(β/4)*N by ring]
  have h₁ : Real.exp (β/2*N) * Real.exp (-β*N) ≤ Real.exp (-(β/4)*N) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_pos h.positive hn]
  linarith only [h₁]

private theorem far_term (h : Rates β C Z κ) (hn : 0 < N) :
    4*Real.exp (C*N)*(Real.exp (C*N)*Real.exp (-(κ/16)*(Z*N)))*packing (κ/16) ≤
    4*packing (κ/16)*Real.exp (-(β/4)*N) := by
  have hh : Real.exp (C*N) * (Real.exp (C*N)*Real.exp (-(κ/16)*(Z*N))) ≤
      Real.exp (-(β/4)*N) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h.spare hn.le,mul_pos h.positive hn]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (packing_nonneg _)))

def jump (β N : ℝ) := Real.exp (-(β/16)*N)
def envelope (β N : ℝ) := Real.exp (β/32*N)

private theorem shrink_poly (A : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, A*(n^k*Real.exp (-b*n)) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast,neg_mul] using
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

theorem Rates.cost (h : Rates β C Z κ) :
    ∀ᶠ N in atTop, ∀ (hn : 0 < N) {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1),
      (h.atScale hn hr hr').cost ≤ (jump β N)^2 := by
  have hb : 0 < β/8 := by have := h.positive; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),shrink_poly (2*13123*(2*Z+1)^4) 4 hb,
    shrink_poly (4*packing (κ/16)) 0 hb] with N hN h₁ h₂ hn ρ hr hr'
  have hz := h.sep
  have hw := pow_le_pow_left₀ (by positivity)
    (show 2*(Z*N)+1 ≤ (2*Z+1)*N by linarith only [hN]) 4
  have h₃ : Real.exp (-(β/4)*N) = Real.exp (-(β/8)*N) * (jump β N)^2 := by
    unfold jump
    rw [← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  unfold Budget.cost regionalCost
  refine le_trans (b := 1/2*(jump β N)^2+1/2*(jump β N)^2) (add_le_add ?_ ?_) (by ring_nf; exact le_rfl)
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (scale_second h hn hr hr') (by norm_num))
      hw (by positivity) (by positivity)).trans ?_
    rw [h₃]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (jump β N)))
  · refine (far_term h hn).trans ?_
    rw [h₃]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (jump β N)))

end Critical.Shield.Method.Vary.GridDrop
