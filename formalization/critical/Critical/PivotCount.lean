import Critical.TangentGeometry

/-! Block boundaries in logarithmic radius. Rounding the number of
steps down changes a logarithmic step by at most one. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


theorem round_step (ht : 0 < t) (hL : t*(t+1) ≤ L) :
    let k := ⌊L/t⌋₊
    0 < (k:ℝ) ∧ (k:ℝ)*t ≤ L ∧ t ≤ L/k ∧ L/k ≤ t+1 := by
  intro k
  have ha : (k:ℝ)*t ≤ L :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg ((by positivity : 0 ≤ t*(t+1)).trans hL) ht.le))
  have hb : L < ((k:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (L/t))
  have he : t < k := lt_of_mul_lt_mul_right (by linarith only [hL,hb] :
    t*t < (k:ℝ)*t) ht.le
  have hk := ht.trans he
  exact ⟨hk,ha,(le_div_iff₀ hk).mpr ((mul_comm _ _).trans_le ha),
    (div_le_iff₀ hk).mpr (by linarith only [he,hb])⟩

theorem log_cost :
    ∀ᶠ N : ℝ in atTop, 2 ≤ N ∧ 1 ≤ Real.log N ∧ Real.log N ^ 2 ≤ N/4 := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) zero_lt_one).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with N hn hl hh
  simp only [Real.rpow_natCast,Real.rpow_one] at hh
  exact ⟨hn,hl,by linarith only [(div_le_iff₀ (by linarith only [hn] : 0 < N)).mp hh]⟩

def span (N A : ℝ) := 99/100*A - Real.log N/100
def count (N A θ : ℝ) := ⌊span N A/(θ*Real.log N)⌋₊
def step (N A θ : ℝ) := span N A/count N A θ

structure Fit (N A θ : ℝ) : Prop where
  positive : 1 < N
  low : N ≤ A
  high : A ≤ 2*N
  power : 0 < θ
  power_le : θ ≤ 1
  blocks : 0 < (count N A θ:ℝ)
  duration : (count N A θ:ℝ) ≤ 2/θ*(N/Real.log N)
  step_lo : θ*Real.log N ≤ step N A θ
  step_hi : step N A θ ≤ θ*Real.log N+1

theorem fits (hθ : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → A ≤ 2*N → Fit N A θ := by
  filter_upwards [log_cost] with N hN
  obtain ⟨hn,hl,hs⟩ := hN
  intro A ha ha'
  have hl' := zero_lt_one.trans_le hl
  have hh := mul_le_of_le_one_left hl'.le hu
  have h₀ := pow_le_pow_left₀ (mul_pos hθ hl').le hh 2
  have he : (θ*Real.log N)*(θ*Real.log N+1) ≤ span N A := by
    unfold span
    nlinarith only [hh,h₀,hs,ha,hn,le_self_pow₀ hl (by decide : 2 ≠ 0)]
  obtain ⟨hk,hb,h₁,h₂⟩ := round_step (mul_pos hθ hl') he
  refine ⟨by linarith only [hn],ha,ha',hθ,hu,hk,?_,h₁,h₂⟩
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hθ hl')]
  exact hb.trans (by unfold span;linarith only [ha',hl,hn])

end Critical.Tangent.Radii
