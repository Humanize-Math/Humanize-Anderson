import Critical.ScalarMesh

/-! The two short radii of Section 13 occur on the same deterministic
mesh. Their order follows from the strict upper endpoint in locate. -/
noncomputable section
namespace Critical.Seed.Mesh
open Filter Topology
set_option maxHeartbeats 320000

variable {β N L B v : ℝ} {a : Setup β} {i : Cutoff}
  (r : Mesh a N (micro L B i))

def Holds (w : ℝ) (k : ℕ) : Prop :=
  k < r.k ∧ r.t k ≤ w^2 ∧ w^2 < r.t (k+1)

theorem short_top (hv : β < v) :
    ∀ᶠ n : ℝ in atTop, n^(1/50:ℝ) * Real.exp (-v*n) < Real.exp (-β*n) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/50:ℝ) (v-β) (sub_pos.mpr hv)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change n^(1/50:ℝ) * Real.exp (-(v-β)*n) < 1 at hn
  rw [← div_lt_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
  rwa [show -v*n - -β*n = -(v-β)*n by ring]

theorem short_both (hl : 0 ≤ L) (hb : 0 < B) (hN : 1 ≤ N) (hi : N ≤ i.length)
    (hu : v ≤ 1) (ht : N^(1/50:ℝ) * Real.exp (-v*N) < Real.exp (-β*N)) :
    ∃ k l, k ≤ l ∧ r.Holds (Real.exp (-v*N)) k ∧
      r.Holds (N^(1/50:ℝ)*Real.exp (-v*N)) l := by
  have he (x : ℝ) : Real.exp (-x*N)^2 = Real.exp (-2*x*N) := by
    rw [sq,← Real.exp_add,show -x*N + -x*N = -2*x*N by ring]
  have hs : r.t 0 ≤ Real.exp (-v*N)^2 := by
    rw [r.start,he]
    exact micro_top hl hb hu (zero_le_one.trans hN) hi
  have hd : Real.exp (-v*N)^2 ≤ (N^(1/50:ℝ)*Real.exp (-v*N))^2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le
      (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hN (by norm_num))) 2
  have ht' : (N^(1/50:ℝ)*Real.exp (-v*N))^2 < r.t r.k := by
    rw [r.stop,← he]
    exact pow_lt_pow_left₀ ht (by positivity) (by decide)
  obtain ⟨k,hk,h₁,h₂⟩ := locate hs (hd.trans_lt ht')
  obtain ⟨l,hl',h₃,h₄⟩ := locate (hs.trans hd) ht'
  exact ⟨k,l,le_of_not_gt fun hf => (not_lt.mpr ((r.increasing hf hk.le).trans (h₁.trans hd))) h₄,
    ⟨hk,h₁,h₂⟩,hl',h₃,h₄⟩

end Critical.Seed.Mesh
