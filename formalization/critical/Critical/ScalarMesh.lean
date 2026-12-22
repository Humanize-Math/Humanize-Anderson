import Critical.SeedTests

/-! The observation point is the lower mesh endpoint of the cell
containing the desired squared radius. In particular every level of
the prefix has the sharper activation exponent. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Readout Modes Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {β N v L B : ℝ} {i : Cutoff} {s : Setup β}
    (r : Mesh s N (micro L B i))

theorem Mesh.read_stop (hl : 0 ≤ L) (hb : 0 < B) (hN : 0 < N)
    (hi : N ≤ i.length) (hv : β < v) (hu : v ≤ 1) :
    ∃ m < r.k, r.t m ≤ Real.exp (-v*N)^2 ∧
      Real.exp (-v*N)^2 ≤ (1+10*s.δ/2)*r.t m := by
  have he : Real.exp (-v*N)^2 = Real.exp (-2*v*N) := by
    rw [sq,← Real.exp_add,show -v*N + -v*N = -2*v*N by ring]
  have hs : r.t 0 ≤ Real.exp (-v*N)^2 := by
    rw [r.start,he]
    exact micro_top hl hb hu hN.le hi
  have ht : Real.exp (-v*N)^2 < r.t r.k := by
    rw [r.stop,he,Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith only [hv]) hN
  obtain ⟨m,hm,h₁,h₂⟩ := locate hs ht
  exact ⟨m,hm,h₁,h₂.le.trans (r.drift m hm).2⟩

theorem earlier_radius {j m : ℕ} (hj : j < m) (hm : m ≤ r.k)
    (hr : r.t m ≤ Real.exp (-v*N)^2) (hv : β ≤ v) (hN : 0 ≤ N)
    (a : ActiveRadius β N) (ha : a.w^2 = r.t (j+1)) :
    ∃ y : ActiveRadius v N, y.w^2 = r.t (j+1) ∧ y.p = a.p := by
  have hw : a.w ≤ Real.exp (-v*N) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    exact ha.trans_le ((r.increasing hj hm).trans hr)
  have he := mul_le_mul_of_nonneg_right hv hN
  refine ⟨{ a with
    defect := a.defect.trans (by linarith only [hv])
    radius := ⟨a.radius.1,hw⟩
    location := le_trans (by linarith only [he]) a.location },ha,rfl⟩

end Critical.Seed
