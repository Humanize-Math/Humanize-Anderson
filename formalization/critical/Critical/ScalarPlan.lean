import Critical.ReadoutLocal
import Critical.ScalarMesh

/-! Synchronize the constants of §14 with those of the actual
insertion rule. The observation mesh stops inside the same time interval
for every sample, independently of the Bernoulli parameter. -/
noncomputable section
namespace Critical.Readout.LocalPlan
open PAM4D FixedMass MeasureTheory Readout Modes Seed Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {c : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (i : ℕ)

def linked : LocalPlan c :=
  { d with loss := q.setup.loss, δ := q.δ, gap := q.pos, C := q.setup.C, large := q.setup.large }

theorem price :
    d.sigma i ≤ 1 ∧ (d.sigma i)⁻¹^2 ≤ Real.exp (4*scale i) := by
  have ht := d.time_pos
  have hn := scale_pos i
  constructor
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [sigma,← Real.exp_neg,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  have h : 10*d.t ≤ 4 := by
    unfold t Critical.Budget.tau
    linarith only [d.upper]
  linarith only [mul_le_mul_of_nonneg_right h hn.le]

theorem separated : ∀ᶠ i in Filter.atTop, d.s.r i = Real.exp (-d.s.b*scale i) := by
  filter_upwards [Critical.Readout.separated d.s.intermediate] with j hj
  exact if_pos hj

theorem stop {L B : ℝ} {a : Cutoff} (r : Mesh q.setup (scale i) (micro L B a))
    (hl : 0 ≤ L) (hb : 0 < B) (hi : scale i ≤ a.length)
    (hs : d.s.r i = Real.exp (-d.s.b*scale i)) :
    ∃ m < r.k, (r.t m ≤ (d.s.r i)^2 ∧ (d.s.r i)^2 ≤ (1+10*q.δ/2)*r.t m) ∧
      (r.t r.k ≤ (d.s.d i)^2 ∧ (d.s.d i)^2 ≤ (1+10*q.δ/2)*r.t r.k) := by
  obtain ⟨m,hm,hu,hv⟩ := r.read_stop hl hb (scale_pos i) hi d.s.intermediate d.upper
  rw [hs]
  refine ⟨m,hm,⟨hu,hv⟩,?_⟩
  rw [d.s.cap_eq,r.stop]
  exact ⟨le_rfl,le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [q.pos])⟩

end Critical.Readout.LocalPlan
