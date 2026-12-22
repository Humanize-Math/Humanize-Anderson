import Critical.ScoreHistory

/-! Exact norm recovery for the weak limit, without any restriction
on the size of the limiting potential. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {b : ℕ → Window} {δ α c B H J : ℝ} {e : EuclideanRealL2}
  {p : ∀ n, Ray (b n) (4/3*δ)} {x : History b δ} {hb : 0 ≤ B} {d : Direct.List}

theorem History.recover (h : Rays p e) (hd : 0 < δ)
    (l : Direct.List) (ha : 0 ≤ α) (hc : 0 ≤ c)
    (hm : ∀ i, x.Marks ha (l.probe i).asLp c)
    (hl : ∀ i, x.Light ha (l.probe i).asLp) : c * ‖e‖^2 = 1 := by
  let S := {f : EuclideanRealL2 | δ*(1-Real.sqrt c*‖f‖)^2 + 2*⟪f,e⟫_ℝ ≤ ‖e‖^2 + ‖f‖^2}
  have hs : IsClosed S := by
    apply isClosed_le
    · exact (continuous_const.mul
        ((continuous_const.sub (continuous_const.mul continuous_norm)).pow 2)).add
        (continuous_const.mul (continuous_id.inner continuous_const))
    · exact continuous_const.add (continuous_norm.pow 2)
  have he : δ*(1-Real.sqrt c*‖e‖)^2 + 2*⟪e,e⟫_ℝ ≤ ‖e‖^2 + ‖e‖^2 := by
    refine closure_minimal ?_ hs (l.dense e)
    rintro _ ⟨i,rfl⟩
    exact x.test h hd _ ha hc (hm i) (hl i)
  rw [real_inner_self_eq_norm_sq] at he
  have hh : (1-Real.sqrt c*‖e‖)^2 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hd) (sq_nonneg _)
    linarith only [he]
  have hv := (sub_eq_zero.mp (sq_eq_zero_iff.mp hh)).symm
  have ha' := congrArg (fun z : ℝ => z^2) hv
  simpa only [mul_pow,Real.sq_sqrt hc,one_pow] using ha'

theorem Misses.exclude (a : Misses hb d p H) (h : Rays p e)
    (hu : 1 ≤ J*‖e‖^2) (hj : 0 ≤ J) (hH : 0 ≤ H) (hl : J*(8*δ*(2*H+1)) < 1) : False := by
  have hd := a.positive
  have hs := pow_le_pow_left₀ (norm_nonneg _) (a.norm_le h) 2
  rw [Real.sq_sqrt (by positivity)] at hs
  exact (not_le.mpr hl) (hu.trans (mul_le_mul_of_nonneg_left hs hj))

end Critical.Shield.Alarm.Selection

