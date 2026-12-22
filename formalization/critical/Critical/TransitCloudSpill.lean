import Critical.TransitCloudScatter
import Critical.SeedPacking

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance transitCloudSpillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000


namespace Cloud
variable {β N τ R : ℝ} {s : Setup β}
  {r : Mesh s N τ} {k i J d T : ℕ} {F : ℕ → C(UnitTorus,ℝ)}

/-- Local sparsity survives a bounded number of extra grid levels.
The number of possible earlier levels is enlarged independently of
the microscopic cutoff and of the choice of window exponent. -/
theorem CompactPast.spill (h : CompactPast r F i J d N)
    (hi : i < r.k) (hs : k ≤ i+T) (hw : (N^2+1)*Real.sqrt (r.t (i+1)) ≤ 1) :
    CompactPast r F k ((2*(2^T+2)+1)^4*J+T) d N := by
  classical
  intro j hj hj' x
  rcases le_total j i with he|he
  · obtain ⟨t,htt,ht⟩ := h j he hj' x
    exact ⟨t,htt.trans ((Nat.le_mul_of_pos_left J (by positivity)).trans (Nat.le_add_right _ _)),ht⟩
  let w := (N^2+1)*Real.sqrt (r.t (i+1))
  have hw' : 0 < w := mul_pos (by positivity) (Real.sqrt_pos.mpr (r.pos _))
  obtain ⟨p⟩ := cover hw'
  let a := (2:ℝ)^T
  let V := Finset.univ.filter (fun u => x ∈ Metric.ball (p.center u) ((a+2)*w))
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hc : V.card ≤ (2*(2^T+2)+1)^4 := by
    have hu := p.overlap hw' hw (show 0 < a+2 by linarith only [ha]) x
    simp only [Set.indicator,Finset.sum_boole] at hu
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    exact hu
  have ht : r.t (j+1) ≤ a^2*r.t (i+1) := by
    have step {l : ℕ} (hl : i ≤ l) (hu : l < r.k) :
        r.t (l+1) ≤ (2:ℝ)^(l-i)*r.t (i+1) := by
      induction hl with
      | refl => simp
      | @step l h ih =>
        rw [Nat.succ_sub h,pow_succ',mul_assoc]
        exact ((r.step (l+1) hu).2.trans (mul_le_mul_of_nonneg_right
          (by linarith only [s.step,s.small] : 1+s.g ≤ 2) (r.pos _).le)).trans
            (mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hu)) (by norm_num))
    refine (step he hj').trans (mul_le_mul_of_nonneg_right ?_ (r.pos _).le)
    exact (pow_le_pow_right₀ (by norm_num) (by omega : j-i ≤ T)).trans
      (le_self_pow₀ ha (by decide))
  have hv : (N^2+1)*Real.sqrt (r.t (j+1)) ≤ a*w := by
    unfold w
    rw [mul_left_comm a]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.sqrt_sq (show 0 ≤ a from zero_le_one.trans ha),← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt ht
  choose t hcard ht' using fun u => h i le_rfl hi (p.center u)
  refine ⟨(V.biUnion t) ∪ Finset.Ico i j,?_,?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum (fun u (_ : u ∈ V) => hcard u))).trans ?_
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc
    rw [Nat.card_Ico]
    omega
  intro l hl hscale y hy hz
  rcases lt_or_ge l i with hl'|hl'
  · refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨p.label y,?_,?_⟩))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
      rw [dist_comm] at hy
      exact (dist_triangle _ y _).trans_lt (lt_of_le_of_lt (add_le_add (hy.trans hv) (p.near y))
        (by linarith only [hw']))
    exact ht' _ l hl' ((r.increasing (Nat.succ_le_succ he) hj').trans hscale) y (p.near y) hz
  exact Finset.mem_union.mpr (.inr (Finset.mem_Ico.mpr ⟨hl',hl⟩))

end Cloud
end Critical.Shield.Method
