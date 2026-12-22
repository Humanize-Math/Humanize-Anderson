import Critical.ScoreBank

/-! Any weak limit of missed low-energy vectors is small. The radius
of every pulse is fixed in advance and its heat time is chosen from a
countable sequence, so limits are needed only at fixed tests. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {B δ H : ℝ} {hb : 0 ≤ B} {d : Direct.List} {b : ℕ → Window}
  {p : ∀ n, Ray (b n) (4/3*δ)} {e : EuclideanRealL2}

structure Misses (hb : 0 ≤ B) (d : Direct.List) (p : ∀ n, Ray (b n) (4/3*δ))
    (H : ℝ) : Prop where
  positive : 0 < δ
  width : ∀ n, (b n).width ≤ B*Real.sqrt (b n).t
  inside : ∀ n, (b n).width ≤ (b n).radius
  centered : ∀ n, (p n).y = (b n).z
  lower : ∀ n, Screen.Lower (b n).a (Screen.form (b n).A) (b n).t δ
  missed : ∀ n, scoreAt (b n) (p n).y ≤ 2*H
  member : expanding hb d b

namespace Misses

theorem sub (x : Misses hb d p H) {r : ℕ → ℕ} (hr : StrictMono r) :
    Misses (b := b ∘ r) hb d (fun n => p (r n)) H :=
  ⟨x.positive,fun n => x.width (r n),fun n => x.inside (r n),fun n => x.centered (r n),
    fun n => x.lower (r n),fun n => x.missed (r n),fun i j => hr.tendsto_atTop.eventually (x.member i j)⟩

theorem test (x : Misses hb d p H) (h : Rays p e) (i : ℕ) :
    |⟪(d.probe i).asLp,e⟫_ℝ| ≤ Real.sqrt (8*δ*(2*H+1))*‖(d.probe i).asLp‖ := by
  let k := cut B (d.probe i)
  have he : ⟪k.asLp,e⟫_ℝ = ⟪(d.probe i).asLp,e⟫_ℝ :=
    tendsto_nhds_unique_of_eventuallyEq (h.weak k.asLp) (h.weak (d.probe i).asLp)
      (.of_forall fun n => cut_pair hb (p n) (x.width n) (d.probe i))
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cut_norm B (d.probe i)) (Real.sqrt_nonneg _))
  by_cases hk : ∃ y, k.value y ≠ 0
  · have hh : Tendsto (fun j : ℕ =>
        Real.sqrt (8*δ*(2*H+1))*‖k.asLp‖ + (issue hb (d.probe i) j).γ * TestingScale.energy k)
        atTop (𝓝 (Real.sqrt (8*δ*(2*H+1))*‖k.asLp‖)) := by
      simpa only [zero_mul,add_zero] using
        ((issue_time hb (d.probe i)).mul_const (TestingScale.energy k)).const_add
          (Real.sqrt (8*δ*(2*H+1))*‖k.asLp‖)
    refine ge_of_tendsto hh (.of_forall fun j => ?_)
    let v := issue hb (d.probe i) j
    let r := Direct.cleanScale h.period
    have hw : Tendsto (fun n => Real.sqrt (b n).t * v.δ) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,zero_mul] using r.vanishing.sqrt.mul_const v.δ
    refine le_of_tendsto (h.weak k.asLp).abs ?_
    filter_upwards [x.member i j,hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_support_subset_rareCenteredOpenCell h.period k,r.ready k] with n hn hr hs hu
    obtain ⟨q,hq,_,_,he'⟩ := hu
    exact source_overlap (b n) v k x.positive (x.lower n) (p n) (x.inside n) (x.centered n)
      (x.missed n) hn (issue_source hb (d.probe i) j hk) hr hs q hq he'
  · push_neg at hk
    have hz : k.asLp = 0 := by
      apply Lp.ext
      filter_upwards [asLp_coe k,Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))] with y hy hy'
      exact (hy.trans (hk y)).trans hy'.symm
    change |⟪k.asLp,e⟫_ℝ| ≤ _ * ‖k.asLp‖
    simp [hz]

theorem norm_le (x : Misses hb d p H) (h : Rays p e) : ‖e‖ ≤ Real.sqrt (8*δ*(2*H+1)) := by
  let C := Real.sqrt (8*δ*(2*H+1))
  have hc : IsClosed {f : EuclideanRealL2 | |⟪f,e⟫_ℝ| ≤ C * ‖f‖} :=
    isClosed_le (continuous_id.inner continuous_const).abs (continuous_const.mul continuous_norm)
  have he : |⟪e,e⟫_ℝ| ≤ C * ‖e‖ := by
    refine closure_minimal ?_ hc (d.dense e)
    rintro _ ⟨i,rfl⟩
    exact x.test h i
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at he
  rcases (norm_nonneg e).eq_or_lt with hh|hh
  · rw [←hh]; apply Real.sqrt_nonneg
  exact le_of_mul_le_mul_right he hh

end Misses

end Critical.Shield.Alarm.Selection

