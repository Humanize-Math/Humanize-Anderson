import Critical.LoopProfile

/-! Existence, uniqueness and a quantitative bound for the
finite part in the time representation, including noninteger
cutoffs and arbitrary changes of the microscopic time. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

namespace Profile

theorem finite (h : Profile f K) :
    ∃ B : ℝ, ∀ T ≥ 1, |triangle f T - (Real.log T + B)| ≤ 2*K/T := by
  let a (n : ℕ) := (n:ℝ)+1
  have ha : Tendsto a atTop atTop := 
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n => K / a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hc : CauchySeq (fun n => mainPart f (a n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨n,fun m hm l hl => ?_⟩
    have hh (i : ℕ) (hi : n ≤ i) : dist (mainPart f (a i)) (mainPart f (a n)) < ε/2 := by
      rw [Real.dist_eq]
      exact (h.difference (show 1 ≤ a n by unfold a; simp)
        (show a n ≤ a i by unfold a; gcongr)).trans_lt (hn n le_rfl)
    exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (hh m hm) (hh l hl)).trans_eq
      (add_halves ε))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b+(1-Real.log 2),fun T hT => ?_⟩
  have hd : |b - mainPart f T| ≤ K/T := by
    apply le_of_tendsto ((hb.sub_const (mainPart f T)).abs)
    filter_upwards [ha.eventually (eventually_ge_atTop T)] with i hi
    exact h.difference hT hi
  rw [abs_sub_comm] at hd
  unfold triangle
  rw [← add_assoc,add_sub_add_comm,← sub_sub,show 2*K/T = K/T + K/T by ring]
  exact (abs_add_le _ _).trans (add_le_add hd (h.second hT))

theorem asymptotic (h : Profile f K) :
    ∃ B : ℝ, (Tendsto (fun T => triangle f T - Real.log T) atTop (𝓝 B)) ∧
      ∀ T ≥ 1, |triangle f T - (Real.log T+B)| ≤ 2*K/T := by
  obtain ⟨B,hB⟩ := h.finite
  refine ⟨B,Metric.tendsto_nhds.mpr ?_,hB⟩
  intro ε hε
  have hz : Tendsto (fun t : ℝ => 2*K/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (gt_mem_nhds hε)] with T ht he
  rw [Real.dist_eq,sub_sub]
  exact (hB T ht).trans_lt he

theorem stability (h : Profile f K) :
    ∃ B : ℝ, ∀ T ≥ 1, ∀ (g : ℝ → ℝ) (D : ℝ),
      IntervalIntegrable g volume 0 (2*T) → (∀ t ∈ Ioc 0 (2*T), |g t - f t| ≤ D) →
      |triangle g T - (Real.log T+B)| ≤ 2*D*T + 2*K/T := by
  obtain ⟨B,hB⟩ := h.finite
  refine ⟨B,fun T ht g D hg hd => ?_⟩
  have hp := zero_lt_one.trans_le ht
  exact (abs_sub_le _ (triangle f T) _).trans
    (add_le_add (triangle_compare hp hg (h.local_int _ (by positivity)) hd) (hB T ht))

end Profile
end Critical.TwoLoop.Return
