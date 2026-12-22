import Critical.TransitCloudOdds

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
local instance transitCloudScatterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000


namespace Cloud
variable {β N τ R A E : ℝ} {s : Setup β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  (r : Mesh s N τ)
  (Y : ∀ j, Fin (r.tiles j).n → Set Z)
  (k J d : ℕ)

def before (l : ℕ) (u : Fin (r.tiles l).n) :=
  if l < k then Y l u else ∅

theorem scattering_before (hr : 0 < R) (hE : 0 ≤ E)
    (hc : ∀ j < r.k, ((r.tiles j).n:ℝ) ≤ A)
    (hp : ∀ (u : ∀ j, Fin (r.tiles j).n) (t : Finset ℕ), (∀ j ∈ t, j+1 < r.k) →
      (∀ j ∈ t, j < k) → J ≤ t.card → μ.real (simultaneous (fun j => Y j (u j)) t) ≤ E) :
    μ.real {z | ¬ scattered r (before r Y k) R J z} ≤
      (r.k:ℝ)*(A*(((r.k:ℝ)*(2*R+1)^4)^J*E)) := by
  refine scattering r _ J hr hE hc ?_
  intro u t ht hj
  by_cases hall : ∀ j ∈ t, j < k
  · refine (measureReal_mono ?_).trans (hp u t ht hall hj)
    intro z hz
    refine Set.mem_iInter₂.mpr fun j h => ?_
    simpa only [before,if_pos (hall j h)] using Set.mem_iInter₂.mp hz j h
  · push_neg at hall
    obtain ⟨j,h,h'⟩ := hall
    have he : simultaneous (fun l => before r Y k l (u l)) t = ∅ := by
      refine Set.eq_empty_of_subset_empty fun z hz => ?_
      simpa only [before,if_neg (not_lt.mpr h')] using Set.mem_iInter₂.mp hz j h
    rw [he,measureReal_empty]
    exact hE

def CompactPast (F : ℕ → C(UnitTorus,ℝ)) (k J d : ℕ) (N : ℝ) : Prop :=
  ∀ j ≤ k, j < r.k → ∀ x : UnitTorus, ∃ t : Finset ℕ, t.card ≤ J ∧
    ∀ l < j, r.t (j+1) ≤ N^d*r.t (l+1) →
    ∀ y, dist y x ≤ (N^2+1)*Real.sqrt (r.t (j+1)) → F l y ≠ 0 → l ∈ t

omit [MeasurableSpace Z] in
theorem compact_before {F : ℕ → C(UnitTorus,ℝ)} {z : Z} {L : ℝ}
    (hL : 4 ≤ L)
    (hy : ∀ j y, F j y ≠ 0 → z ∈ Y j ((r.tiles j).label y))
    (hs : scattered r (before r Y k) (L^(3+d)) J z) :
    CompactPast r F k J d L := by
  classical
  intro j hj hj' x
  let u := (r.tiles j).label x
  refine ⟨_,hs j hj' u,?_⟩
  intro l hl ht y hd hF
  have he : z ∈ before r Y k l ((r.tiles l).label y) := by
    rw [before,if_pos (hl.trans_le hj)]
    exact hy l y hF
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,_,?_,he⟩
  let w := Real.sqrt (r.t (j+1))
  let v := Real.sqrt (r.t (l+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hv : 0 < v := Real.sqrt_pos.mpr (r.pos _)
  have hvw : v ≤ w := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hj')
  have h₀ : 1 ≤ L := by linarith only [hL]
  have h₁ := zero_lt_one.trans_le h₀
  have h₂ : w ≤ L^d * v := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ht.trans ?_⟩
    rw [mul_pow,Real.sq_sqrt (r.pos _).le]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ h₀) (by decide)) (r.pos _).le
  let T := L^2+1
  have hh : T + 3 ≤ L^3 := by
    unfold T
    nlinarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg L),one_le_pow₀ (n := 2) h₀,
      hL,sq_nonneg (L-4)]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
  let X := (r.tiles j).center u
  let V := (r.tiles l).center ((r.tiles l).label y)
  have hX : dist X x ≤ w := (dist_comm _ _).trans_le ((r.tiles j).near _)
  have hY : dist y V ≤ v := (r.tiles l).near _
  have hx : dist X V ≤ w+(T*w+v) :=
    (dist_triangle X x V).trans (add_le_add hX ((dist_triangle x y V).trans
      (add_le_add ((dist_comm _ _).trans_le hd) hY)))
  refine (lt_of_le_of_lt hx (show w+(T*w+v) < (T+3)*w by linarith only [hvw,hw])).trans_le ?_
  have h₃ := mul_le_mul hh h₂ hw.le (by positivity)
  rw [← mul_assoc,← pow_add] at h₃
  exact h₃

end Cloud

end Critical.Shield.Method
