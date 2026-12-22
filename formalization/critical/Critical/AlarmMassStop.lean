import Critical.AlarmMassPartial

/-! Continuation on the provisional bounded interval for the
rescaled variance. At a first contact the integral up to contact
already controls the inverse variance strictly. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Run
open Set Finset MeasureTheory
set_option maxHeartbeats 850000

variable {A q H L K c M : ℝ} (r : Run A q)

theorem protect (hA : 0 < A) (hc : 0 < c) (hL : 0 < L)
    (ht : r.time r.n - r.time 0 ≤ 2*L) (hn : (r.n:ℝ) ≤ K*L)
    (hM : 0 < M) (hM' : M ≤ 1) (hu : c+(5+K)*H ≤ q)
    (hm : A/M+A/c^2*((5+K)*H) < A/q+r.time 0-r.time r.n)
    (h₀ : |r.start 0-q| ≤ H)
    (hj : ∀ i < r.n, r.stop i ≤ 1 → r.jump i ≤ H/L)
    (hr : ∀ i < r.n, ∀ t ∈ Icc (r.time i) (r.time (i+1)),
      r.B i t ≤ M → |r.E i t| ≤ r.envelope H L t) :
    ∀ i < r.n, ∀ t ∈ Icc (r.time i) (r.time (i+1)), r.B i t < M := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hp (j : ℕ) (h : j < i) : r.jump j ≤ H/L := by
      have hh := h.trans hi
      have hv : r.stop j < M := ih j h hh _ (right_mem_Icc.mpr (r.smooth j hh).ordered)
      exact hj _ hh (hv.le.trans hM')
    have he (j : ℕ) (h : j < i) (t : ℝ) (ht : t ∈ Icc (r.time j) (r.time (j+1))) :
        |r.E j t| ≤ r.envelope H L t :=
      hr j (h.trans hi) t ht (ih j h (h.trans hi) t ht).le
    let S := Icc (r.time i) (r.time (i+1)) ∩ (r.B i) ⁻¹' Ici M
    have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
      ((r.smooth i hi).cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    intro t ht'
    apply lt_of_not_ge
    intro hb
    obtain ⟨x,⟨hx,hx'⟩,hmin⟩ := hs.exists_isLeast ⟨t,ht',hb⟩
    change M ≤ r.B i x at hx'
    have hz : r.spent i + r.part i x ≤ (5+K)*H := by
      refine r.through_part hi hx hL ht hn h₀ hp he ?_
      intro u hu
      have hx₀ : u ∈ Icc (r.time i) (r.time (i+1)) := ⟨hu.1.le,hu.2.le.trans hx.2⟩
      exact hr _ hi u hx₀ (le_of_not_gt fun hh =>
        (not_le_of_gt hu.2) (hmin (show u ∈ S from ⟨hx₀,hh.le⟩)))
    have hh := (r.part_clock hi hx hA hc (by linarith only [hu,hz])).2
    have ht₀ := hx.2.trans (r.before_last hi)
    have h₁ := div_le_div_of_nonneg_left hA.le hM hx'
    have h₂ := mul_le_mul_of_nonneg_left hz (div_nonneg hA.le (sq_nonneg c))
    linarith only [hh,ht₀,h₁,h₂,hm]

end Critical.Shield.Alarm.Mass.Run
