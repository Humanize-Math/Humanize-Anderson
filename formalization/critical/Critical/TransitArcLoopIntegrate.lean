import Critical.TransitArcLoopFactor

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y A : ℝ} {M G : ℕ → ℝ → ℝ}


variable {T : E} {D g : ℝ → ℝ}

theorem rescaled_jumps (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hs : Each tick i j r y (fun n u => |M n u| ≤ 1 ∧ ‖Y n u‖ ≤ ‖T‖)) :
    jumps tick (rescaled M Y) i j ≤ 3*jumps tick Y i j +
      3*jumps tick (fun n t => M n t • T) i j := by
  rw [jumps,jumps,jumps,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
  have ht : tick (l+1) ∈ Icc r y :=
    ⟨hi.2.trans (hm (Nat.succ_le_succ hl)),(hm hu).trans hj.1⟩
  have he := hs l ⟨hl,hu.le⟩ _ (right_mem_Icc.mpr (hm (Nat.le_succ l))) ht
  have hf := hs (l+1) ⟨hl.trans (Nat.le_succ _),hu⟩ _
    (left_mem_Icc.mpr (hm (Nat.le_succ _))) ht
  exact rescaled_jump hf.1 he.1 he.2

theorem integrate (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (hd : ∀ t, HasDerivAt D (g t) t)
    (ha : A ≤ 1)
    (hs : Each tick i j r y (fun n u => |M n u| ≤ A ∧ ‖Y n u‖ ≤ ‖T‖))
    (hf : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u ∧
      HasDerivAt (M n) (G n u) u ∧ ‖F n u - G n u • Y n u‖ ≤ g u)) :
    ‖Y j y - Y i r‖ ≤ 3*(D y-D r) +
      (3*jumps tick Y i j + 3*jumps tick (fun n t => M n t • T) i j) + 6*A*‖T‖ := by
  have he := mesh_price (Y:=rescaled M Y)
    (F:=fun n u => Real.exp (-M n u) • (F n u - G n u • Y n u))
    hm hi hj hr hij (fun t => (hd t).const_mul 3) (fun n hn u hu hv => by
      obtain ⟨hy,hM,hf'⟩ := hf n hn u hu hv
      refine ⟨rescaled_deriv hy hM,?_⟩
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (negative_exp ((hs n hn u hu hv).1.trans ha)) hf'
        (norm_nonneg _) (by norm_num))
  have hu := he.trans (add_le_add le_rfl (rescaled_jumps (T:=T) hm hi hj
    (fun n hn u hu hv => ⟨(hs n hn u hu hv).1.trans ha,(hs n hn u hu hv).2⟩)))
  have hb (n u) (h : |M n u| ≤ A ∧ ‖Y n u‖ ≤ ‖T‖) :
      ‖rescaled M Y n u - Y n u‖ ≤ 3*A*‖T‖ :=
    (rescaled_error (h.1.trans ha)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h.1 (by norm_num)) h.2 (norm_nonneg _)
        (mul_nonneg (by norm_num) ((abs_nonneg _).trans h.1)))
  have h₀ := hb i r (hs i ⟨le_rfl,hij⟩ r hi (left_mem_Icc.mpr hr))
  have h₁ := hb j y (hs j ⟨hij,le_rfl⟩ y hj (right_mem_Icc.mpr hr))
  rw [norm_sub_rev] at h₁
  linarith only [hu,h₀,h₁,norm_sub_le_norm_sub_add_norm_sub (Y j y) (rescaled M Y j y) (Y i r),
    norm_sub_le_norm_sub_add_norm_sub (rescaled M Y j y) (rescaled M Y i r) (Y i r)]

end Critical.Tangent.Cubic.Feed
