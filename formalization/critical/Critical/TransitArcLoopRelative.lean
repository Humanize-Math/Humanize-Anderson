import Critical.TransitArcLoopGrowth

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y : ℝ} {A : ℝ → ℝ}

def relativeJumps (tick : ℕ → ℝ) (Y : ℕ → ℝ → E) (i j : ℕ) (A : ℝ → ℝ) :=
  ∑ l ∈ Finset.Ico i j, ‖Y (l+1) (tick (l+1)) - Y l (tick (l+1))‖ / A (tick (l+1))

structure Rising (A : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < A t
  rate : Monotone (fun t => A t / Real.exp t)

theorem Rising.transfer (h : Rising A) {x z : ℝ} (hx : x ≤ z) :
    A x ≤ A z / Real.exp z * Real.exp x :=
  (div_le_iff₀ (Real.exp_pos _)).mp (h.rate hx)

theorem Rising.mono (h : Rising A) : Monotone A := by
  intro x z hx
  refine (h.transfer hx).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (h.pos _).le

omit [NormedSpace ℝ E] in
theorem Rising.jumps (h : Rising A) (hm : Monotone tick)
    (hs : relativeJumps tick Y i j A ≤ 1/4) {n : ℕ} {t : ℝ} (hn : n ≤ j)
    (ht : tick n ≤ t) :
    Cubic.jumps tick Y i n ≤ A t/4 := by
  have he : relativeJumps tick Y i n A ≤ relativeJumps tick Y i j A :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hn)
      (fun _ _ _ => div_nonneg (norm_nonneg _) (h.pos _).le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (he.trans hs) (h.pos t).le).trans_eq (by ring))
  rw [relativeJumps,Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hu := h.mono ((hm (show l+1 ≤ n from (Finset.mem_Ico.mp hl).2)).trans ht)
  exact (div_mul_cancel₀ _ (h.pos (tick (l+1))).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hu (div_nonneg (norm_nonneg _) (h.pos _).le))

theorem Rising.control (h : Rising A) (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1)))
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => ‖F n u‖ ≤ A u/4 + ‖Y n u‖/4))
    (h₀ : ‖Y i r‖ ≤ A r/4) (hs : relativeJumps tick Y i j A ≤ 1/4) :
    Each tick i j r y (fun n u => ‖Y n u‖ ≤ A u) := by
  intro n hn t ht hu
  let c := A t / Real.exp t
  have he (z) (hz : z ≤ t) : A z/4 ≤ c*Real.exp z/4 :=
    div_le_div_of_nonneg_right (h.transfer hz) (by norm_num)
  refine le_trans ?_ (div_mul_cancel₀ (A t) (Real.exp_pos t).ne').le
  exact mesh_growth (Y:=Y) (F:=F) hm hi ht hn.1 hu.1
    (div_nonneg (h.pos _).le (Real.exp_pos _).le)
    (fun l hl z hz hu' => hd l ⟨hl.1,hl.2.trans hn.2⟩ z hz ⟨hu'.1,hu'.2.trans hu.2⟩)
    (fun l hl z hz hu' =>
      (hf l ⟨hl.1,hl.2.trans hn.2⟩ z hz ⟨hu'.1,hu'.2.trans hu.2⟩).trans
        (add_le_add (he z hu'.2) le_rfl))
    (h₀.trans (he r hu.1)) (fun l hl z hz hu' =>
      (h.jumps hm hs (hl.2.trans hn.2) hz.1).trans (he z hu'.2))

end Critical.Tangent.Cubic.Feed
