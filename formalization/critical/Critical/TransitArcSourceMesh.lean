import Critical.TransitArcOriginMesh

noncomputable section
namespace Critical.Tangent.Cubic
open Set
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F U W : ℕ → ℝ → E} {D G : ℝ → ℝ} {i j : ℕ} {r t : ℝ}

omit [NormedSpace ℝ E] in
theorem jumps_difference (tick : ℕ → ℝ) (Y U : ℕ → ℝ → E) (i j : ℕ) :
    jumps tick (fun n t => Y n t - U n t) i j ≤ jumps tick Y i j + jumps tick U i j := by
  rw [jumps,jumps,jumps,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

theorem mesh_subtract (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (hd : ∀ x, HasDerivAt D (G x) x)
    (hf : ∀ l ∈ Icc i j, ∀ x ∈ Icc (tick l) (tick (l+1)), x ∈ Icc r t →
      HasDerivAt (Y l) (F l x) x ∧ HasDerivAt (U l) (W l x) x ∧ ‖F l x - W l x‖ ≤ G x) :
    ‖Y j t - Y i r‖ ≤ D t - D r + (jumps tick Y i j + jumps tick U i j) +
      (‖U j t‖ + ‖U i r‖) := by
  have he := mesh_price (Y:=fun n x => Y n x - U n x) (F:=fun n x => F n x - W n x)
    hm hi hj hs hn hd (fun l hl x hx hx' => by
      obtain ⟨hy,hu,h⟩ := hf l hl x hx hx'
      exact ⟨hy.sub hu,h⟩)
  rw [sub_sub_sub_comm] at he
  have hh := norm_add_le (Y j t - Y i r - (U j t - U i r)) (U j t - U i r)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add (he.trans (add_le_add le_rfl (jumps_difference _ _ _ _ _)))
    (norm_sub_le _ _))

end Critical.Tangent.Cubic
