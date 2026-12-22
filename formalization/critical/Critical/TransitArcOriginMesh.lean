import Critical.TangentFlowDifference
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Critical.Tangent.Cubic
open Set
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {D G : ℝ → ℝ} {i j : ℕ} {r t : ℝ}

theorem arc_price {f f' : ℝ → E} (hs : r ≤ t)
    (hf : ∀ x ∈ Icc r t, HasDerivAt f (f' x) x)
    (hd : ∀ x, HasDerivAt D (G x) x) (hb : ∀ x ∈ Icc r t, ‖f' x‖ ≤ G x) :
    ‖f t-f r‖ ≤ D t - D r := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun x => f x-f r) (f':=f') (B:=fun x => D x-D r) (B':=G)
    ?_ ?_ ?_ ?_ ?_ (right_mem_Icc.mpr hs)
  · exact fun x hx => ((hf x hx).sub_const _).continuousAt.continuousWithinAt
  · exact fun x hx => ((hf x (Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt
  · simp
  · exact fun x => (hd x).sub_const _
  · exact fun x hx => hb x (Ico_subset_Icc_self hx)

def jumps (tick : ℕ → ℝ) (Y : ℕ → ℝ → E) (i j : ℕ) :=
  ∑ l ∈ Finset.Ico i j, ‖Y (l+1) (tick (l+1)) - Y l (tick (l+1))‖

theorem mesh_price (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (hd : ∀ x, HasDerivAt D (G x) x)
    (hf : ∀ l ∈ Icc i j, ∀ x ∈ Icc (tick l) (tick (l+1)), x ∈ Icc r t →
      HasDerivAt (Y l) (F l x) x ∧ ‖F l x‖ ≤ G x) :
    ‖Y j t - Y i r‖ ≤ D t-D r + jumps tick Y i j := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    have hu := fun x hx => hf i ⟨le_rfl,le_rfl⟩ x (Icc_subset_Icc hi.1 hj.2 hx) hx
    rw [jumps,Finset.Ico_self,Finset.sum_empty,add_zero]
    exact arc_price hs (fun x hx => (hu x hx).1) hd (fun x hx => (hu x hx).2)
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have hu := ih (right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl x hx hx' => hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ x hx
        (Icc_subset_Icc le_rfl hj.1 hx'))
    have hv (x) (hx : x ∈ Icc (tick (j+1)) t) := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ x
      (Icc_subset_Icc le_rfl hj.2 hx) (Icc_subset_Icc hr le_rfl hx)
    have hw := arc_price hj.1 (fun x hx => (hv x hx).1) hd (fun x hx => (hv x hx).2)
    have hz := norm_sub_le_norm_sub_add_norm_sub (Y (j+1) t) (Y (j+1) (tick (j+1))) (Y i r)
    have ha := norm_sub_le_norm_sub_add_norm_sub
      (Y (j+1) (tick (j+1))) (Y j (tick (j+1))) (Y i r)
    unfold jumps at hu ⊢
    rw [Finset.sum_Ico_succ_top h]
    linarith only [hz,ha,hu,hw]

end Critical.Tangent.Cubic
