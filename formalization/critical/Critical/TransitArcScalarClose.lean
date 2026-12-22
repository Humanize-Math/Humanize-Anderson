import Critical.FastClose
import Critical.TransitArcScalarRate

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 320000

variable {N W D C H A b v b₀ v₀ : ℝ} {a L : Kinetic} {x y u w : Fast}

def scalarClock (N : ℝ) (a L : Kinetic) (b v : ℝ) :=
  Tangent.Cubic.Feed.Scalar.clock N (leading a) (leadingMark a L) b v

theorem Close.project (h : Close x u a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) (hb : 0 < b) :
    ‖N • tangent x u - (scalarClock N a L b v * W,W • L)‖ ≤ C*(1+H)*A*W := by
  obtain ⟨hl,hr⟩ := h.transfer (K:=C*(1+H)) (ε:=A) hc hn hw hb le_rfl
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  refine max_le ?_ hr
  unfold scalarClock Tangent.Cubic.Feed.Scalar.clock
  rw [div_mul_eq_mul_div]
  rw [← mul_div_assoc] at hl
  exact hl

theorem compare_clock (h₀ : Close x u a L b₀ v₀ W N D A H)
    (h₁ : Close y w a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) (hb₀ : 0 < b₀) (hb : 0 < b)
    (ht : |scalarClock N a L b v - scalarClock N a L b₀ v₀| ≤ A/64) :
    ‖N • tangent y w - N • tangent x u‖ ≤ (2*C*(1+H)+1)*A*W := by
  let f (z : ℝ) : Fast := (z*W,W • L)
  let t := scalarClock N a L b v
  let r := scalarClock N a L b₀ v₀
  have ha := (abs_nonneg _).trans h₀.mass
  have he : ‖f t-f r‖ ≤ A*W := by
    simp only [f,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs,
      ← sub_mul,abs_mul,abs_of_nonneg hw]
    exact max_le (mul_le_mul_of_nonneg_right (ht.trans
      (div_le_self ha (by norm_num))) hw) (mul_nonneg ha hw)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f t) _).trans ?_
  have hu : ‖f r - N • tangent x u‖ ≤ C*(1+H)*A*W := by
    rw [norm_sub_rev]
    exact h₀.project hc hn hw hb₀
  exact (add_le_add (h₁.project hc hn hw hb)
    ((norm_sub_le_norm_sub_add_norm_sub _ (f r) _).trans (add_le_add he hu))).trans_eq (by ring)

end Critical.LinearFlow.Meter
