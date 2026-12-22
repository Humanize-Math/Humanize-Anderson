import Critical.CapJoint
import Critical.MassLift

/-!
§7. On a segment of fast parameters use the actual terminal
measurement at a zero of the clipped function. The estimates in a
neighbourhood of such a zero are required only on paths which reach
the terminal radius in the interior.
-/
noncomputable section
namespace Critical.Secant.Mass
open Set Cap
open scoped NNReal
set_option maxHeartbeats 440000

def rectangle (l r : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc l r

def Reaches {f : ℝ → ℝ → ℝ} {l r B : ℝ}
    (p : Sweep B (Function.uncurry f) (rectangle l r)) (t x : ℝ) : Prop :=
  p.stop (t,x) = p.last ∧ p.a ((t,x),p.last) = 0 ∧
    ∀ u ∈ p.I, |p.a ((t,x),u)| < 5*B*p.q (t,x)

structure Surface (f : ℝ → ℝ → ℝ) (l r : ℝ) where
  B : ℝ
  pos : 0 < B
  order : l ≤ r
  p : Sweep B (Function.uncurry f) (rectangle l r)
  left : ∀ t ∈ Icc 0 1, p.Edge (t,l) 1
  right : ∀ t ∈ Icc 0 1, p.Edge (t,r) (-1)
  local_estimate : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, Reaches p t x →
    ∃ δ κ C : ℝ, 0 < δ ∧ 0 < κ ∧ 0 ≤ C ∧
      (∀ s ∈ Icc 0 1, |s-t| < δ → ∀ y ∈ Icc l r, |y-x| < δ →
        ∀ z ∈ Icc l r, |z-x| < δ → y ≤ z → Slope (f s) κ y z) ∧
      (∀ s ∈ Icc 0 1, |s-t| < δ → ∀ u ∈ Icc 0 1, |u-t| < δ →
        ∀ y ∈ Icc l r, |y-x| < δ → |f s y - f u y| ≤ C * |s-u|)

namespace Surface
variable {f : ℝ → ℝ → ℝ} {l r : ℝ} (h : Surface f l r)

theorem reaches {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r)
    (hz : f t x = 0) : Reaches h.p t x := by
  have hp : (t,x) ∈ rectangle l r := ⟨ht,hx⟩
  have hv : |Function.uncurry f (t,x)| ≤ h.B := by
    change |f t x| ≤ h.B
    rw [hz,abs_zero]
    exact h.pos.le
  obtain ⟨he,hf⟩ := h.p.clipped hp h.pos hv
  refine ⟨he,?_,h.p.interior hp h.pos hv⟩
  change f t x = h.p.a ((t,x),h.p.stop (t,x)) / h.p.q (t,x) at hf
  rw [he,hz] at hf
  exact (div_eq_zero_iff.mp hf.symm).resolve_right (h.p.positive _ hp).ne'

include h in
theorem strip : Strip f l r := by
  refine ⟨h.order,h.p.joint h.pos,?_,?_,?_⟩
  · intro t ht
    have hu := h.p.edge_sign (x := (t,l)) ⟨ht,left_mem_Icc.mpr h.order⟩ h.pos
      abs_one (h.left t ht)
    rw [one_mul] at hu
    exact hu
  · intro t ht
    have hu := h.p.edge_sign (x := (t,r)) ⟨ht,right_mem_Icc.mpr h.order⟩ h.pos
      (by norm_num : |(-1:ℝ)| = 1) (h.right t ht)
    rw [neg_one_mul] at hu
    exact neg_pos.mp hu
  · exact fun t ht x hx hz => h.local_estimate t ht x hx (h.reaches ht hx hz)

theorem lift :
    ∃ m : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L m) ∧
      ∀ t ∈ Icc (0:ℝ) 1, m t ∈ Ioo l r ∧ Reaches h.p t (m t) ∧
        ∀ y ∈ Icc l r, f t y = 0 → y = m t := by
  obtain ⟨m,hl,hm⟩ := h.strip.global_lift
  refine ⟨m,hl,fun t ht => ?_⟩
  obtain ⟨hi,hz,hu⟩ := hm t ht
  exact ⟨hi,h.reaches ht (Ioo_subset_Icc_self hi) hz,hu⟩

end Surface
end Critical.Secant.Mass
