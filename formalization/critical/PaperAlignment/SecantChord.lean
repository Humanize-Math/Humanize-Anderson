import Critical.AlarmBridgeCurve
import Critical.LoopDet

/-! The segment in determinant and kinetic coordinates, with arbitrary
physical endpoints in a common strip. No dyadic restriction on L. -/
noncomputable section
namespace Critical.Trajectory.Body.Link.Chord
open Set Filter Topology Lifts FixedMass Modes
set_option maxHeartbeats 365000

variable {N L β J D U M c y : ℝ} {a : MatrixData} {p z : Body}

def clockAt (p z : Body) (t : ℝ) :=
  (clock p) + t * ((clock z) - (clock p))

def mat (p z : Body) (t : ℝ) :=
  (kinetic p) + t • ((kinetic z)-(kinetic p))

def atMass (p z : Body) (w : ℝ × ℝ) :=
  point (clockAt p z w.1) (mat p z w.1) w.2

structure Ends (β D : ℝ) (L : ℝ) (p z : Body) : Prop where
  pos : 0 < L
  left : |(clock p)/L-1| ≤ 2*β/1000
  right : |(clock z)/L-1| ≤ 2*β/1000
  first : ‖(kinetic p)‖ ≤ D/L
  last : ‖(kinetic z)‖ ≤ D/L

namespace Ends
variable (h : Ends β D L p z) {w : Window D M L}
    {t : ℝ} (ht : t ∈ Icc 0 1)

include h ht in
theorem time_close : |clockAt p z t/L-1| ≤ 2*β/1000 := by
  let l₀ := (clock p)/L-1
  let R := (clock z)/L-1
  have he : clockAt p z t/L-1 = (1-t)*l₀+t*R := by
    unfold l₀ R clockAt
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.left (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.right ht.1)).trans_eq (by ring)

include h ht in
theorem matrix_close : ‖mat p z t‖ ≤ D/L := by
  have he : mat p z t = (1-t) • (kinetic p) + t • (kinetic z) := by
    rw [mat,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.first (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.last ht.1)).trans_eq (by ring)

include h in
theorem continuous (hb : β ≤ 1) (S : Set (ℝ × ℝ)) (hs : ∀ a ∈ S, a.1 ∈ Icc 0 1) :
    ContinuousOn (atMass p z) S := by
  have hc : Continuous (fun w : ℝ × ℝ => mat p z w.1) := by unfold mat; fun_prop
  have hy : Continuous (fun w : ℝ × ℝ => clockAt p z w.1) := by unfold clockAt; fun_prop
  have hp (w) (hw : w ∈ S) : clockAt p z w.1 ≠ 0 :=
    (lt_of_lt_of_le (by have := h.pos; positivity) (clock_range hb (h.pos)
      (h.time_close (hs _ hw))).1).ne'
  exact continuous_snd.continuousOn.prodMk (((continuousOn_const.mul
    (root_cont.comp hc).continuousOn).div hy.continuousOn hp).sqrt.prodMk hc.continuousOn)

include h in
theorem safe (w : Window D M L) (hb : β ≤ 1) (hm : 0 < M) (hj : M < J)
    (u : ℝ × ℝ) (hu : u ∈ Secant.Mass.rectangle (1-width M L) (1+width M L)) :
    Safe β J L (atMass p z u) :=
  w.safe hb hm hj (h.time_close hu.1) (h.matrix_close hu.1) hu.2

include h in
theorem actual_clock (w : Window D M L) (hb : β ≤ 1) (t c : ℝ) (ht : t ∈ Icc 0 1) :
    clock (atMass p z (t,c)) = clockAt p z t :=
  clock_value (lt_of_lt_of_le (by have := h.pos; positivity)
    (clock_range hb (h.pos) (h.time_close ht)).1)
    (lt_trans (by norm_num) (w.close _ (h.matrix_close ht)).1)

end Ends

theorem reconstruct (z : Body) (c : ℝ) (hp : 0 < clock z) (hg : 0 < z.2.1) :
    point (clock z) (kinetic z) c = (c,z.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change Real.sqrt _ = _
  have he : clock z = 2*Real.pi^2/z.2.1^2 * root (kinetic z) := rfl
  rw [show 2*Real.pi^2 * root (kinetic z) / clock z = z.2.1^2 by
    rw [div_eq_iff hp.ne',he]
    field_simp, Real.sqrt_sq hg.le]

theorem curve_left (hp : 0 < (clock p)) (hg : 0 < p.2.1) :
    atMass p z (0,c) = (c,p.2) := by
  simpa only [atMass,clockAt,mat,zero_smul,zero_mul,add_zero] using reconstruct p c hp hg

theorem curve_right (hz : 0 < (clock z)) (hg : 0 < z.2.1) :
    atMass p z (1,c) = (c,z.2) := by
  simpa only [atMass,clockAt,mat,one_smul,one_mul,add_sub_cancel,add_sub_cancel_left] using reconstruct z c hz hg

end Critical.Trajectory.Body.Link.Chord
