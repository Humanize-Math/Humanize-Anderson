import Critical.AlarmBridgeWindow
import Critical.AlarmBridgeTerminal

/-! The fast line in clock coordinates is not affine in coupling.
The physical coupling is reconstructed using the determinant of
the interpolated matrix, at every point of the line. -/
noncomputable section
namespace Critical.Trajectory.Body.Link
open Set Filter Topology Lifts FixedMass Modes
set_option maxHeartbeats 320000

variable {N β J D U M c y : ℝ} {a : MatrixData} {j : ℕ} {p z : Record.Box}

def time (j : ℕ) (p z : Record.Box) (t : ℝ) :=
  Record.Box.clock j p + t * (Record.Box.clock j z - Record.Box.clock j p)

def matrix (p z : Record.Box) (t : ℝ) :=
  p.coordinates + t • (z.coordinates-p.coordinates)

def curve (j : ℕ) (p z : Record.Box) (w : ℝ × ℝ) :=
  point (time j p z w.1) (matrix p z w.1) w.2

structure Ends (β D : ℝ) (j : ℕ) (p z : Record.Box) : Prop where
  left : |Record.Box.clock j p/scale j-1| ≤ 2*β/1000
  right : |Record.Box.clock j z/scale j-1| ≤ 2*β/1000
  first : ‖p.coordinates‖ ≤ D/scale j
  last : ‖z.coordinates‖ ≤ D/scale j

theorem ends (hd : 0 ≤ D)
    (hp : matrixCube p.matrix (D/scale j)) (hz : matrixCube z.matrix (D/scale j))
    (hl : |Record.Box.clock j p/scale j-1| ≤ 2*β/1000)
    (hr : |Record.Box.clock j z/scale j-1| ≤ 2*β/1000) :
    Ends β D j p z :=
  ⟨hl,hr,norm_kinetic (x := state j p) (div_nonneg hd (scale_pos j).le) (by rwa [state_matrix]),
    norm_kinetic (x := state j z) (div_nonneg hd (scale_pos j).le) (by rwa [state_matrix])⟩

namespace Ends
variable (h : Ends β D j p z) {w : Window D M (scale j)}
    {t : ℝ} (ht : t ∈ Icc 0 1)

include h ht in
theorem time_close : |time j p z t/scale j-1| ≤ 2*β/1000 := by
  let L := Record.Box.clock j p/scale j-1
  let R := Record.Box.clock j z/scale j-1
  have he : time j p z t/scale j-1 = (1-t)*L+t*R := by
    unfold L R time
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.left (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.right ht.1)).trans_eq (by ring)

include h ht in
theorem matrix_close : ‖matrix p z t‖ ≤ D/scale j := by
  have he : matrix p z t = (1-t) • p.coordinates + t • z.coordinates := by
    rw [matrix,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h.first (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.last ht.1)).trans_eq (by ring)

include h in
theorem continuous (hb : β ≤ 1) (S : Set (ℝ × ℝ)) (hs : ∀ a ∈ S, a.1 ∈ Icc 0 1) :
    ContinuousOn (curve j p z) S := by
  have hc : Continuous (fun w : ℝ × ℝ => matrix p z w.1) := by unfold matrix; fun_prop
  have hy : Continuous (fun w : ℝ × ℝ => time j p z w.1) := by unfold time; fun_prop
  have hp (w) (hw : w ∈ S) : time j p z w.1 ≠ 0 :=
    (lt_of_lt_of_le (by have := scale_pos j; positivity) (clock_range hb (scale_pos j)
      (h.time_close (hs _ hw))).1).ne'
  exact continuous_snd.continuousOn.prodMk (((continuousOn_const.mul
    (root_cont.comp hc).continuousOn).div hy.continuousOn hp).sqrt.prodMk hc.continuousOn)

include h in
theorem safe (w : Window D M (scale j)) (hb : β ≤ 1) (hm : 0 < M) (hj : M < J)
    (u : ℝ × ℝ) (hu : u ∈ Secant.Mass.rectangle (1-width M (scale j)) (1+width M (scale j))) :
    Safe β J (scale j) (curve j p z u) :=
  w.safe hb hm hj (h.time_close hu.1) (h.matrix_close hu.1) hu.2

include h in
theorem actual_clock (w : Window D M (scale j)) (hb : β ≤ 1) (t c : ℝ) (ht : t ∈ Icc 0 1) :
    clock (curve j p z (t,c)) = time j p z t :=
  clock_value (lt_of_lt_of_le (by have := scale_pos j; positivity)
    (clock_range hb (scale_pos j) (h.time_close ht)).1)
    (lt_trans (by norm_num) (w.close _ (h.matrix_close ht)).1)

end Ends

theorem reconstruct (z : Record.Box) (j : ℕ) (c : ℝ) (hp : 0 < Record.Box.clock j z) :
    point (Record.Box.clock j z) z.coordinates c = (c,(state j z).2) := by
  have hg : 0 < (state j z).2.1 := (z.point j 2 (by norm_num)).g_positive
  have he : Record.Box.clock j z = 2*Real.pi^2*root z.coordinates*((state j z).2.1⁻¹)^2 := by
    rw [show root z.coordinates = Real.sqrt z.matrix.det from
      congrArg (fun a : KineticMatrix => Real.sqrt a.det) (state_matrix j z)]
    exact z.clock_formula j 2 (by norm_num)
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change Real.sqrt _ = _
  rw [show 2*Real.pi^2 * root z.coordinates / Record.Box.clock j z = (state j z).2.1^2 by
    rw [div_eq_iff hp.ne',he]
    field_simp, Real.sqrt_sq hg.le]

theorem curve_left (hp : 0 < Record.Box.clock j p) :
    curve j p z (0,c) = (c,(state j p).2) := by
  simpa only [curve,time,matrix,zero_smul,zero_mul,add_zero] using reconstruct p j c hp

theorem curve_right (hz : 0 < Record.Box.clock j z) :
    curve j p z (1,c) = (c,(state j z).2) := by
  simpa only [curve,time,matrix,one_smul,one_mul,add_sub_cancel,add_sub_cancel_left] using reconstruct z j c hz

end Critical.Trajectory.Body.Link

