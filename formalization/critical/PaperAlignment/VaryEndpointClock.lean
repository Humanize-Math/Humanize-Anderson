import Critical.LoopDet
import Critical.Window

/-! The kinetic part of the reciprocal variable at a moving terminal
cutoff. The bounds are uniform on the full C/L box. -/
noncomputable section
namespace Critical.VaryEndpoint
open Modes Filter
open scoped Topology
set_option maxHeartbeats 450000

def clock (i : Cutoff) (G : KineticMatrix) := i.y * Real.sqrt G.det

def error (u : ℝ) (i : Cutoff) (G : KineticMatrix) :=
  clock i G - (i.length + 21/32 * Real.log i.length + u)

def perturb (J : KineticMatrix) (L : ℝ) : KineticMatrix := 1 + L⁻¹ • J

theorem perturb_trace (J : KineticMatrix) {L : ℝ} (hL : 0 < L) :
    L * (perturb J L - 1).trace = J.trace := by
  rw [perturb, add_sub_cancel_left, Matrix.trace_smul, smul_eq_mul, mul_inv_cancel_left₀ hL.ne']

theorem perturb_control (J : KineticMatrix) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → matrixCube (perturb J L) (C / L) := by
  let C := ∑ i, ∑ j, |J i j|
  have h (i j : Fin 4) : |J i j| ≤ C :=
    (Finset.single_le_sum (f := fun b => |J i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a => ∑ b, |J a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨C,(abs_nonneg _).trans (h 0 0),?_⟩
  intro L hL i j
  rw [perturb, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hL), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (inv_pos.mpr hL).le

theorem root_remainder {L C : ℝ} {G : KineticMatrix}
    (hL : 0 < L) (hG : matrixCube G (C / L)) (hu : C / L ≤ 1/32) :
    |L * (Real.sqrt G.det - 1) - L * (G-1).trace / 2| ≤ 214*C^2/L := by
  have hn := (abs_nonneg _).trans (hG 0 0)
  have he := TwoLoop.Endpoint.sqrt_det_remainder (V := G-1) hn hu hG
  rw [show (1:KineticMatrix)+(G-1) = G by abel] at he
  rw [show L * (Real.sqrt G.det - 1) - L * (G-1).trace / 2 =
    L * (Real.sqrt G.det - (1 + (G-1).trace/2)) by ring, abs_mul, abs_of_pos hL]
  refine (mul_le_mul_of_nonneg_left he hL.le).trans_eq ?_
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {i : ι → Cutoff} {u : ℝ}

theorem ratio_limit (hi : Tendsto i l (Cutoff.approach u)) :
    Tendsto (fun n => (i n).y/(i n).length) l (𝓝 1) := by
  have hL := Cutoff.length_tendsto.comp hi
  have hh : Tendsto (fun n => Real.log (i n).length / (i n).length) l (𝓝 0) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp hL)
  have he := (Cutoff.tendsto_iff.mp hi).2.div_atTop hL
  have hs := ((he.add (hh.const_mul (21/32))).add
    ((tendsto_const_nhds (x := u)).div_atTop hL)).add_const 1
  simp only [mul_zero,zero_add] at hs
  refine hs.congr' (.of_forall fun n => ?_)
  have hp := (i n).length_pos
  simp only [Function.comp_apply,Cutoff.error]
  field_simp
  ring

theorem root_limit {G : ι → KineticMatrix} {C b : ℝ}
    (hL : Tendsto (fun n => (i n).length) l atTop)
    (hG : ∀ᶠ n in l, matrixCube (G n) (C / (i n).length))
    (htr : Tendsto (fun n => (i n).length * (G n - 1).trace) l (𝓝 b)) :
    Tendsto (fun n => (i n).length * (Real.sqrt (G n).det - 1)) l (𝓝 (b/2)) := by
  have hh : Tendsto (fun n => (i n).length * (Real.sqrt (G n).det - 1) -
      (i n).length * (G n - 1).trace / 2) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 214*C^2)).div_atTop hL)
    filter_upwards [hG, ((tendsto_const_nhds (x := C)).div_atTop hL).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with n hn hu
    rw [Real.norm_eq_abs]
    exact root_remainder (i n).length_pos hn hu
  simpa only [zero_add, sub_add_cancel] using hh.add (htr.div_const 2)

theorem shifted_clock {G : ι → KineticMatrix} {C b : ℝ}
    (hi : Tendsto i l (Cutoff.approach u))
    (hG : ∀ᶠ n in l, matrixCube (G n) (C / (i n).length))
    (htr : Tendsto (fun n => (i n).length * (G n - 1).trace) l (𝓝 b)) :
    Tendsto (fun n => clock (i n) (G n) - (i n).y) l (𝓝 (b/2)) := by
  have ht := (ratio_limit hi).mul (root_limit (Cutoff.length_tendsto.comp hi) hG htr)
  rw [one_mul] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  have hp := (i n).length_pos
  unfold clock
  field_simp
  ring

/-- At fixed noise strength, replacing I by I+J/L adds half the trace. -/
theorem perturb_window (hi : Tendsto i l (Cutoff.approach u)) (J : KineticMatrix) :
    Tendsto (fun n => error (u + J.trace / 2) (i n) (perturb J (i n).length)) l (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := perturb_control J
  have ht := shifted_clock (G := fun n => perturb J (i n).length) (C := C) (b := J.trace) hi
    (.of_forall fun n => hb (i n).length_pos) (by
      simp only [perturb_trace J (Cutoff.length_pos _)]
      exact tendsto_const_nhds)
  have he := ((Cutoff.tendsto_iff.mp hi).2.add ht).sub_const (J.trace / 2)
  rw [zero_add,sub_self] at he
  refine he.congr' (.of_forall fun n => ?_)
  simp only [Cutoff.error, error]
  ring

end Critical.VaryEndpoint
