import Critical.AlarmAlignBody
import Mathlib.Topology.Order.ProjIcc

/-! A continuous box representation of the physical parameters.
The projection is the identity on the admissible region. It leaves
the independent readout entry untouched. -/
noncomputable section
namespace Critical.Trajectory.Body
open Set FixedMass Modes Lifts
set_option maxHeartbeats 320000

private def number : Record.Upper ≃ Fin 10 :=
  Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)

def pack (j : ℕ) (x : Body) (z : Record.Box) : Record.Box :=
  (projIcc _ _ (by norm_num) (x.1/(2*Real.exp (2*scale j))),z.2.1,
    projIcc _ _ (by linarith only [Real.pi_pos]) (x.2.1*Real.sqrt (scale j)),
    fun k => projIcc _ _ (by norm_num) (x.2.2 (number k)))

theorem pack_cont (j : ℕ) (z : Record.Box) : Continuous (fun x => pack j x z) := by
  refine Continuous.prodMk (continuous_projIcc.comp ?_)
    (continuous_const.prodMk ((continuous_projIcc.comp ?_).prodMk (continuous_pi ?_)))
  · exact continuous_fst.div_const _
  · exact continuous_snd.fst.mul continuous_const
  intro k
  exact continuous_projIcc.comp ((continuous_apply _).comp continuous_snd.snd)

theorem pack_same (j : ℕ) (x : Body) (z w : Record.Box) :
    state j (pack j x z) = state j (pack j x w) := rfl

theorem pack_id {j : ℕ} {x : Body} (h : Inside (scale j) x) (z : Record.Box) :
    state j (pack j x z) = x := by
  have hc : x.1/(2*Real.exp (2*scale j)) ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos (show 0 < 2*Real.exp (2*scale j) by positivity)]
    exact (div_le_one (by positivity)).mpr h.mass
  let w := pack j x z
  apply Prod.ext
  · have hs : (w.1:ℝ) = x.1/(2*Real.exp (2*scale j)) :=
      congrArg Subtype.val (projIcc_of_mem (h := by norm_num) hc)
    change (w.1:ℝ)*(2*Real.exp (2*scale j)) = _
    rw [hs,div_mul_cancel₀ _ (by positivity)]
  apply Prod.ext
  · have hs : (w.cutoff j).strength = x.2.1*Real.sqrt (scale j) :=
      congrArg Subtype.val (projIcc_of_mem (h := by linarith only [Real.pi_pos]) h.strength)
    change (w.cutoff j).strength / Real.sqrt (w.cutoff j).length = _
    rw [hs,w.length,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (scale_pos j)).ne']
  funext k
  have hk : x.2.2 k ∈ Icc (-(1/8):ℝ) (1/8) :=
    abs_le.mp ((norm_le_pi_norm (kinetic x) k).trans h.matrix)
  change (projIcc (-(1/8):ℝ) (1/8) (by norm_num) (x.2.2 (number (number.symm k))) : ℝ) = _
  rw [number.apply_symm_apply,projIcc_of_mem (by norm_num) hk]

end Critical.Trajectory.Body

