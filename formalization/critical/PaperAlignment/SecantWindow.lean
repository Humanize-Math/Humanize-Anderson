import PaperAlignment.SecantChord

noncomputable section
namespace Critical.Trajectory.Body.Link.Chord
open Set Filter Topology Lifts FixedMass Modes
set_option maxHeartbeats 340000

variable {β J T L : ℝ} {p z : Body}

def allowance (L : ℝ) := L * (1/Real.sqrt L)

theorem allowance_norm (hl : 0 < L) : allowance L / L = 1/Real.sqrt L := by
  rw [allowance,mul_div_cancel_left₀ _ hl.ne']

theorem safe_ends (hp : Safe β J L p) (hz : Safe β J L z) (hl : 0 < L) :
    Ends β (allowance L) L p z := by
  exact ⟨hl,hp.clock,hz.clock,(allowance_norm hl).symm ▸ hp.small,
    (allowance_norm hl).symm ▸ hz.small⟩

theorem large_window (hl : 65536 ≤ L) (ht : T ≤ L) :
    Window (allowance L) T L ∧ 32*allowance L ≤ L := by
  have hh : 0 < L := by linarith
  have hv : allowance L / L ≤ 1/256 := by
    rw [allowance_norm hh]
    exact one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hl]))
  have hu := (div_le_iff₀ hh).mp hv
  refine ⟨⟨hh,by linarith,(allowance_norm hh).le,ht,?_⟩,by linarith⟩
  intro a ha
  have h₀ : matrixCube (G (0,0,a)) (1/256) :=
    cube (0,0,a) (ha.trans hv)
  have he := TwoLoop.Return.det_control (by norm_num) (by norm_num) h₀
  unfold root
  exact ⟨by linarith only [abs_le.mp he],by linarith only [abs_le.mp he]⟩

theorem safe_positive (hp : Safe β J L p) : 0 < p.2.1 :=
  pos_of_mul_pos_left (Real.pi_pos.trans_le hp.strength.1) (Real.sqrt_nonneg _)

end Critical.Trajectory.Body.Link.Chord
