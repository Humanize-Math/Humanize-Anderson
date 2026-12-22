import Critical.LoopPower
import Critical.StripPhysical
import Critical.ClockFinite

/-! Identification of the leading coefficient from the physical
clock. The normalized finite part is constant on the comparison
cube once the smaller matrix error is included in the remainder. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

theorem Body.AtPoint.leading (h : Body.AtPoint e M x) :
    e.D * Real.sqrt (Body.G x).det = Return.d₀ := by
  have hh := h.clock
  rw [Body.clock,← h.variance] at hh
  have hd := e.hD
  have hq := e.hq
  field_simp at hh
  unfold Return.d₀
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ hq.ne'
  linarith only [hh]

theorem Body.Safe.strip_cube (h : Body.Safe β J M x) (hn : 0 < N) (hm : N ≤ M) :
    matrixCube (Body.G x) (2/Real.sqrt N) := by
  apply Body.cube
  refine h.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
    (Real.sqrt_le_sqrt hm)).trans ?_)
  exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

theorem Chart.FiniteTest.common (hk : 0 ≤ K) (he : e.A = e.D*B) (hf : f.A = f.D*B) :
    Chart.FiniteTest G Q e f K := by
  refine ⟨fun _ => B,differentiableOn_const B,?_,?_,?_⟩
  · intro y _
    rw [fderivWithin_const_apply,norm_zero]
    exact hk
  · rw [he,mul_div_cancel_left₀ _ e.hD.ne']
  rw [hf,mul_div_cancel_left₀ _ f.hD.ne']

theorem microscopic_time (hn : 1 ≤ N) (hm : N ≤ M) (hd : δ ≤ 1/100)
    (hw : Return.Window N (Real.exp (t+M))) :
    Real.exp (2*t) ≤ N^(-δ) ∧ t+M ≤ Real.log N := by
  have hl : N ≤ Real.exp M := by linarith only [hm,Real.add_one_le_exp M]
  have hs := hw.mesh hn hl hd
  rw [← div_pow,← Real.exp_sub,add_sub_cancel_right,sq,← Real.exp_add,← two_mul] at hs
  have hh : Real.exp (t+M) ≤ N := by nlinarith only [hw.positive,hw.upper]
  exact ⟨hs,(Real.le_log_iff_exp_le (zero_lt_one.trans_le hn)).mpr hh⟩

end Critical.Trajectory
