import Critical.ClockDiagonalPair
import Critical.ClockFrozenMoments
import Critical.TransitFreezeShift

noncomputable section
namespace Critical.LinearFlow.Meter
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open scoped FixedMass InnerProductSpace
local instance transitFlatReferenceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 365000

open Trajectory.Body TwoLoop.Physical
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω}
  {a x : Coordinates.Kinetic} {t β : ℝ}

theorem screen_gap (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hx : ‖x‖ ≤ 1/8)
    (hu : ‖a-x‖ ≤ 1/16) :
    ‖screen t a - screen t x‖ ≤ 128*‖a-x‖/t := by
  rw [screen_eq ht ha,screen_eq ht hx]
  refine Shield.Freeze.corr _ _ ht (norm_nonneg _) hu ?_
  intro i j
  rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub,← Real.norm_eq_abs]
  exact norm_le_pi_norm (a-x) _

theorem sum_zero_mode (x : Coordinates.Kinetic) (t : ℝ) :
    refSum t x 0 = 1+correctionSymbol t 1 := by
  simp [refSum,refShift,refSymbol,matrixSymbol,matrixForm,periodicFrequency,gridPoint]

private theorem zero_factor (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) :
    |refSum t a 0| ≤ 2/t := by
  rw [abs_of_pos (refSum_pos ht ha _),sum_zero_mode]
  have hc := correctionSymbol_le_inv_time ht (by norm_num : (0:ℝ) < 1)
  rw [← one_div] at hc
  have hs : 1 ≤ 1/t := (one_le_div ht).mpr hu
  exact (add_le_add hs hc).trans_eq (by ring)

theorem zero_move (h : Secure d t a (t/β)) (f : Secure d t x (2*(t/β)))
    (hb : 0 < β) (ht : t ≤ 1) (hu : ‖a-x‖ ≤ 1/16) (z : Ω) :
    t*|ordinary d t x 0 z - ordinary d t a 0 z| ≤ (1024/β^2)*‖a-x‖ := by
  have hp := h.positive
  let R := reaction d t x z
  let Q := reaction d t a z
  have he : |obs 0 R - obs 0 Q| ≤ (2*(t/β)*(128*‖a-x‖/t))*(t/β) := by
    rw [← map_sub]
    refine (Shield.Method.Vary.Gauge.Shot.obs_cost 0 _).trans ?_
    unfold R Q
    rw [resolvent_sub (f.solve z).1 (h.solve z).1]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (f.solve z).2 (screen_gap hp h.small f.small hu)
        (norm_nonneg _) (by positivity))) (h.solve z).2 (norm_nonneg _) (by positivity))
  have hz : refSum t x 0 = refSum t a 0 := (sum_zero_mode x t).trans (sum_zero_mode a t).symm
  rw [ordinary,ordinary,hz,diagonal,diagonal,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (zero_factor hp ht h.small) 2) he (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
