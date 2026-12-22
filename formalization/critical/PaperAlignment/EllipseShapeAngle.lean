import PaperAlignment.EllipseShapeChord
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Integrating the signed angular corrections along the exact segment
between two physical profiles, with the measuring metric fixed at I. -/

noncomputable section
namespace Critical.Shape.Ellipse
open PAM4D FixedMass MeasureTheory Set TwoLoop.Return
open scoped Matrix
local notation "X" => Coordinates 4
set_option maxHeartbeats 650000
open TwoLoop.Return.FinitePart Modes
variable (m n : UnitTorusMollifier) {t : ℝ} (i j : Fin 4)

def angleEntry (m n : UnitTorusMollifier) (i : Fin 4) :=
  ∫ h in (0:ℝ)..1, if hh : h ∈ Icc (0:ℝ) 1 then angular m n hh origin i i else 0

def angleSum (m n : UnitTorusMollifier) (i j : Fin 4) :=
  angleEntry m n i + angleEntry m n j

theorem origin_id : tensor origin = 1 :=
  tensor_eq (fun i j => by simp [origin,Matrix.one_apply,eq_comm])

private theorem affine_average (A B : ℝ) :
    (∫ t in (0:ℝ)..1, A*t+B) = A/2+B := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
      integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem angle_entry_diff :
    angleEntry m n i = 1/(8*Real.pi^2) *
      (moment origin (pair n).φ i i - moment origin (pair m).φ i i) := by
  let c := (8*Real.pi^2)⁻¹
  let r := moment origin (mixed m n) i i
  let s := moment origin (pair n).φ i i
  let u := moment origin (pair m).φ i i
  let A := 2*c*(s-r-(r-u))
  let B := 2*c*(r-u)
  refine Eq.trans (b := ∫ t in (0:ℝ)..1, A*t+B) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [dif_pos ht,angular,Matrix.smul_apply,smul_eq_mul,angle_moment_chord,
      origin_id,Matrix.det_one,Real.sqrt_one,mul_one]
    dsimp only [A,B,c,r,s,u]
    ring
  rw [affine_average]
  dsimp only [A,B,c,r,s,u]
  ring

theorem angle_sum_diff :
    angleSum m n i j = 1/(8*Real.pi^2) *
    ((moment origin (pair n).φ i i + moment origin (pair n).φ j j) -
    (moment origin (pair m).φ i i + moment origin (pair m).φ j j)) := by
  rw [angleSum,angle_entry_diff,angle_entry_diff]
  ring

theorem angle_opposite : angleSum m n 2 3 = - angleSum m n 0 1 := by
  have he (f : UnitTorusMollifier) :
      moment origin (pair f).φ 0 0 + moment origin (pair f).φ 1 1 +
      moment origin (pair f).φ 2 2 + moment origin (pair f).φ 3 3 = 1 := by
    have hh := moment_trace origin_mem (density_int (pair f))
    rw [origin_id,inv_one,one_mul,(pair f).mass] at hh
    simpa [Matrix.trace,Fin.sum_univ_succ,add_assoc] using hh
  rw [angle_sum_diff,angle_sum_diff,← mul_neg]
  congr 1
  linarith only [he m,he n]

end Critical.Shape.Ellipse
end
