import Critical.ClockFrozenDeriv
import Critical.FastRows

/-! Taking a difference in the physical operator and an independent
difference of reference screens costs the product of those two errors. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "Op" => UnitTorusOperator
set_option maxHeartbeats 420000

variable {Z : Type} [MeasurableSpace Z] {d f : Sample Z}
  {t H D : ℝ} {a b : Coordinates.Kinetic}

theorem shift_identity (ha : Secure d t a H) (hb : Secure d t b H) (z : Z) :
    reaction d t a z - reaction d t b z =
      reaction d t a z * (screen t b - screen t a) * reaction d t b z := by
  let R := reaction d t b z
  have hr := (hb.solve z).1
  ext x : 1
  let u : UnitTorusDomain := ⟨R x, hr.inDomain x⟩
  have he : addBounded (d.A z) (screen t b) u = x := hr.apply_inverse _
  have hh : addBounded (d.A z) (screen t b) u - addBounded (d.A z) (screen t a) u =
      (screen t b - screen t a) (reaction d t b z x) := by
    change d.A z u + screen t b (R x) - (d.A z u + screen t a (R x)) = _
    rw [add_sub_add_left_eq_sub]
    rfl
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,←hh,map_sub,((ha.solve z).1).inverse_apply u,he]

theorem four_responses {A B C E X : Op}
    (hac : A-C = A*X*C) (hbe : B-E = B*X*E)
    (ha : ‖A‖ ≤ H) (he : ‖E‖ ≤ H) (hab : ‖A-B‖ ≤ D) (hce : ‖C-E‖ ≤ D) :
    ‖A-B-(C-E)‖ ≤ (2*H*‖X‖)*D := by
  have hH := (norm_nonneg _).trans ha
  have hD := (norm_nonneg _).trans hab
  rw [sub_sub_sub_comm,hac,hbe,show A*X*C-B*X*E = A*X*(C-E)+(A-B)*X*E by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hce (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _))) he (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

def crossCost (t H : ℝ) (a b : Coordinates.Kinetic) (k : Grid 4) :=
  |(refSum t a k)^2 - (refSum t b k)^2| +
    (refSum t b k)^2 * (2*H*‖screen t b - screen t a‖)

theorem cross_cost (ha : Secure d t a H) (hb : Secure d t b H)
    (hc : Secure f t a H) (he : Secure f t b H) (k : Grid 4) (z : Z)
    (hd : ‖reaction d t a z - reaction f t a z‖ ≤ D)
    (hf : ‖reaction d t b z - reaction f t b z‖ ≤ D) :
    |(ordinary d t a k z - ordinary f t a k z) -
     (ordinary d t b k z - ordinary f t b k z)| ≤ crossCost t H a b k * D := by
  let v := torusOperatorMode 1 k
  have hv : ‖v‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have h := four_responses (shift_identity ha hb z) (shift_identity hc he z)
    (ha.solve z).2 (he.solve z).2 hd hf
  let U := reaction d t a z - reaction f t a z
  let V := reaction d t b z - reaction f t b z
  let x := refSum t a k
  let y := refSum t b k
  simp only [ordinary,diagonal,sub_sub_sub_cancel_right,←mul_sub,←entry_sub]
  rw [show x^2*entry v U-y^2*entry v V =
    (x^2-y^2)*entry v U+y^2*entry v (U-V) by rw [entry_sub v U V];ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg y),crossCost,add_mul,mul_assoc (refSum t b k ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((entry_le v hv U).trans hd) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((entry_le v hv (U-V)).trans h) (sq_nonneg y))

end Critical.LinearFlow.Meter
