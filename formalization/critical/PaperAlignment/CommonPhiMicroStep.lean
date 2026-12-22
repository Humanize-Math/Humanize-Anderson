import PaperAlignment.CommonPhiMicroForm

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {W : UnitTorusOperator}

theorem dist_split (a b d : UnitTorusL2) :
    ‖a-d‖^2 ≤ 2*‖a-b‖^2 + 2*‖d-b‖^2 := by
  have hh : ‖a-d‖ ≤ ‖a-b‖+‖d-b‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a-b) (d-b)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (‖a-b‖-‖d-b‖)]

theorem Coercive.trial (h : Coercive A t δ) (hu : A u = e)
    (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hf : ‖e‖ = 1) (ha : A x = e + W x) :
    δ*‖(x:UnitTorusL2)-(u:UnitTorusL2)‖^2 ≤ t *
      ((⟪e,(u:UnitTorusL2)⟫_ℂ).re - c + c^2*price W e) := by
  have he : (⟪e,(x:UnitTorusL2)⟫_ℂ).re = c := by
    rw [hx,inner_smul_right,inner_self_eq_norm_sq_to_K,hf]
    simp
  have hd : diag A x = c + c^2*price W e := by
    rw [diag,ha,inner_add_left,Complex.add_re,he,←price_smul,←hx]
    rfl
  refine (h.residual hu x).trans_eq ?_
  rw [hd,he]
  ring

theorem Coercive.step (h : Coercive A t δ) (hd : 0 < δ) (hm : 0 ≤ M)
    (hp : Added P t M) (hu : A u = e) (hv : A v + P (v:UnitTorusL2) = e)
    (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hf : ‖e‖ = 1) (ha : A x = e + W x) :
    δ*c^2*price (W+P) e ≤ (δ+4*M)*c^2*price W e +
      (2*δ+8*M)*((⟪e,(u:UnitTorusL2)⟫_ℂ).re - c) -
      (2*δ+4*M)*((⟪e,(v:UnitTorusL2)⟫_ℂ).re - c) := by
  let X := (x:UnitTorusL2)
  let Y := (u:UnitTorusL2)
  let Z := (v:UnitTorusL2)
  have he : t * price P X ≤ 2*(t*price P Z) + 2*M*(2*‖X-Y‖^2+2*‖Z-Y‖^2) := by
    have hh := mul_le_mul_of_nonneg_left (hp.shift X Z) h.positive.le
    have hh' := mul_le_mul_of_nonneg_left (dist_split X Y Z) hm
    linarith only [hh,hp.upper (X-Z),hh']
  have hh := h.jump hu hv
  have hj : δ*‖Z-Y‖^2 ≤ t*((⟪e,Y⟫_ℂ).re-(⟪e,Z⟫_ℂ).re) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg h.positive.le (hp.positive Z))) hh
  have hj' : t*price P Z ≤ t*((⟪e,Y⟫_ℂ).re-(⟪e,Z⟫_ℂ).re) :=
    le_trans (le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg ‖Z-Y‖))) hh
  have hl := h.trial hu hx hf ha
  have he' : price P X = c^2*price P e := by unfold X; rw [hx,price_smul]
  rw [he'] at he
  have ha' : price (W+P) e = price W e + price P e := by
    rw [price,ContinuousLinearMap.add_apply,inner_add_left,Complex.add_re]
    rfl
  rw [ha']
  apply le_of_mul_le_mul_left _ h.positive
  dsimp only [X,Y,Z] at he hj hj'
  linarith only [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left hj hm,mul_le_mul_of_nonneg_left hj' hd.le,
    mul_le_mul_of_nonneg_left hl hm]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
