import Critical.TransitFineSlabs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFinePricesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

namespace Slice

def raw (m : Method q.setup) (A : ℝ) :=
  Real.exp ((historyExponent m+39)*A)
def thermalBudget (β A : ℝ) (v : Input) :=
  Real.exp (β*A/1600)*(‖kinetic v.2.1‖+Real.exp (-A/9))

def charge (m : Method q.setup) (A K : ℝ) (v : Input) :=
  compressionCost K β A (Room.heatReserve m) (2*raw m A) v +
    (scaleCost q K)^2 * (thermalBudget β A v + 3*leak (⌊A⌋₊:ℝ)*
      (((Real.exp (2*A))^3)^14*(1+2*raw m A)))

private theorem vanish (m : Method q.setup) :
    ∀ᶠ A : ℝ in atTop, 3*leak (⌊A⌋₊:ℝ)*(((Real.exp (2*A))^3)^14*(1+2*raw m A))
      ≤ Real.exp (-A/9) := by
  filter_upwards [eventually_ge_atTop (36:ℝ),
    eventually_ge_atTop (3200*(historyExponent m+126)+2)] with A ha hb
  have hp : 0 ≤ A := by linarith only [ha]
  have hr : 1 ≤ raw m A := by
    have := historyExponent_nonneg m
    exact Real.one_le_exp_iff.mpr (by positivity)
  have he : 36 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hu : A-1 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A]
  have hv := pow_le_pow_left₀ (show 0 ≤ A-1 by linarith only [ha]) hu 2
  have hw : 1+2*raw m A ≤ 3*raw m A := by linarith only [hr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ ((Real.exp (2*A))^3)^14)) (by unfold leak; positivity :
      0 ≤ 3*leak (⌊A⌋₊:ℝ))).trans ?_
  rw [leak,show 3*(4*Real.exp (-((⌊A⌋₊:ℝ)^2)/3200))*
      (((Real.exp (2*A))^3)^14*(3*raw m A)) =
    36*(Real.exp (-((⌊A⌋₊:ℝ)^2)/3200)*((Real.exp (2*A))^3)^14*raw m A) by ring]
  unfold raw
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,
    Real.exp_le_exp]
  push_cast
  linarith only [hv,hp,mul_le_mul_of_nonneg_right hb hp]

theorem refund (m : Method q.setup) (K : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ v : Input, charge m A K v ≤ levelBudget β A v := by
  let c := 3+128*K^2/β^2+2*(scaleCost q K)^2
  have hh : Tendsto (fun A : ℝ => β*A/1600) atTop atTop :=
    (tendsto_id.const_mul_atTop q.beta).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (0:ℝ),vanish m,
    (Real.tendsto_exp_atTop.comp hh).eventually (eventually_ge_atTop c)] with A ha hb hc v
  have hc : c ≤ Real.exp (β*A/1600) := hc
  let E := thermalBudget β A v
  have hg := q.beta
  have he : ‖kinetic v.2.1‖+Real.exp (-A/9) ≤ E :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  have hk := (le_add_of_nonneg_right (Real.exp_pos _).le).trans he
  have hE := (le_add_of_nonneg_left (norm_nonneg _)).trans he
  have hd : Real.exp (-Room.heatReserve m*A)*raw m A ≤ Real.exp (-A/9) := by
    rw [raw,←Real.exp_add,Real.exp_le_exp,Room.heatReserve]
    linarith only [ha,mul_nonneg (abs_nonneg (crudePrice m)) ha,mul_nonneg q.beta.le ha]
  have h₁ : Real.exp (-Room.heatReserve m*A)*‖kinetic v.2.1‖ ≤ E :=
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Room.heatReserve_pos m).le) ha))).trans hk
  have h₂ : compressionCost K β A (Room.heatReserve m) (2*raw m A) v ≤
      (3+128*K^2/β^2)*E := by
    rw [compressionCost,add_mul,mul_add,mul_left_comm _ 2]
    refine add_le_add (by linarith only [h₁,hd,hE]) ?_
    exact le_trans (le_of_eq (by ring :
      128*‖kinetic v.2.1‖*K^2/β^2 = (128*K^2/β^2)*‖kinetic v.2.1‖))
        (mul_le_mul_of_nonneg_left hk (by positivity))
  have h₃ : charge m A K v ≤ c*E := by
    unfold charge c
    rw [add_mul]
    refine add_le_add h₂ ?_
    rw [show 2*(scaleCost q K)^2*E=(scaleCost q K)^2*(2*E) by ring]
    exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl (hb.trans hE)).trans_eq
      (two_mul E).symm) (sq_nonneg _)
  refine h₃.trans ((mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans hk)).trans_eq ?_)
  unfold E thermalBudget levelBudget
  rw [←mul_assoc,←Real.exp_add]
  ring_nf

end Slice

end Gauge
end Critical.Shield.Method.Vary
