import Critical.AnnulusFrozenPrice
import Critical.TransitCloudSensor
import Critical.TangentFlowSensorLocal
import Critical.TransitEndSilent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open scoped ContinuousMap


namespace Room
open Metric Function
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "r" => Real.sqrt (s.grid.t (j+1))

private theorem score_price {n : ℕ} [NeZero n] (x u : Fin n → ℝ) :
    ‖fderiv ℝ score x u‖ ≤ ‖u‖ := by
  have hl : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ score x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem first_price {L H : ℝ} (hL : 0 ≤ L) (hs : Switch L) (hh : 0 < H)
    (x u : ℝ) : ‖fderiv ℝ (first H) x u‖ ≤ L/H*‖u‖ := by
  have hl : LipschitzWith ⟨L/H,by positivity⟩ (first H) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
      change L*(|a-b|/H) ≤ L/H*|a-b|
      exact le_of_eq (by ring)
  have he : ‖fderiv ℝ (first H) x‖ ≤ L/H := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ (first H) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private theorem activate_price {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
    (η f g : C(UnitTorus,ℝ))
    (x : UnitTorus) : ‖activateRate η f g x‖ ≤ 2*L*‖g x‖ := by
  have hl : LipschitzWith ⟨2*L,by positivity⟩ ψ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change L*(2*|a-b|) ≤ 2*L*|a-b|
      exact le_of_eq (by ring)
  let y := f x + Shield.j₀ (η x)
  have he : ‖fderiv ℝ ψ y‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ ψ y).le_opNorm (g x)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))



theorem frozen_ball_sensor (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (V : Op)
    {R : ℝ} {a x : UnitTorus} (ha : dist a x ≤ R*(r))
    {F : UnitTorus → ℝ} (hf : ∀ y, 0 ≤ F y) (hi : Integrable F ν)
    (hu : h.frozenMask j z a ≠ 0 → ∀ y, dist y a ≤ (r) → ‖h.frozenVectorRate j z v V y‖ ≤ F y) :
    |h.frozenRate j z v V a| ≤ responseGain m * (m.d.squareConstant/(r)^4) *
      ∫ y in ball x ((R+2)*(r)), F y ∂ν := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  by_cases hb : h.frozenMask j z a = 0
  · rw [h.frozen_inactive j z v V a hb,abs_zero]
    exact mul_nonneg (mul_nonneg (responseGain_nonneg _)
      (div_nonneg m.d.squareConstant_nonneg (by positivity))) (integral_nonneg hf)
  have hc : 0 ≤ L/m.H := by positivity
  have he : ‖m.d.spread hr (h.frozenOutputRate j z v V) a‖ ≤ m.d.squareConstant/(r)^4 *
      ∫ y in ball x ((R+2)*(r)), L/m.H*F y ∂ν := by
    refine m.d.spread_local hr (Real.sqrt_le_one.mpr (s.grid.unit _ hj)) ha
      (hi.const_mul (L/m.H)) (fun y => mul_nonneg hc (hf y)) ?_
    intro y hy
    exact (first_price hL hs hh _ _).trans
      (mul_le_mul_of_nonneg_left ((score_price _ _).trans (hu hb y hy)) hc)
  rw [← Real.norm_eq_abs,Room.frozenRate]
  rw [integral_const_mul] at he
  refine (activate_price hL hs _ _ _ _).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*L)).trans_eq ?_)
  unfold responseGain L
  ring


theorem frozen_weighted_sensor (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (V : Op) {σ : ℝ} (hs : 0 < σ)
    {R : ℝ} {a x : UnitTorus} (ha : dist a x ≤ R*(r))
    {F : UnitTorus → ℝ} (hf : ∀ y, 0 ≤ F y) (hi : Integrable F ν)
    (hu : h.frozenMask j z a ≠ 0 → ∀ y, dist y a ≤ (r) → σ*‖h.frozenVectorRate j z v V y‖ ≤ F y) :
    σ*|h.frozenRate j z v V a| ≤ responseGain m * (m.d.squareConstant/(r)^4) *
      ∫ y in ball x ((R+2)*(r)), F y ∂ν := by
  have he := h.frozen_ball_sensor hj z v V ha
    (fun y => mul_nonneg (inv_nonneg.mpr hs.le) (hf y)) (hi.const_mul σ⁻¹)
    (fun hb y hy => (le_inv_mul_iff₀ hs).mpr (hu hb y hy))
  rw [integral_const_mul,mul_left_comm _ σ⁻¹] at he
  exact (le_inv_mul_iff₀ hs).mp he

end Room
end Gauge
end Critical.Shield.Method.Vary
