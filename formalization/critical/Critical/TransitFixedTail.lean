import Critical.TransitFrozenCost
import Critical.TransitFixedRecover
import Critical.TransitHeatVolume
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

variable {i : ℕ} (hi : i < s.grid.k) {x : UnitTorus} {R C D₀ κ ε F J₀ : ℝ}
local notation "d₀" => h.frozenFace hi
local notation "t₁" => s.grid.t (i+1)
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

open Shot.Backheat

private theorem scale_corr {D κ W r s : ℝ} (hd : 0 ≤ D) (hk : 0 < κ)
    (hw : 0 ≤ W) (hs : 0 < s) (h : s ≤ r) (ha : Real.exp (-3*A) ≤ s) :
    corrLoss D κ (W*r) s ≤ D*Real.exp (18*A)*Real.exp (-κ*W) := by
  have he : Real.exp (-18*A) ≤ s^6 := by
    have hu := pow_le_pow_left₀ (Real.exp_pos _).le ha 6
    rw [← Real.exp_nat_mul] at hu
    convert hu using 2
    norm_num
    ring
  have ht : D/s^6 ≤ D*Real.exp (18*A) := by
    refine (div_le_div_of_nonneg_left hd (Real.exp_pos _) he).trans_eq ?_
    rw [neg_mul,Real.exp_neg,div_inv_eq_mul]
  have hv : W ≤ W*r/s := (le_div_iff₀ hs).mpr (mul_le_mul_of_nonneg_left h hw)
  exact mul_le_mul ht (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv (by linarith)))
    (Real.exp_pos _).le (by positivity)

variable {X η b S : ℝ} {d : ℕ}

theorem bridge_size (a : HeatSymbol) (e : Envelope m A d K η C ε X) (hij : i ≤ j)
    (ht : t₀ ≤ A^d*t₁) : ‖bridge h hj z hi a‖*t₀ ≤ 4*X := by
  have ht₀ := s.grid.pos (j+1)
  have hc (b : HeatSymbol) : ‖Screen.corr b (t₀)‖ ≤ (t₀)⁻¹ := by
    rw [← h.frozen_time hj, (c₀).corr_eq]
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hs : ‖shift (a:=a) h (j:=j)‖ ≤ (t₀)⁻¹ + (t₀)⁻¹ :=
    (norm_sub_le _ _).trans (add_le_add (hc _) (hc _))
  have hl := h.frozen_patch_size hj hi z e hij ht
  rw [bridge_eq]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add le_rfl hs)) ht₀.le).trans ?_
  rw [add_mul,add_mul,inv_mul_cancel₀ ht₀.ne']
  linarith only [hl,e.large]

theorem expense_bound (a : HeatSymbol) (e : Envelope m A d K η C ε X) (hij : i ≤ j) (ht : t₀ ≤ A^d*t₁)
    (ha : 8*(2+1+B+1)+2 ≤ A) (hd : 0 ≤ D₀) (hk : 0 < κ) (hs : 0 ≤ S)
    (hf : Real.exp (-(2*b/3)*S)*K ≤ Real.exp (-η*A))
    (hg : D₀*Real.exp (18*A)*Real.exp (-κ*S) ≤ Real.exp (-η*A)) :
    expense h hj z hi a (S*Real.sqrt t₀) D₀ κ ε C b K ≤ X^3*Real.exp (-η*A) := by
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have h₂ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hij) hj)
  have hu := scale_corr hd hk hs (Real.sqrt_pos.mpr h₀) le_rfl (heat_floor s ha hj)
  have hv := scale_corr hd hk hs (Real.sqrt_pos.mpr h₁) h₂ (heat_floor s ha hi)
  have he := mul_le_mul (bridge_size h hj z hi a e hij ht) e.boundary (Real.sqrt_nonneg _)
    (show 0 ≤ 4*X by linarith only [e.large])
  have ht' := s.grid.unit (j+1) hj
  have hp := q.beta
  have hC := e.preimage
  have hc : columnSize (c₀) C ≤ X := by
    rw [columnSize,h.frozen_time hj,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hC ht') hp.le).trans e.column
  have hw := (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht').trans (e.boundary.trans e.decay)
  have hn := add_le_add (hu.trans hg) (hv.trans hg)
  have hl := mul_le_mul hn (add_le_add hc hw)
    (show 0 ≤ columnSize (c₀) C + t₀*Real.sqrt (ε/(10*q.setup.δ)) by
      unfold columnSize; have := (c₀).positive; positivity)
    (by positivity)
  have hh : 3 + 6*X ≤ X^3 := by
    have hx : 0 ≤ X := by linarith only [e.large]
    linarith only [e.large,hx,mul_le_mul_of_nonneg_right e.large hx,
      mul_le_mul_of_nonneg_right e.large (sq_nonneg X)]
  unfold expense loss
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr h₀).ne']
  linarith only [hf,he,hl,mul_le_mul_of_nonneg_right hh (Real.exp_pos (-η*A)).le]


end Reference
end Critical.Shield.Frozen
