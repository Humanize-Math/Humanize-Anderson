import Critical.MeterAccount
import Critical.TransitEndProjection
import Critical.MeterNode

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndCompressionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem price_factor {t γ M Z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hg : 0 < γ)
    (hm : 0 ≤ M) (hz : 256 ≤ Z) (hm' : M ≤ Z) (htz : t⁻¹ ≤ Z) (hgz : γ⁻¹ ≤ Z)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2) (hf : ‖f‖^2 ≤ Z) :
    formPrice t γ M v D * (2+4*(‖f‖^2 * t/γ+1))/t ≤
      Z^7 * (‖kinetic v.2.1‖+‖D‖) := by
  let Y := ‖kinetic v.2.1‖+‖D‖
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hy : ‖kinetic v.2.1‖ ≤ Y := le_add_of_nonneg_right (norm_nonneg _)
  have hy' : ‖D‖ ≤ Y := le_add_of_nonneg_left (norm_nonneg _)
  have hz' : 1 ≤ Z := by linarith
  have hp := zero_lt_one.trans_le hz'
  have hz₂ : Z ≤ Z^2 := by nlinarith only [hz']
  have hu : t/γ ≤ Z := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul ht' hgz (by positivity) zero_le_one).trans_eq (one_mul _)
  have h₁ : formPrice t γ M v D ≤ Z^3*Y := by
    calc
      _ ≤ 8*Y*(1+Z*Z)+(128*Y*Z+Y)*Z := by
        unfold formPrice
        rw [div_eq_mul_inv (128*‖kinetic v.2.1‖)]
        gcongr
      _ = (8+136*Z^2+Z)*Y := by ring
      _ ≤ Z^3*Y := by
        gcongr
        linarith only [hz₂,hz',mul_le_mul_of_nonneg_right hz (sq_nonneg Z)]
  have h₂ : 2+4*(‖f‖^2*t/γ+1) ≤ Z^3 := by
    rw [mul_div_assoc]
    calc
      _ ≤ 2+4*(Z*Z+1) := by gcongr
      _ ≤ _ := by linarith only [hz₂,hz',mul_le_mul_of_nonneg_right hz (sq_nonneg Z)]
  rw [div_eq_mul_inv]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    htz (by positivity) (by positivity)).trans_eq ?_
  unfold Y
  ring

theorem compression_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {j : ℕ}, j < s.grid.k →
    ∀ (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2), ‖f‖ ≤ K →
      let t := s.grid.t (j+1)
      let γ := 10*q.setup.δ
      formPrice t γ (q.setup.potential/s.startTime) v D * (2+4*(‖f‖^2 * t/γ+1))/t ≤
        Real.exp (56*A)*(‖kinetic v.2.1‖+‖D‖) := by
  filter_upwards [account W φ m B,eventually_ge_atTop ((10*q.setup.δ)⁻¹),eventually_ge_atTop (K^2)]
    with A ha hg hk s j hj v D f hf t γ
  let X := Real.exp (2*A)
  have hx : s.Account X := ha s
  have hu : X ≤ X^4 := le_self_pow₀ hx.one (by decide)
  have hA : A ≤ X^4 := (show A ≤ X by
    unfold X
    linarith only [s.pos,Real.add_one_le_exp (2*A)]).trans hu
  have ht : t⁻¹ ≤ X^4 := by
    rw [← one_div]
    exact ((one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans hx.start).trans
      (pow_le_pow_right₀ hx.one (by decide))
  have hd : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have he : (X^4)^7 = Real.exp (56*A) := by
    unfold X
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [← he]
  exact price_factor (s.grid.pos _) (s.grid.unit _ hj) hd
    (div_nonneg q.setup.bound s.startTime_pos.le) (hx.large.trans hu) hx.spread ht
    (hg.trans hA) v D f ((pow_le_pow_left₀ (norm_nonneg _) hf _).trans (hk.trans hA))

end Gauge
end Critical.Shield.Method.Vary
