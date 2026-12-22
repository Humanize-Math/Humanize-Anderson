import Critical.TransitHeatImpact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatArcScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

theorem normalize_arc {L X R E F S T Z H t : ℝ} (n : ℕ)
    (hl : 8 ≤ L) (hx : 0 ≤ X) (hx' : X ≤ L) (_hr : 0 ≤ R) (hr' : 1+R ≤ L^6)
    (he : 0 ≤ E) (hs : 0 ≤ S) (ht : S ≤ 2*t) (hu : S ≤ 1) (hz : 0 ≤ Z) (hT : 0 ≤ T)
    (hh : 0 ≤ H) (hf : E*(T+2*Z) ≤ F) :
    4*(S*(L^7*(H+E*(T+Z))) + R*(X^(6*n+7)*F)) ≤
      L^(6*n+15)*(F+t*H) := by
  have hL : 1 ≤ L := by linarith only [hl]
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have ht' : 0 ≤ t := by linarith only [hs,ht]
  have hf' : 0 ≤ F := le_trans (by positivity) hf
  let G := F+t*H
  have hg : 0 ≤ G := by unfold G; positivity
  have h₁ : S*(H+E*(T+Z)) ≤ 2*G := by
    unfold G
    have ha := mul_le_of_le_one_left (show 0 ≤ E*(T+Z) by positivity) hu
    linarith only [mul_le_mul_of_nonneg_right ht hh,ha,hf,mul_nonneg he hz,hf']
  have h₂ : S*(L^7*(H+E*(T+Z))) ≤ L^(6*n+13)*(2*G) := by
    rw [mul_left_comm S]
    exact mul_le_mul (pow_le_pow_right₀ hL (by omega)) h₁ (by positivity) (by positivity)
  have h₃ : R*(X^(6*n+7)*F) ≤ L^(6*n+13)*G := by
    rw [← mul_assoc,show 6*n+13 = 6+(6*n+7) by omega,pow_add L 6 (6*n+7)]
    have hr'' : R ≤ L^6 := by linarith only [hr']
    have hg' : F ≤ G := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul (mul_le_mul hr'' (pow_le_pow_left₀ hx hx' _)
      (by positivity) (by positivity)) hg' hf' (by positivity)
  have h₄ : 12 ≤ L^2 := by nlinarith only [hl]
  rw [show 6*n+15 = (6*n+13)+2 by omega,pow_add L (6*n+13)]
  change _ ≤ _ * G
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (show 0 ≤ L^(6*n+13)*G by positivity)]

theorem aperture_half {t u : ℝ} (n : ℕ) (ht : Real.sqrt t ≤ 2*Real.sqrt u) :
    aperture A (2*n+3)*Real.sqrt t ≤ aperture A (n+1)*Real.sqrt u := by
  have hh : 2*aperture A (2*n+3) = aperture A (n+1) := by
    unfold aperture
    push_cast
    field_simp
    ring
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ aperture A (2*n+3) by
    unfold aperture; positivity)).trans_eq (by rw [← mul_assoc,mul_comm _ (2:ℝ),hh])

theorem aperture_le (A : ℝ) (n : ℕ) : aperture A n ≤ A^2 := by
  unfold aperture
  exact div_le_self (sq_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) n])

end Gauge
end Critical.Shield.Method.Vary
