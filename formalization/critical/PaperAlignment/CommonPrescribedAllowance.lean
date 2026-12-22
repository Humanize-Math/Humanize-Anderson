import PaperAlignment.CommonPrescribedPaid

/-! Explicit exponential costs for an increment at the endpoint. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedAllowanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body
variable {X Y Z s δ σ B E A W : ℝ} {v : State}

theorem allowance_bound (hx : 256 ≤ X) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (ht : time s ≤ 1) (ht' : 4/time s ≤ X^2)
    (hd : 0 < δ) (hd' : δ⁻¹ ≤ X) (hb : 0 ≤ B) (hb' : B ≤ X^8)
    (he : E^2*(σ⁻¹)^2 ≤ X) (hv : ‖kinetic v‖ ≤ X^4)
    (ha : 0 ≤ A) (ha' : A ≤ Y^2 * X^36) (hw : 0 ≤ W) (hw' : W ≤ Z) :
    allowance s δ σ B E A W v ≤ X^60 * Y^2 * Z := by
  have hx' : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hy₀ := zero_lt_one.trans_le hy
  have hz₀ := zero_lt_one.trans_le hz
  have ht₀ := time_pos s
  have ht₁ : time s/δ ≤ X := by
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) ht).trans hd'
  have h₁ : 1+time s*B ≤ X^9 := by
    have hh := (mul_le_of_le_one_left hb ht).trans hb'
    linarith only [hh,one_le_pow₀ hx' (n := 8),
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^8)]
  have h₂ : (1+time s*B)/δ ≤ X^10 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul h₁ hd' (by positivity) (by positivity)).trans_eq (by ring)
  have h₃ : 1+(1+time s*B)/δ ≤ X^11 := by
    linarith only [h₂,one_le_pow₀ hx' (n := 10),
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^10)]
  let J := (time s / δ) * (8*‖kinetic v‖ * (1+(1+time s*B)/δ))
  let r := E^2 * (σ⁻¹)^2 * (4/time s)^2
  have hj : J ≤ X^17 := by
    unfold J
    refine le_trans ?_ (show X * (X*X^4*X^11) ≤ X^17 by exact le_of_eq (by ring))
    have h₄ : (8:ℝ) ≤ X := by linarith only [hx]
    gcongr
  have hr : r ≤ X^5 := by
    exact (mul_le_mul he (pow_le_pow_left₀ (by positivity) ht' 2) (sq_nonneg _)
      hx₀.le).trans_eq (by ring)
  let M := X^40 * Y^2 * Z
  have hm : 0 ≤ M := by unfold M; positivity
  have hm₁ : X^40 * Y^2 ≤ M := le_mul_of_one_le_right (by positivity) hz
  have hu : J^2 ≤ M := by
    refine (pow_le_pow_left₀ (by unfold J; positivity) hj 2).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hx' (by decide : 17*2 ≤ 40)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy)).trans hm₁)
  have hu' : (time s/δ)^4*A ≤ M := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ht₁ 4) ha' ha
      (by positivity)).trans (le_trans ?_ hm₁)
    exact le_of_eq (by ring)
  have hw'' : W ≤ M := hw'.trans
    (le_mul_of_one_le_left hz₀.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx') (one_le_pow₀ hy)))
  have hj' : 3*(J^2 + (time s/δ)^4*A + W) ≤ 9*M := by linarith only [hu,hu',hw'']
  have hu'' := mul_le_mul (pow_le_pow_left₀ (by unfold r; positivity) hr 2)
    hj' (by positivity) (by positivity)
  have hM : 1 ≤ X^10*M :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx')
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx') (one_le_pow₀ hy)) hz)
  have hX : 10*X^10 ≤ X^20 := by
    have hh := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^10)
    linarith only [hh,pow_le_pow_right₀ hx' (by decide : 11 ≤ 20),show 0 ≤ X^10 by positivity]
  change 1+r^2 * (3*(J^2+(time s/δ)^4*A+W)) ≤ _
  rw [show X^60 * Y^2 * Z = X^20*M by unfold M;ring]
  linarith only [hM,hu'',mul_le_mul_of_nonneg_right hX hm]

#print axioms allowance_bound
end Critical.Shield.Prescribed.Exposure
