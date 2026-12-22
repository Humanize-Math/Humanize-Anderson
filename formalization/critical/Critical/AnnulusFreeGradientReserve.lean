import Critical.AnnulusFreeGradientPolynomial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradReserveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot

theorem cube_allowance {γ : ℝ} (hγ : 0 < γ) (L : ℝ) :
    ∀ᶠ A : ℝ in atTop, L*A^3 ≤ Real.exp (γ*A) := by
  filter_upwards [eventually_ge_atTop (4^4*L/γ^4),eventually_ge_atTop (0:ℝ)] with A ha hA
  have he := (div_le_iff₀ (by positivity : 0 < γ^4)).mp ha
  have hh : γ*A/4 ≤ Real.exp (γ*A/4) := by linarith only [Real.add_one_le_exp (γ*A/4)]
  have hs := pow_le_pow_left₀ (by positivity) hh 4
  rw [show (4:ℕ) = 2*2 by decide,pow_mul (Real.exp _),sq (Real.exp _),← Real.exp_add,
    sq (Real.exp _),←Real.exp_add,
    show γ*A/4 + γ*A/4 + (γ*A/4 + γ*A/4) = γ*A by ring] at hs
  refine le_trans ?_ hs
  change _ ≤ (γ*A/4)^4
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hA 3)]

theorem link_reserve (m : Method q.setup) (hk : 0 < κ) (C : ℝ)
    {δ γ : ℝ} (hd : 0 < δ) (hg : δ ≤ γ) (hl : 4*δ ≤ κ*m.C) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {k J : ℕ}, k ≤ s.grid.k →
      ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ A → entryCharge m hk C Z J ≤ A →
      LinkBudget s k J hk (Real.exp (2*γ*A)^2) (Real.exp (-δ*A)) (gatePrice m hk C Z) := by
  let c := linkGain hk (gatePrice m hk C 1)
  have hc : 0 ≤ c := linkGain_nn hk (gatePrice_nonneg m hk C zero_le_one)
  filter_upwards [cube_allowance hd (q.setup.loss.K*c),eventually_ge_atTop (2:ℝ)]
    with A ha hA s k J hK Z hz hu he
  let H := linkGain hk (gatePrice m hk C Z)
  have hZ := gatePrice_nonneg m hk C (zero_le_one.trans hz)
  have hH : 0 ≤ H := linkGain_nn hk hZ
  have ht := s.pos
  have hg' := hd.trans_le hg
  refine ⟨one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)),hZ,
    (Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd]) ht.le),?_,?_,?_⟩
  · rw [←mul_pow,←Real.exp_add]
    apply one_le_pow₀
    rw [Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_right hg ht.le,mul_pos hd ht]
  · rw [sq,←Real.exp_add,Real.exp_le_exp]
    have hn : A ≤ 2*(⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A,hA]
    unfold rangeFactor
    linarith only [hk,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg ⌊A⌋₊),
      mul_le_mul_of_nonneg_left hn hd.le]
  have hk' : (k:ℝ) ≤ q.setup.loss.K*A := (Nat.cast_le.mpr hK).trans s.grid.count
  have hH' : H ≤ c*A := (charge_factor m hk C hz).trans (mul_le_mul_of_nonneg_left hu hc)
  have hn : 0 ≤ q.setup.loss.K*A := (Nat.cast_nonneg _).trans hk'
  have he' : scaleGain q H J ≤ A/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
    exact he
  refine (mul_le_mul
    (mul_le_mul he' hk' (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right hH' (Real.exp_pos _).le)
    (mul_nonneg hH (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [neg_mul,Real.exp_neg]
  calc
    _ = (q.setup.loss.K*c*A^3 / Real.exp (δ*A))/2 := by rw [div_eq_mul_inv _ (Real.exp _)]; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one (Real.exp_pos _)).mpr ha) (by norm_num)

end Room
end Gauge
end Critical.Shield.Method.Vary
