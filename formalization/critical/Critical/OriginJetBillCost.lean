import Critical.OriginJetWaveCost
import Critical.OriginJetBill
import Critical.OriginNoiseBill

/-! Mask derivatives on a logarithmic displacement. We truncate
only the input to the estimate. The derivative itself is unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originBillCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

def jetBill (ψ : UnitTorusMollifier) (σ : ℝ) (j : ℕ) (z : ℕ → Ω) :=
  h.totalBill σ j z * (σ^2*(h.data.g*‖ψ.sample (Seed.copy W 0) h.data.i.ε z‖))

theorem jetBill_nn (ψ : UnitTorusMollifier) (σ : ℝ) (j : ℕ) (z : ℕ → Ω) :
    0 ≤ h.jetBill ψ σ j z :=
  mul_nonneg (h.totalBill_nn σ j z) (mul_nonneg (sq_nonneg _)
    (mul_nonneg h.data.g_positive.le (norm_nonneg _)))

theorem jetBill_price (ψ : UnitTorusMollifier) (σ : ℝ) (j : ℕ)
    (hσ : σ ≤ 1) (hσ₀ : 0 < σ) {D E : ℝ} (hd : 0 < D)
    (hs : ∀ z, h.totalBill σ j z ≤ Real.exp A)
    (ha : (∫ z, h.totalBill σ j z ∂ν₀) ≤ E)
    (hy : Paid (ν₁) (tailField ψ (Seed.copy W 0) h.data.i h.data.g D) (Real.exp (-4*A))) :
    Paid (ν₁) (h.jetBill ψ σ j) (D*(σ^2/h.data.i.ε^2)*E + Real.exp (-3*A)) := by
  have hc : Paid (ν₁) (h.totalBill σ j) E :=
    ⟨_,h.totalBill_int σ j,ha,.of_forall fun z => (abs_of_nonneg (h.totalBill_nn σ j z)).le⟩
  have hh := hy.mul (Real.exp_pos A).le
  rw [← Real.exp_add,show A + -4*A = -3*A by ring] at hh
  refine (hc.mul (by positivity : 0 ≤ D*(σ^2/h.data.i.ε^2))).combine hh (.of_forall fun z => ?_)
  rw [abs_of_nonneg (h.jetBill_nn ψ σ j z),jetBill,abs_mul (Real.exp A),
    abs_of_pos (Real.exp_pos _)]
  have he := tail_norm ψ (Seed.copy W 0) (i := h.data.i) (g := h.data.g) hd.le z
  have ht := h.totalBill_nn σ j z
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ht).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add (le_trans (le_of_eq ?_) (le_abs_self _)) ?_
  · ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right ht
      (pow_le_one₀ hσ₀.le hσ)).trans (hs z)) (abs_nonneg _)

theorem jetBill_averaged (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
    s.grid.t j ≤ σ^2 → σ ≤ 1 → h.Activation j (Real.exp (-b*A)) →
    Paid (ν₁) (h.jetBill ψ σ j) (root N^(-105:ℤ)) := by
  obtain ⟨D,hD,ht⟩ := jet_tail W φ ψ m B J
  filter_upwards [ht,short_exp (b:=3) (by norm_num),short_exp (half_pos hb),
    grows.eventually (eventually_ge_atTop D),grows.eventually (eventually_ge_atTop (2:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    bill_ceiling W φ m B,bill_exp W φ m B hb] with N h₁ h₂ h₃ hd hx he hs ha
  intro A θ s w h hw p j hj σ ht hσ hu
  have hc := h.jetBill_price ψ σ j hσ (p.pos (Nat.zero_le _)) hD
    (hs h p j hj ht) (ha h p j hj ht hu) (h₁ h hw p)
  have he' : Scale (root N) 3 (σ^2/h.data.i.ε^2) := by
    refine ⟨hx,by positivity,?_⟩
    refine (h.shot_ratio hw p).trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_)
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    ring
  exact hc.raise ((((Scale.fixed hx hD.le hd).mul he').mul (h₃ p.low)).add (h₂ p.low)
    (l:=-105) (by decide) (by decide)).le

end Room
end Gauge
end Critical.Shield.Method.Vary
