import Critical.SpatialFourthLedgerAt
import Critical.TangentSlotNearSaving

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSlopePowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance slotSlopePowerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSlopePowerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

namespace PlaneCost
variable {d : ℝ}

theorem suppress_diverging (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {u : ℝ → ℝ} (he : Tendsto u atTop atTop) {θ : ℝ} (ht : historyExponent m + 22 ≤ θ) :
    ∀ᶠ A in atTop,
      let d := u A
      let U := amplitudeRate φ m A
      let F := Real.exp (-θ*A)
      let V := motionFactor m K (transportRate m A) U
      Cap d 1 (U*F*Real.exp (6*A)) ∧ Cap d 1 (V*F*Real.exp (6*A)) ∧
        Cap d 1 (U*F) ∧ Cap d 1 (V*F) := by
  let L := sizeRate φ + sizeRate m.d.φ
  let D := responseGain m * Board.sensorCost q K * (β/2)^2 + jitterRate * L
  let a := historyExponent m + 16
  have hh : 16 ≤ a := le_add_of_nonneg_left (historyExponent_nonneg m)
  have hl : 0 ≤ L := add_nonneg (sizeRate_nn φ) (sizeRate_nn m.d.φ)
  have hm := responseGain_nonneg m
  have hb := Board.sensorCost_nn q K
  have hj := jitter_nonneg
  have hd : 0 ≤ D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ),he.eventually (eventually_ge_atTop L),
    he.eventually (eventually_ge_atTop D)] with A ha hu hv
  let U := amplitudeRate φ m A
  let V := motionFactor m K (transportRate m A) U
  have hu₀ : 0 ≤ U := mul_nonneg hl (Real.exp_pos _).le
  have hv₀ : 0 ≤ V := motionFactor_nn m K
    (by unfold transportRate Shot.speed; positivity) hu₀
  have hU : U ≤ L * Real.exp (a*A) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hh]) ha)) hl
  have hV : V ≤ D * Real.exp (a*A) := by
    unfold D
    rw [add_mul,mul_assoc jitterRate L,mul_assoc (responseGain m * Board.sensorCost q K)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hU hj)
  have bound {b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : c ≤ u A)
      (hs : b ≤ c * Real.exp (a*A)) : Cap (u A) 1 (b*Real.exp (-θ*A)*Real.exp (6*A)) ∧
        Cap (u A) 1 (b*Real.exp (-θ*A)) := by
    have hg : b*Real.exp (-θ*A)*Real.exp (6*A) ≤ u A := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans (le_trans ?_ hd)
      rw [mul_assoc c,mul_assoc c,← Real.exp_add,← Real.exp_add]
      refine mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr ?_)
      rw [← add_mul,← add_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by unfold a; linarith only [ht]) ha
    exact ⟨Cap.init (by positivity) hg,Cap.init (by positivity)
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))).trans hg)⟩
  have h₁ := bound hl hu₀ hu hU
  have h₂ := bound hd hv₀ hv hV
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

theorem power_cost (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ A in atTop, K*A ≤ Real.exp (A^a) := by
  filter_upwards [Shot.Thermal.gain_power (θ:=2*a) (by positivity) zero_lt_one 1 K,
    eventually_gt_atTop (0:ℝ)] with A h hA
  simpa only [one_mul,pow_one,show 2*a/2=a by ring] using h hA (by linarith : A ≤ 2*A)
    (le_refl (A^((2*a)/2)))

theorem power_limits (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {r θ : ℝ} (hr : 0 < r) (ht : historyExponent m + 22 ≤ θ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}, s.Room w →
      ∀ k ≤ s.grid.k, Allowance s (Real.exp (A^r)) (Real.exp (A^r)) K
        (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)) (Real.exp (-θ*A)) k := by
  have he : Tendsto (fun A : ℝ => Real.exp (A^r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hr)
  filter_upwards [suppress_diverging φ m K he ht,eventually_ge_atTop (2:ℝ),power_cost 1 hr,
    power_cost q.setup.loss.K hr,he.eventually (eventually_ge_atTop 8),
    he.eventually (eventually_ge_atTop m.C),he.eventually (eventually_ge_atTop (responseGain m)),
    he.eventually (eventually_ge_atTop jitterRate),he.eventually (eventually_ge_atTop q.setup.M)]
    with A hs h₂ ha hk he hc hg hj hu s w _ k hl
  have hw : Real.exp (A^r) ≤ Real.exp (A^r)^2 := by
    exact le_self_pow₀ (by linarith only [he]) (by decide)
  rw [one_mul] at ha
  exact ⟨he,Cap.init (by positivity) ((Nat.floor_le (by linarith only [h₂] : 0 ≤ A)).trans ha),
    Cap.init (by positivity) ((Nat.cast_le.mpr hl).trans (s.grid.count.trans hk)),
    Cap.init m.size.le hc,Cap.init (responseGain_nonneg _) hg,Cap.init jitter_nonneg hj,
    Cap.init q.setup.nonneg hu,⟨(Real.exp_pos _).le,hw⟩,
    Cap.init (by positivity) (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hw⟩),
    hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩
end PlaneCost

end Room
end Gauge
end Critical.Shield.Method.Vary


