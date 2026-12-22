import Critical.SpatialFourthSuppress

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthLimitSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthLimitBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

theorem eventual_linear (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ A in atTop, K*A ≤ Real.exp (r*A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) r hr).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with A ha
  simp only [Real.rpow_one,← mul_assoc,neg_mul] at ha
  rwa [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at ha

theorem limits (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {r θ : ℝ} (hr : 0 < r) (ht : historyExponent m + 22 ≤ θ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}, s.Room w →
      ∀ k ≤ s.grid.k, Allowance s (Real.exp (r*A)) (Real.exp (r*(-w.1))) K
        (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)) (Real.exp (-θ*A)) k := by
  have he : Tendsto (fun A : ℝ => Real.exp (r*A)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
  filter_upwards [suppress φ m K hr ht,eventually_ge_atTop (2:ℝ),eventual_linear 1 hr,
    eventual_linear q.setup.loss.K hr,he.eventually (eventually_ge_atTop 8),
    he.eventually (eventually_ge_atTop m.C),he.eventually (eventually_ge_atTop (responseGain m)),
    he.eventually (eventually_ge_atTop jitterRate),he.eventually (eventually_ge_atTop q.setup.M)]
    with A hs h₂ ha hk he hc hg hj hu s w h k hl
  have hw : Real.exp (r*(-w.1)) ≤ Real.exp (r*A)^2 := by
    rw [sq,← Real.exp_add,Real.exp_le_exp,← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.hi,h₂]) hr.le
  rw [one_mul] at ha
  exact ⟨he,Cap.init (by positivity) ((Nat.floor_le (by linarith only [h₂] : 0 ≤ A)).trans ha),
    Cap.init (by positivity) ((Nat.cast_le.mpr hl).trans (s.grid.count.trans hk)),
    Cap.init m.size.le hc,Cap.init (responseGain_nonneg _) hg,Cap.init jitter_nonneg hj,
    Cap.init q.setup.nonneg hu,⟨(Real.exp_pos _).le,hw⟩,
    Cap.init (by positivity) (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hw⟩),
    hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩

theorem Allowance.fee_le {r γ : ℝ} (p : Allowance s (Real.exp (r*A)) C K U V S F k)
    (J : ℕ) (hγ : (degree J : ℝ)*r ≤ γ) :
    FeedbackGain s C k J*k*(blockFactor s C*Real.exp (-γ*A)) ≤ 1/2 ∧
    terminalPrice s C K U V S F k J ≤ Real.exp (γ*A) := by
  have hh : Real.exp (r*A)^degree J ≤ Real.exp (γ*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hγ s.pos.le
  refine ⟨?_,(p.sensor J).trans hh⟩
  rw [neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num),
    one_mul]
  exact le_trans (le_of_eq (by ring)) ((p.stability J).trans hh)

end PlaneCost

end Room
end Gauge
end Critical.Shield.Method.Vary
