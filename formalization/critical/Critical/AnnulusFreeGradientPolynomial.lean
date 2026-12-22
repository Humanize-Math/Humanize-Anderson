import Critical.AnnulusFreeGradientEntranceLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradPolynomialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem charge_factor (m : Method q.setup) (hk : 0 < κ) (C : ℝ)
    {Z : ℝ} (hZ : 1 ≤ Z) :
    linkGain hk (gatePrice m hk C Z) ≤ linkGain hk (gatePrice m hk C 1)*Z := by
  have hh := responseGain_nonneg m
  have hp := q.setup.nonneg
  have hs : gatePrice m hk C Z ≤ gatePrice m hk C 1 * Z := by
    unfold gatePrice probeUnit
    rw [mul_assoc (responseGain m * _ * _) _ Z]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul,mul_one,one_mul]
    exact add_le_add le_rfl hZ
  unfold linkGain
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3))
    (Real.sqrt_nonneg _)).trans_eq ?_
  ring

theorem entry_factor (m : Method q.setup) (hk : 0 < κ) (C : ℝ)
    (J : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    entryCharge m hk C Z J ≤ entryCharge m hk C 1 J * Z^(J+1) := by
  have hp := scaleBound_pos q
  have hu := linkGain_nn hk (gatePrice_nonneg m hk C (zero_le_one.trans hZ))
  have hs := mul_le_mul_of_nonneg_right (charge_factor m hk C hZ) hp.le
  unfold entryCharge scaleGain
  rw [mul_assoc (2:ℝ),← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
  rw [add_mul,one_mul,mul_right_comm _ (scaleBound q)]
  exact add_le_add hZ hs

theorem jitter_adjust (hA : 1 ≤ A) {g : ℝ} (hg : 1 ≤ g*A) :
    (⌊A⌋₊:ℝ)⁻¹ ≤ 2*g := by
  have hd : 1 ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff A).mpr hA
  have ht := zero_lt_one.trans_le hA
  have he : 0 ≤ g := nonneg_of_mul_nonneg_left (zero_le_one.trans hg) ht
  rw [←one_div,div_le_iff₀ (zero_lt_one.trans_le hd)]
  have hu : A ≤ 2*(⌊A⌋₊:ℝ) := by linarith only [hd,Nat.lt_floor_add_one A]
  linarith only [hg,mul_le_mul_of_nonneg_left hu he]

def immediate (m : Method q.setup) (hk : 0 < κ) :=
  earlyPrice m hk 1 * Real.sqrt (decayVolume hk)+1 + 2*jitterRate

theorem entrance_factor (m : Method q.setup) (hk : 0 < κ)
    (hA : 1 ≤ A) {g Z : ℝ} (hg : 1 ≤ g*A) (hZ : 1 ≤ Z) :
    entrancePrice m hk Z A g ≤ immediate m hk * g * Z := by
  have hp := zero_lt_one.trans_le hA
  have he : 0 ≤ g := nonneg_of_mul_nonneg_left (zero_le_one.trans hg) hp
  have hi := jitter_nonneg
  have hu := mul_le_mul_of_nonneg_left (jitter_adjust hA hg) hi
  have hs : earlyPrice m hk Z = earlyPrice m hk 1 * Z := by
    unfold earlyPrice seedUnit
    ring
  unfold entrancePrice immediate
  rw [hs,abs_of_nonneg he]
  linarith only [hu,mul_le_mul_of_nonneg_left hZ (show 0 ≤ g + 2*jitterRate*g by positivity)]

end Room
end Gauge
end Critical.Shield.Method.Vary
