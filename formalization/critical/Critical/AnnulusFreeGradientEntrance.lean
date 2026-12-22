import Critical.AnnulusFreeGradientSeedCharge
import Critical.AnnulusFreeGradientBeamSupport
import Critical.AnnulusFreeGradientResolved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntranceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Shot.Backheat Tangent.Cylindrical.Channel

variable {Z b H₀ G : ℝ} {n : ℕ} {hj : j < s.grid.k} {h}

def entrancePrice (m : Method q.setup) (hk : 0 < κ) (Z A g : ℝ) :=
  (earlyPrice m hk Z * Real.sqrt (decayVolume hk)+1)*|g| +
    jitterRate * (⌊A⌋₊:ℝ)⁻¹

theorem entrancePrice_nn (m : Method q.setup) (hk : 0 < κ) (hz : 0 ≤ Z) (A g : ℝ) :
    0 ≤ entrancePrice m hk Z A g := by
  have := earlyPrice_nonneg m hk hz
  have := jitter_nonneg
  unfold entrancePrice
  positivity

theorem Panel.entrance (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hk : 0 < κ) (hz : 0 ≤ Z)
    (hr : 0 < r) (ha : |a| * (r₁) ≤ κ*r)
    (hc : h.Resolved n k z)
    (ht : earlyError s κ F * ‖(h.channels 0 0).lift‖ ≤ τ)
    (hv : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      (2*κ) (r₁) (Z*(r₁)^4))
    (d : Directions n) (c : UnitTorus) (hG : 0 ≤ G)
    (h₁ : weightedEnergy a r c (h.seedSheet (coord n) d) ≤ |w.2.1.2.1| * G)
    (h₂ : ‖tilt a r c (h.seedSheet (coord n) d)‖ ≤ |w.2.1.2.1| * G * ‖(h.channels 0 0).lift‖)
    (h₃ : weightedEnergy a r c (h.jitterSheet (coord n) j z d) ≤
      jitterRate * (⌊A⌋₊:ℝ)⁻¹ * τ * G) :
    weightedEnergy a r c (h.incoming (coord n) z d j) ≤
      entrancePrice m hk Z A w.2.1.2.1 * τ * G := by
  have he := (hc d).2 0 (Nat.zero_le _)
  rw [Finset.range_zero,Finset.sum_empty,add_zero] at he
  rw [incoming,he,←tilt_energy,map_add]
  refine (pulse_add _ _).trans ?_
  rw [tilt_energy,tilt_energy]
  have hs := p.seed_charge hp hk hz hr ha (h.seedSheet (coord n) d) c hv
  have ht' := s.grid.pos (j+1)
  have he' := earlyPrice_nonneg m hk hz
  have h₄ : 0 ≤ earlyError s κ F := by
    have := responseGain_nonneg m
    have := p.nonneg
    unfold earlyError
    positivity
  refine (add_le_add (hs.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ h₄))) h₃).trans ?_
  have hb := mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg w.2.1.2.1) hG)
  unfold entrancePrice
  linarith only [hb]

end Room
end Gauge
end Critical.Shield.Method.Vary
