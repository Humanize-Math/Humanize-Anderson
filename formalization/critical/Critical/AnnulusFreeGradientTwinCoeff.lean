import Critical.AnnulusFreeGradientTwinForms
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinCoeffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Shot Spatial.Gate Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}


variable {c : ℝ}




variable {j : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "r₁" => Real.sqrt (τ)
local notation "σ₀" => s.grid.t (i+1)


variable {H : ℝ} {y : UnitTorus} {h}


private theorem twin_factor (hk : 0 < κ) (H : ℝ) (hz : 1 ≤ Z) :
    twinUnit hk H (twinMass κ Z) ≤ twinUnit hk H (twinMass κ 1) * Z^2 := by
  let T := twinMass κ 1
  have ht := twinMass_nn κ 1
  have hv : 0 ≤ baseVolume hk := decayVolume_nn _
  have he : twinMass κ Z = T*Z^4 := by unfold T twinMass;ring
  have h₀ : 0 ≤ Z := zero_le_one.trans hz
  have hh : 1 ≤ Z^4 := one_le_pow₀ hz
  rw [he,twinUnit,twinUnit]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  change H^2+2^8*(T*Z^4+T*Z^4)+baseVolume hk+T*Z^4 ≤
    (H^2+2^8*(T+T)+baseVolume hk+T)*(Z^2)^2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg H),
    mul_le_mul_of_nonneg_left hh hv]

theorem seed_pair_factor (hk : 0 < κ) (H : ℝ) (hz : 1 ≤ Z) :
    seedPairUnit hk H Z ≤ seedPairUnit hk H 1 * Z^2 := by
  have he : seedUnit hk Z ≤ seedUnit hk 1 * Z^2 := by
    unfold seedUnit
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide)) (by positivity)
  rw [seedPairUnit,seedPairUnit,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (twin_factor hk H hz) (by norm_num)) he

theorem layer_pair_factor (hk : 0 < κ) (C H : ℝ) (hz : 1 ≤ Z) :
    layerUnit hk C H Z ≤ layerUnit hk C H 1 * Z^2 := by
  have he : probeUnit hk C Z ≤ probeUnit hk C 1 * Z^2 := by
    unfold probeUnit
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide)) (by positivity)
  rw [layerUnit,layerUnit,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (twin_factor hk H hz) he) (by norm_num)

end Gauge.Room
end Critical.Shield.Method.Vary
