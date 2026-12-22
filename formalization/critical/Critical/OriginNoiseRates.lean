import Critical.OriginNoiseVector

/-! The mixed noise and kinetic variation requires the precise
hundredth power scale. Retain the fixed rounding cost. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseRatesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def physicalFactor (q : Plan β) (B J : ℝ) (φ : UnitTorusMollifier) :=
  1600*liftFactor q B^9*(Real.exp 1)^20*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)

theorem shot_ratio (hp : w ∈ Plate β J A) (p : Fit N A θ) :
    Tangent.Radii.radius N A θ 0 ^ 2/h.data.i.ε^2 ≤ (Real.exp 1)^2 * root N ^ 2 := by
  obtain ⟨hl,hu⟩ := Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)
  have he := p.stretch_range hl hu
  rw [data,record_scale,← div_pow,← mul_pow]
  exact pow_le_pow_left₀ (div_nonneg (p.pos (Nat.zero_le _)).le (Real.exp_pos _).le) he.2 2

theorem physical_lift (hp : w ∈ Plate β J A) (p : Fit N A θ)
    (hs : Small (root N) w.2.1.2.1 (stretch N A θ (-w.1)))
    (hq : w.2.1.2.1^2*N ≤ 64)
    {t : ℝ} (ht : t = Tangent.Radii.radius N A θ 0 ^ 2)
    (he : (j:ℝ)*layerCharge s t R*h.data.i.ε^2*Real.sqrt N ≤ 1) :
    0 ≤ h.liftCost j R t ∧
    h.liftCost j R t * root N ^ 30 ≤ physicalFactor q B J φ := by
  let x := root N
  let ε := h.data.i.ε
  let T := t/ε^2
  have hn := zero_lt_one.trans p.positive
  have ht' : 0 < t := ht.symm ▸ sq_pos_of_pos (p.pos (Nat.zero_le _))
  have hi : 0 < ε := h.data.i.positive
  have hx : 1 ≤ x := hs.unit
  have hx' := zero_lt_one.trans_le hx
  have hp' := (prefactor_le s ht').1
  have h₀ : 0 ≤ prefactor s t := by linarith only [hp']
  have hv : 0 ≤ layerCharge s t R := by unfold layerCharge; positivity
  have hj : 0 ≤ h.startCost+j*layerCharge s t R :=
    add_nonneg h.startCost_nn (mul_nonneg (Nat.cast_nonneg _) hv)
  constructor
  · unfold liftCost
    positivity
  obtain ⟨hl,_⟩ := Plate.limits hp (hn.le.trans p.low)
  have he' : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hc := add_le_add (h.noise_control hp p.positive.le (he'.symm ▸ hs.positive)
    (by rwa [he'])) he
  rw [← add_mul,← add_mul,← fifty hn] at hc
  have hT : T ≤ (Real.exp 1)^2*x^2 := by
    unfold T
    rw [ht]
    exact h.shot_ratio hp p
  have hT' : 0 ≤ T := div_nonneg ht'.le (sq_nonneg _)
  have hB := (s.start 0).hb
  have hm := q.setup.bound
  have hβ := q.beta
  have hD : prefactor s t ≤ liftFactor q B*((Real.exp 1)^2*x^2) := by
    let V := q.setup.potential/s.startTime
    have hs' : V*ε^2 ≤ q.setup.potential*(8*((2+1)+B+1)*Real.exp 2) := h.mass_spread hl
    have he'' : 8000000*V*t = 8000000*(V*ε^2)*T := by unfold T; field_simp; ring
    rw [prefactor,liftFactor,add_mul,he'']
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (Real.one_le_exp_iff.mpr zero_le_one)) (one_le_pow₀ hx)))
      (mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hT hT' (by positivity))
  let D := liftFactor q B
  have hd : 0 ≤ D := by unfold D liftFactor; positivity
  let Y := h.startCost+j*layerCharge s t R
  calc
    _ = 1600*(prefactor s t)^9*T*((Y*ε^2)*x^50)/x^20 := by
      change 4*(400*(prefactor s t)^9*t*Y)*x^30 = _
      unfold T
      field_simp
      ring
    _ ≤ 1600*(D*((Real.exp 1)^2*x^2))^9*((Real.exp 1)^2*x^2)*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)/x^20 :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hD 9) (by norm_num))
          hT hT' (by positivity)) hc (by unfold Y; positivity) (by positivity)) (by positivity)
    _ = _ := by
      unfold physicalFactor D
      generalize Real.exp 1 = E
      field_simp
      ring

end Room
end Gauge
end Critical.Shield.Method.Vary
