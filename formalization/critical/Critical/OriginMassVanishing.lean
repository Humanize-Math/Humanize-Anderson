import Critical.OriginMassRates

/-! The two commutators involving the screened inverse cost at most
a ninth power of the squared radius ratio. This leaves ten powers
of the hundredth root of the macroscopic length. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassVanishingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def liftFactor (q : Plan β) (B : ℝ) :=
  1024+β⁻¹ + 8000000*(q.setup.potential*(8*((2+1)+B+1)*Real.exp 2))

theorem lift_rate (hp : w ∈ Plate β J A) (p : Fit N A θ)
    (hs : Small (root N) w.2.1.2.1 (stretch N A θ (-w.1)))
    (hq : w.2.1.2.1^2*N ≤ 64)
    {t : ℝ} (ht : t = Tangent.Radii.radius N A θ 0 ^ 2)
    (he : (j:ℝ)*layerCharge s t R*h.data.i.ε^2*Real.sqrt N ≤ 1) :
    0 ≤ h.liftCost j R t ∧
    h.liftCost j R t * root N ^ 10 ≤
      1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1) := by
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
  have hT : T ≤ x^4 := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 2
    rw [← pow_mul,show 2*2=4 by decide] at hh
    unfold T ε
    rw [ht,data,record_scale,← div_pow]
    exact hh
  have hT' : 0 ≤ T := div_nonneg ht'.le (sq_nonneg _)
  have hB := (s.start 0).hb
  have hm := q.setup.bound
  have hβ := q.beta
  have hD : prefactor s t ≤ liftFactor q B*x^4 := by
    let V := q.setup.potential/s.startTime
    have hs' : V*ε^2 ≤ q.setup.potential*(8*((2+1)+B+1)*Real.exp 2) := h.mass_spread hl
    have he'' : 8000000*V*t = 8000000*(V*ε^2)*T := by unfold T; field_simp; ring
    rw [prefactor,liftFactor,add_mul,he'']
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
      (mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) hT hT' (by positivity))
  let D := liftFactor q B
  have hd : 0 ≤ D := by unfold D liftFactor; positivity
  let Y := h.startCost+j*layerCharge s t R
  calc
    _ = 1600*(prefactor s t)^9*T*((Y*ε^2)*x^50)/x^40 := by
      change 4*(400*(prefactor s t)^9*t*Y)*x^10 = _
      unfold T
      field_simp
      ring
    _ ≤ 1600*(D*x^4)^9*x^4*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)/x^40 :=
      div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hD 9) (by norm_num))
          hT hT' (by positivity)) hc (by unfold Y; positivity) (by positivity)) (by positivity)
    _ = _ := by
      change _ = 1600*D^9*_
      field_simp
      ring

theorem lift_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j ≤ s.grid.k, let t := Tangent.Radii.radius N A θ 0 ^ 2
                    let L := h.liftCost j (Real.exp (-b*A)) t
                    (1/t)*(4*t*L*(2+L)) ≤ 1/100 := by
  let C := 1600*liftFactor q B^9*(8*Real.sqrt (Outer.energyPrice φ)+128*|J|+1)
  filter_upwards [layer_control (W := W) (φ := φ) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2000*C))] with N hN h₁ h₂ h₃
  intro A θ m s w h hp p hq j hj t L
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht : 0 < t := sq_pos_of_pos (p.pos (Nat.zero_le _))
  obtain ⟨h₀,hc⟩ := h.lift_rate hp p (small p hl hu h₁ h₂ hg hq) hq rfl
    (hN h p.low hl ht j hj)
  change 0 ≤ L at h₀
  change L*root N^10 ≤ C at hc
  have hx : 1 ≤ root N := by linarith only [h₁]
  have hl' : L ≤ 1/2000 := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
    linarith only [hc,h₃,mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)) h₀]
  rw [show (1/t)*(4*t*L*(2+L)) = 4*L*(2+L) by field_simp; ring]
  nlinarith only [h₀,hl',mul_le_mul_of_nonneg_left hl' h₀]

end Room
end Gauge
end Critical.Shield.Method.Vary
