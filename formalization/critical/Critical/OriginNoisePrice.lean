import Critical.OriginNoiseRates
import Critical.OriginNoiseBill

/-! The mixed noise and kinetic variation requires the precise
hundredth power scale. Retain the fixed rounding cost. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoisePriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem noise_arithmetic {ε x t U L D C E : ℝ} (hi : 0 < ε) (hx : 1 ≤ x)
    (_ht : 0 < t) (hB : 0 ≤ B) (hE : 0 ≤ E) (hu : 0 ≤ U) (hl : 0 ≤ L)
    (hT : t/ε^2 ≤ E*x^2) (hU : U*ε^2*x^50 ≤ C) (hL : L*x^30 ≤ D)
    (hs : 100*(16*B*E*D^2+8*E*C*D) ≤ x) :
    (16*t*(B/ε^2)*L^2+8*t*U*L)*x^50 ≤ 1/100 := by
  have hp := zero_lt_one.trans_le hx
  have hC : 0 ≤ C := le_trans (by positivity) hU
  have hD : 0 ≤ D := le_trans (by positivity) hL
  have h₁ := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 9)) hE)
  have h₂ := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 29)) hE)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = 16*B*(t/ε^2)*(L*x^30)^2/x^9+8*(t/ε^2)*(U*ε^2*x^50)*(L*x^30)/x^29 := by
      field_simp
      ring
    _ ≤ 16*B*(E*x^9)*D^2/x^9+8*(E*x^29)*C*D/x^29 := by gcongr
    _ = 16*B*E*D^2+8*E*C*D := by field_simp; ring
    _ ≤ _ := by linarith only [hs]

theorem noise_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ → w.2.1.2.1^2*N ≤ 64 →
    ∀ j < s.grid.k, let σ := Tangent.Radii.radius N A θ 0
                    let L := h.liftCost j (Real.exp (-b*A)) (σ^2)
                    s.grid.t j ≤ σ^2 → h.Activation j (Real.exp (-b*A)) →
                    ((16*σ^2*(B/h.data.i.ε^2)*L^2+8*σ^2*h.startCost*L) +
                      (∫ z, h.totalBill σ j z ∂ν₀) * (σ^2*(B/h.data.i.ε^2)))*
                      root N^50 ≤ 1/50 := by
  let C := 8*Real.sqrt (Outer.energyPrice φ)+128*|J|
  let D := physicalFactor q B J φ
  let E := (Real.exp 1)^2
  filter_upwards [layer_control (W := W) (φ := φ) q B hb,
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (100*(16*B*E*D^2+8*E*C*D))),
    bill_weighted W φ m B hb (C := |B| *E) (by unfold E; positivity) 52] with N hN h₁ h₂ h₃ h₄
  intro A θ s w h hp p hq j hj σ L ht ha
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl,hu⟩ := Plate.limits hp (hn.le.trans p.low)
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have ht' : 0 < σ^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  have hs := small p hl hu h₁ h₂ hg hq
  obtain ⟨h₀,hc⟩ := h.physical_lift hp p hs hq rfl (hN h p.low hl ht' j hj.le)
  have he' : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hU := h.noise_control hp p.positive.le h.data.g_positive (by rwa [he'])
  rw [← fifty hn] at hU
  have he : 0 ≤ E := sq_nonneg _
  have hB := (s.start 0).hb
  have hT := h.shot_ratio hp p
  have hq' := noise_arithmetic h.data.i.positive hs.unit ht' hB.le he h.startCost_nn h₀
    hT hU hc h₃
  have hh : σ^2*(B/h.data.i.ε^2)*root N^50 ≤ |B| *E*root N^52 := by
    calc
      _ = B*(σ^2/h.data.i.ε^2)*root N^50 := by ring
      _ ≤ |B| *(E*root N^2)*root N^50 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) hT
          (by positivity) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  have hi := (mul_le_mul_of_nonneg_left hh (integral_nonneg (μ := ν₀)
    (h.totalBill_nn σ j))).trans (h₄ h p j hj ht ha)
  rw [add_mul,mul_assoc (∫ z, h.totalBill σ j z ∂ν₀)]
  exact (add_le_add hq' hi).trans_eq (by norm_num)

end Room
end Gauge
end Critical.Shield.Method.Vary
