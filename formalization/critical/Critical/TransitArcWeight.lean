import Critical.TransitArcCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

include b in
theorem harmonic_weight (g : s.Room u) (ha : -A ≤ y) (ht : t₀ ≤ β/2)
    (hk : lowProbe k) (hf : ∀ z, |F z| ≤ X^6) (z : ℕ → Ω) :
    |F z*(p.harmonic k w z - p.harmonic k u z)| ≤
      (X^15 * Real.exp (historyExponent m*A)) * charge X h g z := by
  have hp := b.pos
  have hd := p.harmonic_inverse h b g ht z
  have he := (Meter.entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one k) _).trans hd
  rw [p.harmonic_eq k h,p.harmonic_eq k g,Meter.diagonal,Meter.diagonal,
    sub_sub_sub_cancel_right,← mul_sub,← Meter.entry_sub,abs_mul,abs_mul,abs_pow]
  exact (mul_le_mul (hf z) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
    (harmonic_reference b ha hk) 2) he (abs_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans_eq (by ring)

include b in
theorem harmonic_weight_square (g : s.Room u) (ha : -A ≤ y) (ht : t₀ ≤ β/2)
    (hk : lowProbe k) (hm : Measurable F) (hf : ∀ z, |F z| ≤ X^6)
    (hr : 0 < R) (hr' : R ≤ 1) (hu : RollingNoise.Box.Fits R h.indexScale)
    (hv : RollingNoise.Box.Fits R g.indexScale) :
    let Ψ (z : ℕ → Ω) := F z * (p.harmonic k w z - p.harmonic k u z)
    Integrable (fun z => Ψ z^2) ν₀ ∧
      (∫ z, Ψ z^2 ∂ν₀) ≤ X^44 * Real.exp (historyExponent m*A)^2 * dist w u ^ 2 := by
  intro Ψ
  obtain ⟨hi,hd⟩ := charge_second b h g hr hr' hu hv
  let H := X^15 * Real.exp (historyExponent m*A)
  have hb (z : ℕ → Ω) : Ψ z ^ 2 ≤ H^2*charge X h g z^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (p.harmonic_weight h b g ha ht hk hf z) _
  have hx : Integrable (fun z => Ψ z ^ 2) ν₀ := by
    refine (hi.const_mul (H^2)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((hm.mul ((p.harmonic_meas k w).sub (p.harmonic_meas k u))).pow_const _).aestronglyMeasurable
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb z
  refine ⟨hx,(integral_mono hx (hi.const_mul (H^2)) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by unfold H; ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
