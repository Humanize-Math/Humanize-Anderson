import Critical.OriginTouchReceiptPair

import Critical.OriginTouchVelocityL2

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchReportTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise Shield.RollingNoise.Six Tangent.Origin
variable {U₀ : Ω → ℝ} {Q : KineticMatrix} {α : ℝ}

def Report (P : ProbabilityMeasure Ω) (U : Ω → ℝ) (F : ℝ → Ω → ℂ) (s t α : ℝ) : Prop :=
  (∀ᶠ h : ℝ in 𝓝[≠] 0,
    s*(∫ z, ‖((h*U z:ℝ):ℂ)-(F h z-F 0 z)‖ ∂(P : Measure Ω)) ≤ |h| * (t^2*α^4)) ∧
  ((∫ z,U z ∂(P : Measure Ω)) = 0 →
    SquareBound (P : Measure Ω) U (t*α) ∧
      ∀ᶠ h : ℝ in 𝓝[≠] 0, SquareBound (P : Measure Ω)
        (fun z => Tangent.Origin.deviation h (U z) (centeredRead P (F 0) z) (centeredRead P (F h) z))
        (|h| * (t*α^4/16)))

theorem report {D₀ : Ω → ℂ} {F X : ℝ → Ω → ℂ} (ht : 1 ≤ t)
    (hα : 0 < α) (hα' : α ≤ 1) (hs : 0 < s) (hu : s ≤ 1)
    (hi : Integrable U₀ μ)
    (h₁ : ∀ h, Integrable (F h) μ)
    (h₂ : Receipt P s (t*α^4/32) (fun z => D₀ z - (U₀ z:ℂ)))
    (h₃ : Integrable D₀ μ) (h₄ : RMS P (centeredRead P D₀) (t*α/64))
    (h₅ : ∀ᶠ h : ℝ in 𝓝[≠] 0, RMS P (fun z => X h z - D₀ z) (t*α^4/64))
    (h₆ : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ ∀ z, (h⁻¹:ℂ)*(F h z-F 0 z) = X h z) :
    Report P U₀ F s t α := by
  let R (h : ℝ) (z : Ω) := X h z - (U₀ z:ℂ)
  have he : ∀ᶠ h : ℝ in 𝓝[≠] 0, Receipt P s (t*α^4/16) (R h) ∧
      ∀ z, F h z-F 0 z-((h*U₀ z:ℝ):ℂ) = (h:ℂ)*R h z := by
    filter_upwards [h₅,h₆] with h hh hq
    refine ⟨?_,?_⟩
    · have hp := h₂.less (Receipt.rms hh hs.le hu).flip hs.le
      have hh' : (fun z => D₀ z-(U₀ z:ℂ)-(D₀ z-X h z)) = R h := by
        funext z;unfold R;abel
      rw [hh'] at hp
      exact hp.weaken (by linarith)
    · intro z
      change _ = (h:ℂ)*(X h z - (U₀ z:ℂ))
      rw [mul_sub,← hq.2 z,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq.1),
        Complex.ofReal_mul]
  have ht₀ := zero_lt_one.trans_le ht
  constructor
  · filter_upwards [he] with h hh
    exact (hh.1.amount hh.2).trans (mul_le_mul_of_nonneg_left
      (by rw [← div_mul_eq_mul_div];exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (abs_nonneg h))
  intro hz
  constructor
  · refine (h₂.velocity hi hz h₃ h₄).relax ?_
    have h₇ := mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hα.le hα' (by decide : (4:ℕ) ≠ 0)) ht₀.le
    linarith only [h₇,mul_pos ht₀ hα]
  filter_upwards [he] with h hh
  exact hh.1.difference hh.2 hi hz (h₁ h) (h₁ 0)
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

