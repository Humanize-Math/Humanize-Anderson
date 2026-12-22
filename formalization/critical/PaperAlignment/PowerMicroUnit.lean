import PaperAlignment.PowerMicroPrice
import Critical.TransitArcGreenBuffer

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)

theorem normalized_sup (φ : UnitTorusMollifier) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A τ ε ρ a : ℝ}, 8192 ≤ A → Real.exp (-(2*A)) ≤ ε → ε ≤ 1 →
      0 < τ → τ ≤ ε^2 → 0 < ρ → ρ ≤ a*Real.sqrt τ → ∀ (y : UnitTorus) (k : ℕ),
      ∃ E : Set Pair, MeasurableSet E ∧
        (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
        ∀ᵐ z ∂insideRefresh W y ρ, z ∉ E → ∀ x : UnitTorus,
          ‖noiseDiff W φ k ε (z,x)‖ ≤ (C*a^2/τ)*Real.sqrt A := by
  obtain ⟨C,hC,hh⟩ := noise_supremum_price W φ hQ
  refine ⟨C,hC,?_⟩
  intro A τ ε ρ a ha hε hu hτ ht hρ hr y k
  obtain ⟨E,hE,he,hg⟩ := hh ha hε hu hρ y k
  have hp := (Real.exp_pos _).trans_le hε
  have hv : 0 ≤ a := nonneg_of_mul_nonneg_left (hρ.le.trans hr) (Real.sqrt_pos.mpr hτ)
  have hl : ρ/ε ≤ a := (div_le_iff₀ hp).mpr
    (hr.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hp.le,ht⟩) hv))
  refine ⟨E,hE,he,?_⟩
  filter_upwards [hg] with z hz hf x
  refine (hz hf x).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul (div_le_div_of_nonneg_left hC.le hτ ht)
    (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg _) (by positivity)

theorem tau_lower (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {β : ℝ} {q : Plan β} {m : Method q.setup}
      {φ : UnitTorusMollifier} (s : Gauge W φ m B A), Real.exp (-(2*A)) ≤ Real.sqrt s.startTime := by
  let c := Critical.Collar.ratio (2+1) B
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Real.sqrt c))]
    with A ha β q m φ s
  have hp : 0 < c := Critical.Collar.ratio_pos (by norm_num) (s.start 0).hb
  have hc : Real.exp (-A)^2 ≤ c*(s.startTime/2) := by
    have hh := Critical.Collar.floor_ratio (by norm_num : (0:ℝ) ≤ 2+1) (s.start 0).hb
      (record s.pos (0:Trajectory.Body)).i
    rw [record_scale] at hh
    exact hh
  have ht := s.startTime_pos
  have he : Real.exp (-A) ≤ Real.sqrt c * Real.sqrt s.startTime := by
    rw [← Real.sqrt_mul hp.le,Real.le_sqrt (Real.exp_pos _).le (by positivity)]
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hp.le)
  rw [show -(2*A) = -A-A by ring,Real.exp_sub,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
