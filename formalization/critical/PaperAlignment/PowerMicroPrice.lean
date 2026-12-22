import PaperAlignment.PowerMicroSup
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

theorem noise_supremum_price (φ : UnitTorusMollifier) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A ε ρ : ℝ}, 8192 ≤ A → Real.exp (-(2*A)) ≤ ε → ε ≤ 1 →
      0 < ρ → ∀ (y : UnitTorus) (k : ℕ),
      ∃ E : Set Pair, MeasurableSet E ∧
        (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
        ∀ᵐ z ∂insideRefresh W y ρ, z ∉ E → ∀ x : UnitTorus,
          ‖noiseDiff W φ k ε (z,x)‖ ≤ (C/ε^2*(ρ/ε)^2)*Real.sqrt A := by
  obtain ⟨C,hC,hh⟩ := noise_sup W φ
  refine ⟨C*Real.sqrt (Q+16),by positivity,?_⟩
  intro A ε ρ ha hε hu hρ y k
  have hp := (Real.exp_pos _).trans_le hε
  have hA : 0 < A := by linarith
  have h₀ : 1 ≤ (Q+16)*A := by nlinarith
  obtain ⟨E,hE,he,hg⟩ := hh hp hu hρ (Real.one_le_sqrt.mpr h₀) y k
  refine ⟨E,hE,he.trans ?_,?_⟩
  · have hl : 2/ε ≤ 2*Real.exp (2*A) :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hε).trans_eq
        (by rw [Real.exp_neg,div_inv_eq_mul])
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hb : (32832:ℝ) ≤ Real.exp (8*A) := by linarith only [ha,Real.add_one_le_exp (8*A)]
    rw [Real.sq_sqrt (zero_le_one.trans h₀),mul_pow,← Real.exp_nat_mul]
    calc
      _ = 32832 * (Real.exp (8*A)*Real.exp (-((Q+16)*A))) := by push_cast; ring_nf
      _ ≤ Real.exp (8*A) * (Real.exp (8*A)*Real.exp (-((Q+16)*A))) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1;ring
  filter_upwards [hg] with z hz hf x
  exact (hz hf x).trans_eq (by rw [Real.sqrt_mul (by positivity : 0 ≤ Q+16)];ring)

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
