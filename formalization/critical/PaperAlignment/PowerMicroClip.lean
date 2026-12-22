import PaperAlignment.PowerMicroTail
import Critical.AnnulusClipping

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

theorem clip_lip (B a ε : ℝ) (f g : C(UnitTorus, ℂ)) (x : UnitTorus) :
    ‖clampedPotential B a ε f x - clampedPotential B a ε g x‖ ≤
      |FixedMass.coupling a ε| * ‖f x - g x‖ := by
  simp only [clampedPotential,ContinuousMap.coe_mk,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,neg_div]
  refine (Clipping.clip_lip (B/ε^2) _ _).trans ?_
  rw [← mul_sub,abs_mul,← Complex.sub_re]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

theorem clip_energy (B a ε : ℝ) (f g : C(UnitTorus, ℂ)) :
    (∫ x, ‖clampedPotential B a ε f x - clampedPotential B a ε g x‖^2) ≤
      (FixedMass.coupling a ε)^2 * (∫ x, ‖f x - g x‖^2) := by
  have hi (u v : C(UnitTorus, ℂ)) : Integrable (fun x => ‖u x - v x‖^2) volume :=
    ((u.continuous.sub v.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  refine integral_mono (hi _ _) ((hi f g).const_mul _) fun x => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (clip_lip B a ε f g x) 2).trans_eq ?_
  rw [mul_pow,sq_abs]

def scaledDiff (φ : UnitTorusMollifier) (k : ℕ) (u B a : ℝ) (z : Pair) : ℝ :=
  ∫ x, ‖clampedPotential B a u (φ.sample (Seed.copy W k) u z.1) x -
    clampedPotential B a u (φ.sample (Seed.copy W k) u z.2) x‖^2

/-- One event controls every clipping height and every real coupling strength. -/
theorem clipped_tail (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (hlim : ε ≤ 1) (y : UnitTorus)
    (hρ : 0 < ρ) (hr : ρ ≤ ε) {A Q : ℝ} (ha : 1 ≤ A) (hQ : 0 < Q)
    (hL : logCutoff ε = A) :
    ∃ E : Set Pair, MeasurableSet E ∧ (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
      ∀ z ∉ E, ∀ B a : ℝ, scaledDiff W φ k ε B a z ≤ a^2 * budget φ Q * (ρ/ε)^4 := by
  refine ⟨_,measurableSet_lt measurable_const (energy_meas W φ k ε),
    energy_tail W φ k hε hlim y hρ hr ha hQ,?_⟩
  intro z hz B a
  have hh : energy W φ k ε z ≤ budget φ Q*A*(ρ/ε)^4 := le_of_not_gt hz
  have hp := zero_lt_one.trans_le ha
  have hb : scaledDiff W φ k ε B a z ≤ (FixedMass.coupling a ε)^2 * energy W φ k ε z :=
    clip_energy B a ε (φ.sample (Seed.copy W k) ε z.1) (φ.sample (Seed.copy W k) ε z.2)
  refine hb.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_)
  rw [FixedMass.coupling,hL,div_pow,Real.sq_sqrt hp.le]
  field_simp
  <;> ring

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
