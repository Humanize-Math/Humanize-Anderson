import PaperAlignment.PowerMicroUnit
import PaperAlignment.PowerMicroStage
import Critical.AnnulusTapeFactor

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)

theorem weighted_aux {C : ℝ} (ha : 8192 ≤ A) (hC : 0 ≤ C) (hτ : 0 < t)
    {f g : ℂ} (h : ‖f-g‖ ≤ C*Real.sqrt A) :
    |(⌊A⌋₊:ℝ)⁻¹*(Real.sqrt t)^2*f.re - (⌊A⌋₊:ℝ)⁻¹*(Real.sqrt t)^2*g.re| ≤ t*(2*C) := by
  have hp : 1 ≤ A := by linarith
  have h₀ : 0 < (⌊A⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hp
  have h₁ : Real.sqrt A ≤ A := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hp]⟩
  have h₂ : (⌊A⌋₊:ℝ)⁻¹*Real.sqrt A ≤ 2 := by
    rw [inv_mul_le_iff₀ h₀]
    linarith only [h₁,Nat.lt_floor_add_one A,ha]
  rw [← mul_sub,abs_mul,Real.sq_sqrt hτ.le,abs_of_nonneg (by positivity : 0 ≤ (⌊A⌋₊:ℝ)⁻¹*t),
    ← Complex.sub_re]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hτ.le hC)]

variable {x : State}
theorem weighted_first (h : s.Room (-A,x,0)) (z z' : ℕ → Ω) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ u, ‖noiseDiff W φ 0 h.data.i.ε ((z,z'),u)‖ ≤ C*Real.sqrt A) :
    ‖h.source.V (restore W z) - h.source.V (restore W z')‖ ≤ 8*C := by
  have hp := s.pos
  have hL : h.data.i.length = A := by rw [data,record_length]; simp
  have hc : ‖FixedMass.coupling h.data.i.strength h.data.i.ε‖ ≤ 8/Real.sqrt A := by
    rw [FixedMass.coupling,show logCutoff h.data.i.ε = A from hL,Real.norm_of_nonneg
      (div_nonneg h.data.i.coupling_pos.le (Real.sqrt_nonneg _))]
    exact div_le_div_of_nonneg_right (h.data.size.strength.trans
      (by linarith only [Real.pi_le_four])) (Real.sqrt_nonneg _)
  rw [source,Seed.potential,Seed.potential,restore_field,restore_field]
  refine ((Clipping.initial_lip B h.data.i.strength h.data.i.ε (h.data.c-1)).dist_le_mul
    (φ.sample (Seed.copy W 0) h.data.i.ε z) (φ.sample (Seed.copy W 0) h.data.i.ε z')
    |>.trans ?_) |>.trans' (le_of_eq (dist_eq_norm _ _).symm)
  rw [dist_eq_norm]
  have hu : ‖φ.sample (Seed.copy W 0) h.data.i.ε z - φ.sample (Seed.copy W 0) h.data.i.ε z'‖ ≤
      C*Real.sqrt A := (ContinuousMap.norm_le _ (by positivity)).mpr hh
  exact (mul_le_mul hc hu (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

end Critical.Shield.Method.Vary.Gauge.Room
end
