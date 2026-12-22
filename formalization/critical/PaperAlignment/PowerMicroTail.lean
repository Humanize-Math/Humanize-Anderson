import PaperAlignment.PowerMicroScale
import Critical.SpatialRestartGreenTail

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

def budget (φ : UnitTorusMollifier) (Q : ℝ) :=
  Real.exp 1 * (cost φ + 1)^2 * (2*(Q+1))

theorem budget_pos (φ : UnitTorusMollifier) {Q : ℝ} (hQ : 0 < Q) : 0 < budget φ Q := by
  have := cost_nn φ
  unfold budget
  positivity

theorem energy_tail (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (hlim : ε ≤ 1) (y : UnitTorus)
    (hρ : 0 < ρ) (hr : ρ ≤ ε) {A Q : ℝ} (ha : 1 ≤ A) (hQ : 0 < Q) :
    (insideRefresh W y ρ).real {z | budget φ Q*A*(ρ/ε)^4 < energy W φ k ε z} ≤
      Real.exp (-Q*A) := by
  letI : IsProbabilityMeasure (insideRefresh W y ρ) := by unfold insideRefresh; infer_instance
  let n := ⌈Q*A⌉₊
  have hp := zero_lt_one.trans_le ha
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have he : (n:ℝ) ≤ (Q+1)*A := by linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Q*A),ha]
  have hb := energy_bound W φ k hε hlim y hρ hr hn
  have hK := budget_pos φ hQ
  refine (Green.tail (F:=energy W φ k ε) hn.ne' (by positivity : 0 < budget φ Q*A*(ρ/ε)^4) ?_).trans
    (Real.exp_le_exp.mpr (by rw [neg_mul];exact neg_le_neg (Nat.le_ceil _)))
  apply hb.mono
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
  have hC := cost_nn φ
  calc
    _ ≤ (cost φ+1)^2*(2*((Q+1)*A))*(ρ/ε)^4 := by gcongr; linarith
    _ = _ := by
      unfold budget
      rw [Real.exp_neg]
      field_simp
      <;> ring

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
