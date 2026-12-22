import PaperAlignment.PowerMicroClip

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

theorem T_small_gaussian (φ : UnitTorusMollifier) (k : ℕ) {A Q r : ℝ} (ha : 1 ≤ A) (hQ : 0 < Q)
    (hL : ε = Real.exp (-A)) (y : UnitTorus) (hρ : 0 < ρ) (hr : ρ ≤ r/A^20)
    {d : ℕ} (hd : d ≤ 20) (hu : r ≤ A^d * ε) :
    ∃ E : Set Pair, MeasurableSet E ∧ (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
      ∀ z ∉ E, ∀ B a : ℝ, Real.sqrt (scaledDiff W φ k ε B a z) ≤
        |a| * Real.sqrt (budget φ Q) / A^(2*(20-d)) := by
  have hp := zero_lt_one.trans_le ha
  have hε : 0 < ε := by rw [hL]; exact Real.exp_pos _
  have hlim : ε ≤ 1 := hL.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))
  have hl : logCutoff ε = A := by rw [hL,logCutoff,one_div,← Real.exp_neg,neg_neg,Real.log_exp]
  have h₀ : ρ/ε ≤ (A^(20-d))⁻¹ := by
    have hh := ((le_div_iff₀ (by positivity)).mp hr).trans hu
    rw [← one_div,div_le_div_iff₀ hε (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (pow_pos hp d)
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hd,mul_comm ε]
    exact hh
  have h₁ : ρ ≤ ε := (div_le_one hε).mp (h₀.trans (inv_le_one_of_one_le₀ (one_le_pow₀ ha)))
  obtain ⟨E,hE,he,hg⟩ := clipped_tail W φ k hε hlim y hρ h₁ ha hQ hl
  refine ⟨E,hE,he,?_⟩
  intro z hz B a
  have hb := budget_pos φ hQ
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,(hg z hz B a).trans ?_⟩
  rw [div_pow _ _ 2,mul_pow,sq_abs,Real.sq_sqrt hb.le,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 4)
    (mul_nonneg (sq_nonneg a) hb.le)).trans_eq ?_
  rw [inv_pow,← pow_mul,div_eq_mul_inv]
  ring_nf

theorem T_small_gaussian_start (φ : UnitTorusMollifier) (k : ℕ) {A Q r τ : ℝ} (ha : 1 ≤ A) (hQ : 0 < Q)
    (hL : ε = Real.exp (-A)) (y : UnitTorus) (hρ : 0 < ρ) (hr : ρ ≤ r/A^20)
    (hτ : τ ≤ ε^2) (hu : r^2 ≤ A^28 * τ) :
    ∃ E : Set Pair, MeasurableSet E ∧ (insideRefresh W y ρ).real E ≤ Real.exp (-Q*A) ∧
      ∀ z ∉ E, ∀ B a : ℝ, Real.sqrt (scaledDiff W φ k ε B a z) ≤
        |a| * Real.sqrt (budget φ Q) / A^12 := by
  apply T_small_gaussian W φ k ha hQ hL y hρ hr (d:=14) (by decide)
  have hε : 0 < ε := by rw [hL]; exact Real.exp_pos _
  have hp := zero_lt_one.trans_le ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul]
  exact hu.trans (mul_le_mul_of_nonneg_left hτ (by positivity))

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
