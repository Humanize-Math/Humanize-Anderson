import Critical.TransitArcLegTiltWeight

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltWaveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}


theorem stripValue_sum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) : Summable (stripValue t a) := by
  refine Summable.of_norm_bounded _ ((heat_sum (by positivity : 0 < t/8) 1).mul_left (16/t)) ?_
  intro k
  rw [Real.norm_eq_abs,stripValue,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (shift_bound ht ha k) (Real.exp_pos _).le).trans ?_
  unfold cap freeHeatSymbol
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [strip_rate_bound flatLeg ht k]

theorem legWaves_step (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hb : ‖a+h • L‖ ≤ 1/8)
    (x : UnitTorus) :
    legWaves (stripError t a L h) x = ((h⁻¹:ℝ):ℂ) *
      (legWaves (stripValue t (a+h • L)) x - legWaves (stripValue t a) x) -
        legWaves (stripSymbol flatLeg t a L) x := by
  have hc := legWaves_sum (stripValue_sum ht hb) x
  have hd := legWaves_sum (stripValue_sum ht ha) x
  have he := legWaves_sum (strip_sum flatLeg ht ha L) x
  unfold legWaves unitKernelSeries
  rw [← hc.tsum_sub hd,← tsum_mul_left,← ((hc.sub hd).mul_left ((h⁻¹:ℝ):ℂ)).tsum_sub he]
  apply tsum_congr
  intro k
  simp only [stripError,Complex.ofReal_sub,Complex.ofReal_mul,mul_assoc,sub_mul]

theorem stripValue_decay :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {a : Coordinates.Kinetic}, ‖a‖ ≤ 1/8 →
        ∀ x y : UnitTorus, ‖legWaves (stripValue (w^2) a) (x-y)‖ ≤
          B/w^6*Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨B,γ,hb,hg,h⟩ := exponential
  refine ⟨B,γ,hb,hg,?_⟩
  intro w hw hu hπ a ha x y
  unfold legWaves
  simp_rw [stripValue_eq]
  exact h (cube _ ha) hw hu hπ x y

end Critical.LinearFlow.Meter
