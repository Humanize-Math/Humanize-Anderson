import Critical.TransitArcLegTiltDecay

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltScaleOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


open Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt
variable {u w : ℝ}




theorem strip_smul (t : ℝ) (a L : Coordinates.Kinetic) (r : ℝ) (k : I) :
    stripSymbol flatLeg t a (r • L) k = r * stripSymbol flatLeg t a L k := by
  have he : metricSymbol (r • L) k = r*metricSymbol L k := by
    simp only [metricSymbol,Modes.matrixForm,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [stripSymbol,stripSymbol,slopeAt,slopeAt,he,corrSlope,corrSlope]
  ring

theorem legWaves_strip_smul (t : ℝ) (a L : Coordinates.Kinetic) (r : ℝ) (x : UnitTorus) :
    legWaves (stripSymbol flatLeg t a (r • L)) x =
      (r:ℂ) * legWaves (stripSymbol flatLeg t a L) x := by
  unfold legWaves unitKernelSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [strip_smul,Complex.ofReal_mul,mul_assoc]

theorem strip_decay :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {a : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 → ∀ L : Coordinates.Kinetic,
        ∀ x y : UnitTorus, ‖legWaves (stripSymbol flatLeg (w^2) a L) (x-y)‖ ≤
          B*‖L‖/w^6*Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨B,γ,hb,hg,H⟩ := strip_decay_unit
  refine ⟨B,γ,hb,hg,?_⟩
  intro w hw hu hπ a ha L x y
  let U := ‖L‖⁻¹ • L
  have he : ‖L‖ • U = L := by
    by_cases h : L = 0
    · simp [h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) L
  have hv : ‖U‖ ≤ 1 := by
    by_cases h : L = 0
    · simp [U,h]
    rw [show U = ‖L‖⁻¹ • L from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he' := legWaves_strip_smul (w^2) a U ‖L‖ (x-y)
  rw [he] at he'
  rw [he',norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (H hw hu hπ ha hv x y) (norm_nonneg L)).trans_eq (by ring)

end Critical.LinearFlow.Meter
