import Critical.TransitArcSourceBands

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open LinearFlow.Meter TwoLoop.Return.Difference.Fourth

open TwoLoop TwoLoop.Return.Difference
open Tangent.Match (indices)
variable {J : Coordinates.Kinetic}
local notation "dir" => TwoLoop.Return.Difference.direction

theorem finite_project {M : ℝ} {F : I → ℝ}
    (h : ∀ i j, |2*F 0-F (dir i j)-F (-dir i j)| ≤ M) :
    ‖Match.project F‖ ≤ M := by
  have he (i j : Fin 4) : |Physical.diff F i j| ≤ M/2 := by
    let d := dir i j
    have hu := zero_lt_one.trans_le unit_range.1
    have hh := h i j
    change |(F 0-(F d+F (-d))/2)/unit| ≤ M/2
    rw [abs_div,abs_of_pos hu]
    refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh]
  have hi (i j : Fin 4) : |Physical.matrix F i j| ≤ M := by
    have ha := he i j
    have hb := he i i
    have hc := he j j
    simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
    split
    · linarith only [hb,abs_nonneg (Physical.diff F i i)]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact hi (Match.indices.symm i).1.1 (Match.indices.symm i).1.2


theorem finite_change {E : ℝ}
    (h : ∀ i j, let k := dir i j
      |(change μ a t V (metricSymbol J k) k + change μ a t V (metricSymbol J k) (-k)).re| ≤ E) :
    ‖Match.project (force μ a t V) - (speedAt μ a t V).re • J‖ ≤ E := by
  let c := (speedAt μ a t V).re
  have he : Match.project (force μ a t V + c • metricSymbol J) =
      Match.project (force μ a t V) - c • J := by
    rw [map_add,map_smul,project_metric,smul_neg,sub_eq_add_neg]
  rw [← he]
  apply finite_project
  intro i j
  have hm := h i j
  rw [← abs_neg]
  convert hm using 2
  simp only [force,Pi.add_apply,Pi.smul_apply,smul_eq_mul,even_zero,even_neg,even_apply,
    symbol_zero,symbol_even,change,raw,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,c]
  ring

def increment (μ : Measure Ω) (V : Channels Ω) (d : ℂ) (k : I) :=
  B μ V k + d - B μ V 0

theorem paired_bound (μ : Measure Ω) (V : Channels Ω) (J : Coordinates.Kinetic) (i j : Fin 4) :
    let k := dir i j
    |(increment μ V (metricSymbol J k) k + increment μ V (metricSymbol J k) (-k)).re| ≤
      512 * ‖Match.project (paired μ V) - J‖ := by
  intro k
  let f := paired μ V + metricSymbol J
  have he : (increment μ V (metricSymbol J k) k + increment μ V (metricSymbol J k) (-k)).re =
      -2 * unit * cosine f i j := by
    have hp := zero_lt_one.trans_le unit_range.1
    rw [cosine,mul_assoc (-2),mul_div_cancel₀ _ hp.ne']
    simp only [f,k,increment,B,paired,Pi.add_apply,even_zero,even_neg,even_apply,
      symbol_zero,symbol_even,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
    ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos zero_lt_two,
    abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  have hs := project_cosine f i j
  have hh : Match.project f = Match.project (paired μ V) - J := by
    unfold f
    rw [map_add,project_metric,sub_eq_add_neg]
  rw [hh] at hs
  refine (mul_le_mul (mul_le_mul_of_nonneg_left unit_range.2 zero_le_two) hs (abs_nonneg _)
    (by norm_num)).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed
