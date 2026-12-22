import Critical.AlarmMassSpectrum

/-! Spectral contractions of the two outer slots. The four moving
frequencies and the two zero frequencies at a split are counted
before passing to the infinite sum. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace Topology

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator}

def link (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :=
  cutoffGreenSymbol (radiusTime x) (a.ω k)

def edge (a : RealAxis.HeatSymbol) (x : ℝ) :=
  ∑' k : Grid 4, multiplier a x k * link a x k

def edge₀ (a : RealAxis.HeatSymbol) (x : ℝ) :=
  ∑' k : Grid 4, multiplier a x k * link a x 0

def wick (a : RealAxis.HeatSymbol) (x : ℝ) (k : Grid 4) :=
  4*link a x k + 2*link a x 0

theorem wick_sum (a : RealAxis.HeatSymbol) (x b : ℝ) :
    HasSum (fun k => multiplier a x k * (b^2 * wick a x k))
      (b^2 * (4*edge a x + 2*edge₀ a x)) := by
  have hh : Summable (fun k => multiplier a x k * link a x k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (multiplier_pos a x k).le
      (cutoffGreenSymbol_pos (pos x) (a.pos k)).le) ?_ ((multiplier_sum a x).mul_right
        (radiusTime x))
    exact fun k => mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (a.pos k))
      (multiplier_pos a x k).le
  have hi := (multiplier_sum a x).mul_right (link a x 0)
  apply (((hh.hasSum.mul_left 4).add (hi.hasSum.mul_left 2)).mul_left (b^2)).congr_fun
  intro k
  unfold wick
  ring

structure Pairings (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol)
    (x A b H : ℝ) : Prop where
  third : ∀ s : Finset (Grid 4), 2*(∑ k ∈ s, multiplier a x k *
    |component μ V k - b^2 * wick a x k|) ≤ H/3
  mean : 4*|b| * |factor a x*(∫ z, Kernel.constant V z ∂μ) + 2*loop A*b| ≤ H/3
  edges : b^2*(8*|edge a x-loop A|+4*|edge₀ a x-2*loop A|) ≤ H/3

theorem Pairings.slots {a : RealAxis.HeatSymbol} {x A b H : ℝ} (p : Pairings μ V a x A b H)
    (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ z, ‖V z‖ ≤ B) :
    Slots A b (∫ z, Kernel.constant V z ∂μ) (factor a x)
      (triple μ V a x) (edge a x) (edge₀ a x) H := by
  refine ⟨?_,p.mean,p.edges⟩
  have he := (triple_sum μ a x hm hb h).sub (wick_sum a x b)
  have ht := he.abs.const_mul 2
  apply le_of_tendsto ht
  filter_upwards with s
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  simp only [← mul_sub,abs_mul,abs_of_pos (multiplier_pos a x _)]
  exact p.third s

end Critical.Shield.Alarm.Mass
