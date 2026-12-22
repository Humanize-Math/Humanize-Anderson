import PaperAlignment.BoundedRamp

noncomputable section
namespace Critical.Paper.BL
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
set_option maxHeartbeats 440000

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def Laws (Z : Type*) [MeasurableSpace Z] := ProbabilityMeasure Z

def underlying : Laws Z ≃ ProbabilityMeasure Z := Equiv.refl _

variable [TopologicalSpace.SeparableSpace Z]

def asLP : Laws Z ≃ ScaledLP Z := underlying.trans ScaledLP.homeo.symm.toEquiv

theorem asLP_estimate (x y : Laws Z) :
    dist (asLP x) (asLP y) ≤ 3 * Real.sqrt (ld (underlying x) (underlying y)) :=
  mul_le_mul_of_nonneg_left (lp_le_sqrt _ _) (by norm_num : (0:ℝ) ≤ 3)

instance : MetricSpace (Laws Z) where
  dist x y := ld (underlying x) (underlying y)
  dist_self _ := self _
  dist_comm _ _ := comm _ _
  dist_triangle _ _ _ := triangle _ _ _
  eq_of_dist_eq_zero := by
    intro x y he
    apply asLP.injective
    apply dist_eq_zero.mp
    have hh := asLP_estimate x y
    rw [he,Real.sqrt_zero,mul_zero] at hh
    exact le_antisymm hh dist_nonneg

theorem toLP : UniformContinuous (asLP (Z:=Z)) := by
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε he
  refine ⟨(ε/3)^2,by positivity,?_⟩
  intro x y h
  refine (asLP_estimate x y).trans_lt ?_
  rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 3)]
  exact (Real.sqrt_lt' (by positivity : 0 < ε/3)).mpr h

theorem fromLP : LipschitzWith 1 (asLP (Z:=Z)).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  exact le_lp (ScaledLP.homeo x) (ScaledLP.homeo y)

instance [CompleteSpace (ScaledLP Z)] : CompleteSpace (Laws Z) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (toLP.comp_cauchySeq hu)
  exact ⟨asLP.symm x, (fromLP.continuous.tendsto x).comp hx⟩

def homeo : Laws Z ≃ₜ ProbabilityMeasure Z :=
  (show Laws Z ≃ₜ ScaledLP Z from ⟨asLP,toLP.continuous,fromLP.continuous⟩).trans
    ScaledLP.homeo

theorem exact_metric (μ ν : ProbabilityMeasure Z) :
    dist (homeo.symm μ) (homeo.symm ν) = ld μ ν := rfl

theorem control {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace.SeparableSpace Y] : BLControl (homeo (Z:=Y)) := by
  intro x y f _ hb hl
  exact test_le (homeo x) (homeo y) ⟨hb,hl⟩

#print axioms exact_metric
#print axioms control
end Critical.Paper.BL
