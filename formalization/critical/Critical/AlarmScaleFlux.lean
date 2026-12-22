import Critical.AlarmScaleSmooth

/-! Differentiation at fixed endpoint smoothing along a smooth
anisotropic arc. Each derivative is summed before spatial integration. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleFluxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleFluxProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b x y : ℝ}

def generator (μ : Measure Z) (V D : Z → UnitTorusOperator) (y : ℝ) (z : Ends (Fin n)) :=
  ∑ i : Fin n, physicalHeatCumulant μ (peeling y) (vary V D i) z

structure Segment (V D : ℝ → Z → UnitTorusOperator) (a b : ℝ) : Prop where
  value : Windowed V
  change : Windowed D
  deriv : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun x => V x z) (D t z) t

namespace Segment

variable (h : Segment V D a b) (μ : Measure Z) [IsProbabilityMeasure μ]
include h

theorem limit (t : ℝ) (i : Fin n) : Limited (vary (V t) (D t) i) := by
  obtain ⟨B,hB,hb⟩ := Windowed.array (h.value.vary h.change i)
  exact ⟨fun j => (h.value.vary h.change i j).meas t,B,hB,hb t⟩

theorem cont (y : ℝ) :
    Continuous (fun p : ℝ × Ends (Fin n) => generator μ (V p.1) (D p.1) y p.2) :=
  continuous_finset_sum _ fun i _ => Windowed.joint μ (h.value.vary h.change i) y

theorem rate (hx : x ∈ Ioo a b) (y : ℝ) (z : Ends (Fin n)) :
    HasDerivAt (fun t => tensor μ (V t) y z) (generator μ (V x) (D x) y z) x := by
  obtain ⟨δ,hδ,hu⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  let H := physicalHeatVector (L := 1) (peeling y)
  let sample (U : ℝ → Z → UnitTorusOperator) (i : Fin n) (t : ℝ) (u : Z) :=
    kernelPair (U t u) (H (z (i,false))) (H (z (i,true)))
  have meas {U : ℝ → Z → UnitTorusOperator} (hs : Windowed U) (i) (t) : Measurable (sample U i t) :=
    measurable_kernelPair (hs.meas _) _ _
  obtain ⟨K,hK,hk⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling y)
  obtain ⟨B,_,hB⟩ := h.value.bound
  obtain ⟨C,_,hC⟩ := h.change.bound
  have he (u : Z) (t : ℝ) (_ : t ∈ Metric.ball x δ) (i) :
      ‖sample V i t u‖ ≤ K*max B C ∧ ‖sample D i t u‖ ≤ K*max B C :=
    ⟨(hk _ (z (i,false),z (i,true))).trans (mul_le_mul_of_nonneg_left
       ((hB t u).trans (le_max_left _ _)) hK),
     (hk _ (z (i,false),z (i,true))).trans (mul_le_mul_of_nonneg_left
       ((hC t u).trans (le_max_right _ _)) hK)⟩
  have hd (u : Z) (t : ℝ) (ht : t ∈ Metric.ball x δ) (i) :
      HasDerivAt (fun l => sample V i l u) (sample D i t u) t :=
    hasDerivAt_kernelPair (h.deriv t (hu ht) u) _ _
  have hr := uvOrderedCumulant_hasDerivAt_dominated (P := μ) (sample V) (sample D)
    hδ (B := fun _ => K*max B C) (fun l => integrable_const ((K*max B C)^l))
    (meas h.value) (fun i => meas h.change i x) he hd
  refine hr.congr_deriv ?_
  unfold generator physicalHeatCumulant
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (uvOrderedCumulant μ)
  funext j
  letI : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i = j)
  by_cases hj : j = i
  · subst j
    rw [update_self,vary,if_pos rfl]
    rfl
  rw [update_of_ne hj,vary,if_neg hj]
  rfl

theorem evolve {t : ℝ} (ha : a ≤ t) (ht : t ≤ b) (y : ℝ) (z : Ends (Fin n)) :
    tensor μ (V t) y z - tensor μ (V a) y z =
      ∫ x in Ioc a t, generator μ (V x) (D x) y z := by
  have hz : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  have hc := (Windowed.joint (n := n) (U := fun t _ => V t)
    μ (fun _ => h.value) y).comp hz
  change Continuous (fun t => tensor μ (V t) y z) at hc
  have he := (h.cont μ y (n := n)).comp hz
  change Continuous (fun t => generator μ (V t) (D t) y z) at he
  rw [← intervalIntegral.integral_of_le ha]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hc.continuousOn
    (fun _ hu => h.rate μ ⟨hu.1,hu.2.trans_le ht⟩ y z)
    (he.intervalIntegrable a t)).symm

end Segment
end Critical.Shield.Alarm.Mass.Force
