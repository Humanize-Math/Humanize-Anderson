import PaperAlignment.PrefixThermalTensor
import Critical.AlarmScaleFlux

/-! Differentiation at an arbitrary fraction of the output radius squared, without differentiating that fraction. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinTimeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinTimeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b x y : ℝ}

theorem Windowed.joint_σ (μ : Measure Z) [IsFiniteMeasure μ]
    {U : ℝ → Fin n → Z → UnitTorusOperator} (h : ∀ i, Windowed (fun t => U t i)) (y : ℝ) :
    Continuous (fun p : ℝ × Ends (Fin n) => physicalHeatCumulant μ (short_time y) (U p.1) p.2) := by
  let H := physicalHeatVector (L := 1) (short_time y)
  let Y (i : Fin n) (p : ℝ × Ends (Fin n)) (z : Z) :=
    physicalHeatSmoothedKernel (short_time y) (U p.1 i z) (p.2 (i,false),p.2 (i,true))
  have hc (i : Fin n) (z : Z) : Continuous (fun p => Y i p z) := by
    have hu : Continuous (fun p : ℝ × Ends (Fin n) => U p.1 i z) :=
      ((h i).cont z).comp continuous_fst
    have ht (u : Bool) : Continuous (fun p : ℝ × Ends (Fin n) => H (p.2 (i,u))) :=
      (continuous_physicalHeatVector _).comp ((continuous_apply _).comp continuous_snd)
    exact (ht false).inner (hu.clm_apply (ht true))
  have hm (i : Fin n) (p : ℝ × Ends (Fin n)) : Measurable (Y i p) :=
    measurable_kernelPair ((h i).meas p.1) (H (p.2 (i,false))) (H (p.2 (i,true)))
  obtain ⟨K,hK,hk⟩ := exists_norm_physicalHeatSmoothedKernel_le (short_time y)
  obtain ⟨B,_,hb⟩ := Windowed.array h
  apply continuous_iff_continuousOn_univ.mpr
  exact uvOrderedCumulant_continuousOn_of_sample_envelope (P := μ) Y
    (B := fun _ => K*B) (fun l => integrable_const ((K*B)^l))
    (fun i z => (hc i z).continuousOn) hm fun i p _ z =>
      (hk _ _).trans (mul_le_mul_of_nonneg_left (hb _ _ _) hK)

def generator_σ (μ : Measure Z) (V D : Z → UnitTorusOperator) (y : ℝ) (z : Ends (Fin n)) :=
  ∑ i : Fin n, physicalHeatCumulant μ (short_time y) (vary V D i) z

namespace Segment

variable (h : Segment V D a b) (μ : Measure Z) [IsProbabilityMeasure μ]
include h

theorem cont_σ (y : ℝ) :
    Continuous (fun p : ℝ × Ends (Fin n) => generator_σ μ (V p.1) (D p.1) y p.2) :=
  continuous_finset_sum _ fun i _ => Windowed.joint_σ μ (h.value.vary h.change i) y

theorem rate_σ (hx : x ∈ Ioo a b) (y : ℝ) (z : Ends (Fin n)) :
    HasDerivAt (fun t => tensor_σ μ (V t) y z) (generator_σ μ (V x) (D x) y z) x := by
  obtain ⟨δ,hδ,hu⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  let H := physicalHeatVector (L := 1) (short_time y)
  let sample (U : ℝ → Z → UnitTorusOperator) (i : Fin n) (t : ℝ) (u : Z) :=
    kernelPair (U t u) (H (z (i,false))) (H (z (i,true)))
  have meas {U : ℝ → Z → UnitTorusOperator} (hs : Windowed U) (i) (t) : Measurable (sample U i t) :=
    measurable_kernelPair (hs.meas _) _ _
  obtain ⟨K,hK,hk⟩ := exists_norm_physicalHeatSmoothedKernel_le (short_time y)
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
  unfold generator_σ physicalHeatCumulant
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

theorem evolve_σ {t : ℝ} (ha : a ≤ t) (ht : t ≤ b) (y : ℝ) (z : Ends (Fin n)) :
    tensor_σ μ (V t) y z - tensor_σ μ (V a) y z =
      ∫ x in Ioc a t, generator_σ μ (V x) (D x) y z := by
  have hz : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  have hc := (Windowed.joint_σ (n := n) (U := fun t _ => V t)
    μ (fun _ => h.value) y).comp hz
  change Continuous (fun t => tensor_σ μ (V t) y z) at hc
  have he := (h.cont_σ μ y (n := n)).comp hz
  change Continuous (fun t => generator_σ μ (V t) (D t) y z) at he
  rw [← intervalIntegral.integral_of_le ha]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hc.continuousOn
    (fun _ hu => h.rate_σ μ ⟨hu.1,hu.2.trans_le ht⟩ y z)
    (he.intervalIntegrable a t)).symm

end Segment
end Critical.Shield.Alarm.Mass.Force
