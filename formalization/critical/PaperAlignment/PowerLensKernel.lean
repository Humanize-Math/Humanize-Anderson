import PaperAlignment.PowerLensPair
import FixedMass.PhysicalNonlinearPointResmoothing
import PAM4D.CompactHeatTail
noncomputable section
namespace Critical.Tangent.FreeSum.Probe
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric
local notation "PT" => UnitTorus × UnitTorus

def pair (s : ℝ) (p : PT) :=
  (physicalHeatProbeMeasure s p.1).prod (physicalHeatProbeMeasure s p.2)

variable {s t a r : ℝ}

theorem prob (hs : 0 < s) (p : PT) : IsProbabilityMeasure (pair s p) := by
  letI := physicalHeatProbeMeasure_isProbability hs p.1
  letI := physicalHeatProbeMeasure_isProbability hs p.2
  unfold pair
  infer_instance

theorem one_tail (hs : 0 < s) (ha : 0 ≤ a) (x : UnitTorus) :
    (physicalHeatProbeMeasure s x).real {y | a ≤ dist x y} ≤
      4 * Real.exp (-(a^2)/(8*s)) := by
  let T := {y : UnitTorus | a ≤ dist x y}
  have hm : MeasurableSet T := measurableSet_le measurable_const (measurable_const.dist measurable_id)
  let d := 4 * Real.exp (-(a^2)/(8*s))
  letI := physicalHeatProbeMeasure_isProbability (show 0 < 2*s by positivity) x
  have he : physicalHeatProbeMeasure s x T ≤
      ENNReal.ofReal d * physicalHeatProbeMeasure (2*s) x T := by
    have hc (t : ℝ) : Measurable (fun y : UnitTorus =>
        ENNReal.ofReal (compactTorusHeat4 1 t (x-y))) :=
      ((compactTorusHeat4_measurable 1 t).comp
        (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [physicalHeatProbeMeasure,physicalHeatProbeMeasure,withDensity_apply _ hm,
      withDensity_apply _ hm,← lintegral_const_mul _ (hc _)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    have hxy : a ≤ dist (x-y) 0 := by
      rw [dist_zero_right,← dist_eq_norm]
      exact hy
    have hh := compactTorusHeat4_tail_density hs ha hxy
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ENNReal.ofReal_mul (by positivity))
  have hd : 0 ≤ d := by unfold d; positivity
  have ht := he.trans (mul_le_of_le_one_right' (show physicalHeatProbeMeasure (2*s) x T ≤ 1 from (measure_mono (subset_univ _)).trans_eq measure_univ))
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne ht).trans_eq (ENNReal.toReal_ofReal hd)

theorem tail (hs : 0 < s) (hr : 0 < r) (ha : 1 ≤ a) (hu : s ≤ r^2/16) (p : PT) :
    (pair s p).real {q | a*r/8 ≤ dist p q} ≤ 8*Real.exp (-a/64) := by
  letI := physicalHeatProbeMeasure_isProbability hs p.1
  letI := physicalHeatProbeMeasure_isProbability hs p.2
  letI := prob hs p
  let D := fun x : UnitTorus => {y : UnitTorus | a*r/8 ≤ dist x y}
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hh (x : UnitTorus) :
      (physicalHeatProbeMeasure s x).real (D x) ≤ 4 * Real.exp (-a/64) := by
    refine (one_tail hs (by positivity) x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
    nlinarith only [mul_le_mul_of_nonneg_left hu ha₀.le,
      mul_le_mul_of_nonneg_right (show a ≤ a^2 by nlinarith only [ha]) (sq_nonneg r),
      mul_nonneg ha₀.le (sq_nonneg r)]
  have he : {q : PT | a*r/8 ≤ dist p q} ⊆
      (D p.1 ×ˢ univ) ∪ (univ ×ˢ D p.2) := by
    intro q hq
    change a*r/8 ≤ max (dist p.1 q.1) (dist p.2 q.2) at hq
    rcases le_max_iff.mp hq with h|h
    · exact Or.inl ⟨h,Set.mem_univ _⟩
    exact Or.inr ⟨Set.mem_univ _,h⟩
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  rw [pair,measureReal_prod_prod,measureReal_prod_prod,measureReal_univ_eq_one,measureReal_univ_eq_one,mul_one,one_mul]
  exact (add_le_add (hh p.1) (hh p.2)).trans_eq (by ring)

end Critical.Tangent.FreeSum.Probe
end
