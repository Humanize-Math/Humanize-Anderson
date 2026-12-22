import PaperAlignment.AnchorRegular
import PaperAlignment.AnchorHeat

/-! No value of a weighted integral below is obtained by the zero convention
for nonintegrable functions. The tests allow all orders one through four. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Trajectory.FirstContact
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
  {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → UnitTorusOperator} [HeatRatio]

theorem contact_variation_cont {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖a.b.V z‖ ≤ C)
    (hd : MemLp D 4 P) {n : ℕ} (hn : n+1 ≤ 4) :
    Continuous (variation (n:=n) P (ordinary a) (tangent a D)) := by
  obtain ⟨B,hB,hb⟩ := ordinary_bound a hc h
  obtain ⟨K,hK,hk⟩ := tangent_bound a
  let R (z : Ω) := B + K * ‖D z‖
  have hr : MemLp R 4 P := (memLp_const B).add (hd.norm.const_smul K)
  have hR (m : ℕ) (hm : m ≤ n+1) : Integrable (fun z => R z ^ m) P := by
    have hu : (m:ℝ≥0∞) ≤ 4 := by exact_mod_cast (hm.trans hn)
    have hi := (hr.mono_exponent hu).integrable_norm_pow'
    have hpos (z : Ω) : 0 ≤ R z := by unfold R; positivity
    simpa only [Real.norm_of_nonneg (hpos _)] using hi
  refine variation_continuity _ _ hR (fun z => ⟨?_,tangent_cont a D z⟩)
    (fun p => ⟨(ordinary_meas a p).aestronglyMeasurable,tangent_meas a hd.1 p⟩) ?_
  · exact continuous_physicalHeatSmoothedKernel _ _
  · intro p z
    exact ⟨(hb p z).trans (le_add_of_nonneg_right (by positivity)),
      (hk D p z).trans (le_add_of_nonneg_left hB)⟩

theorem finite_expenses {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖a.b.V z‖ ≤ C)
    (hd : MemLp D 4 P) (r : ℝ) :
    Integrable (fun z => uvScaledExteriorWeight r 8 z *
      ‖remainder (mul_pos a.positive heatRatio_pos) (fourierMean a P D) (meanKernel a P D) z‖) ∧
    ∀ n : ℕ, n+1 ≤ 4 → Integrable (fun z => uvScaledExteriorWeight r 8 z *
      ‖variation (n:=n) P (ordinary a) (tangent a D) z‖) :=
  ⟨weighted_integrable (remainder_continuous _ _ (mean_cont a (hd.integrable (by norm_num)))) r,
   fun _ hn => weighted_integrable (contact_variation_cont a hc h hd hn) r⟩

end Critical.Tangent.Anchored
end
