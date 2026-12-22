import PaperAlignment.AnchorMoments
import PaperAlignment.AnchorReadings
import Critical.ContactEighthState

/-! Regularity under the full law, allowing unbounded inverse variations. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Trajectory.FirstContact Shield.Method.Vary.Gauge.Shot Set
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
  {P : Measure Ω} {D : Ω → UnitTorusOperator} [HeatRatio]

theorem source_cont : Continuous (ratioSource a) := by
  rw [show ratioSource a = fun x => a.physicalLeg a.half_ratio_pos a.half_ratio_le
    (physicalHeatVector a.half_ratio_pos x) from funext fun x => (a.inverse_leg_source x).symm]
  exact (a.physicalLeg a.half_ratio_pos a.half_ratio_le).continuous.comp
    (continuous_physicalHeatVector a.half_ratio_pos)

theorem tangent_cont (D : Ω → UnitTorusOperator) (z : Ω) :
    Continuous (fun p => tangent a D p z) :=
  ((source_cont a).comp continuous_fst).inner ((D z).continuous.comp
    ((source_cont a).comp continuous_snd))

theorem tangent_meas (hd : AEStronglyMeasurable D P) (p : Ends) :
    AEStronglyMeasurable (tangent a D p) P := by
  have hc : Continuous (fun R : UnitTorusOperator => ⟪ratioSource a p.1,R (ratioSource a p.2)⟫_ℂ) := by
    fun_prop
  exact hc.comp_aestronglyMeasurable hd

theorem tangent_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D : Ω → UnitTorusOperator) (p : Ends) (z : Ω),
      ‖tangent a D p z‖ ≤ B * ‖D z‖ := by
  obtain ⟨K,hK⟩ := (isCompact_range (source_cont a).norm).bddAbove
  have hu (x : UnitTorus) : ‖ratioSource a x‖ ≤ K := hK (mem_range_self x)
  have hk := (norm_nonneg _).trans (hu 0)
  refine ⟨K^2,sq_nonneg _,fun D p z => ?_⟩
  refine (norm_inner_le_norm (𝕜:=ℂ) _ _).trans ?_
  exact (mul_le_mul (hu p.1) (((D z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hu p.2) (norm_nonneg _))) (norm_nonneg _) hk).trans_eq (by ring)

theorem mean_cont (hd : Integrable D P) : Continuous (meanKernel a P D) := by
  obtain ⟨K,_,hk⟩ := tangent_bound a
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_integral_filter_of_dominated_convergence (fun z => K * ‖D z‖)
    (.of_forall fun x => tangent_meas a hd.1 x)
    (.of_forall fun x => .of_forall (hk D x))
    (hd.norm.const_mul K) (.of_forall fun z => (tangent_cont a D z).continuousAt)

theorem ordinary_meas (p : Ends) : Measurable (ordinary a p) := by
  let v := physicalHeatVector (L:=1) (mul_pos a.positive heatRatio_pos)
  exact (innerSL ℂ (v p.1)).measurable.comp (a.field_meas (v p.2))

theorem ordinary_bound {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖a.b.V z‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p z, ‖ordinary a p z‖ ≤ M := by
  obtain ⟨B,hB,hb⟩ := exists_norm_physicalHeatSmoothedKernel_le (mul_pos a.positive heatRatio_pos)
  have ha := a.positive
  have hδ := a.pos
  refine ⟨B*(C+C*(a.S/δ)*C),by positivity,fun p z => ?_⟩
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => a.field_bound hc h u z)) hB)

end Critical.Tangent.Anchored
end
