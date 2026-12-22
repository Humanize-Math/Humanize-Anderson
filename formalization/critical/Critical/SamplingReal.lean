import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Critical.Sampling
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
set_option maxHeartbeats 370000

/-! Sampling a real kernel with one independent uniform coordinate.
We use the conditional Stieltjes function of the product with the
one-point law, as in Mathlib.Probability.CDF. The measurable inverse
works without assumptions on atoms. -/

def coin : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure coin where
  measure_univ := by rw [coin,Measure.restrict_apply_univ,Real.volume_Ioo]; norm_num

def distFn (μ : Measure ℝ) : StieltjesFunction := condCDF ((Measure.dirac ()).prod μ) ()

variable (μ : Measure ℝ)

theorem probability [IsProbabilityMeasure μ] (x : ℝ) :
    ENNReal.ofReal (distFn μ x) = μ (Iic x) := by
  simpa only [distFn,Measure.fst_prod,Measure.prod_prod,measure_univ,one_mul,lintegral_dirac]
    using lintegral_condCDF ((Measure.dirac ()).prod μ) x

open Classical in
def quantile (u : ℝ) :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {y | u ≤ distFn μ y} else 0

theorem quantile_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ distFn μ x := by
  let S := {y | u ≤ distFn μ y}
  have hh : Tendsto (distFn μ) atTop (𝓝 1) := tendsto_condCDF_atTop _ _
  have hl : Tendsto (distFn μ) atBot (𝓝 0) := tendsto_condCDF_atBot _ _
  have hn : S.Nonempty := by
    obtain ⟨z,hz⟩ := (hh.eventually (Ioi_mem_nhds hu.2)).exists
    exact ⟨z,le_of_lt (mem_Ioi.mp hz)⟩
  have hb : BddBelow S := by
    obtain ⟨z,hz⟩ := (hl.eventually (Iio_mem_nhds hu.1)).exists
    exact ⟨z,fun y hy => le_of_not_gt fun h => not_le_of_gt (mem_Iio.mp hz)
      ((show u ≤ distFn μ y from hy).trans ((distFn μ).mono h.le))⟩
  rw [quantile,if_pos hu]
  refine ⟨fun h => ?_,fun h => csInf_le hb (show x ∈ S from h)⟩
  have hr : Tendsto (distFn μ) (𝓝[>] x) (𝓝 (distFn μ x)) :=
    ((distFn μ).right_continuous x).mono Ioi_subset_Ici_self
  apply ge_of_tendsto hr
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨v,hv,hlt⟩ := exists_lt_of_csInf_lt hn (h.trans_lt hy)
  exact (show u ≤ distFn μ v from hv).trans ((distFn μ).mono hlt.le)

variable {X : Type*} [MeasurableSpace X] (K : Kernel X ℝ) [IsMarkovKernel K]

theorem measurable_quantile : Measurable (fun z : X × ℝ => quantile (K z.1) z.2) := by
  apply measurable_of_Iic
  intro x
  have hm : Measurable (fun a => distFn (K a) x) := by
    have he (a : X) : distFn (K a) x = (K a (Iic x)).toReal := by
      rw [← probability, ENNReal.toReal_ofReal (show 0 ≤ distFn (K a) x from condCDF_nonneg _ _ _)]
    simp_rw [he]
    exact (K.measurable_coe measurableSet_Iic).ennreal_toReal
  have hv : MeasurableSet {z : X × ℝ | z.2 ∈ Ioo (0:ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_snd
  have ht : MeasurableSet {z : X × ℝ | z.2 ≤ distFn (K z.1) x} :=
    measurableSet_le measurable_snd (hm.comp measurable_fst)
  have he : MeasurableSet {z : X × ℝ | (0:ℝ) ≤ x} := by
    by_cases h : 0 ≤ x <;> simp [h]
  convert (hv.inter ht).union (hv.compl.inter he) using 1
  ext z
  change quantile (K z.1) z.2 ≤ x ↔ _
  by_cases h : z.2 ∈ Ioo (0:ℝ) 1
  · rw [quantile_le _ h]
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq,h,true_and,
      not_true_eq_false,false_and,or_false]
  · rw [quantile,if_neg h]
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq,h,not_false_eq_true,
      false_and,false_or,true_and]

theorem quantile_law (x : X) : coin.map (quantile (K x)) = K x := by
  have hm : Measurable (quantile (K x)) :=
    (measurable_quantile K).comp (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_Iic
  intro y
  have hc : quantile (K x) ⁻¹' Iic y =ᵐ[coin] Iic (distFn (K x) y) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with u hu
    exact propext (quantile_le _ hu y)
  rw [Measure.map_apply hm measurableSet_Iic,measure_congr hc,coin,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_apply measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,inf_eq_right.mpr (show distFn (K x) y ≤ 1 from condCDF_le_one _ _ _),
    Real.volume_Ioc,sub_zero,probability]

end Critical.Sampling
