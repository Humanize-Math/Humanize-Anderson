import Critical.FastRows
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
namespace Critical.LinearFlow.Meter.Tight
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal ContinuousMap
set_option maxHeartbeats 330000

local notation "A" => (Icc (0:ℝ) 1)
local instance fastCurveMeas : MeasurableSpace C(A,ℝ) := borel _
local instance fastCurveBorel : BorelSpace C(A,ℝ) := ⟨rfl⟩
local instance fastCurveNonempty : Nonempty A := ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩⟩

private def record (f : C(A,ℝ)) (n : ℕ) := f (denseSeq A n)

private theorem recording : MeasurableEmbedding record := by
  have hc : Continuous record := continuous_pi fun i =>
    continuous_eval_const (denseSeq A i)
  apply hc.measurableEmbedding
  intro f g h
  exact DFunLike.coe_injective ((denseRange_denseSeq A).equalizer
    f.continuous g.continuous h)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : ℝ → Ω → ℝ} {K : ℝ≥0}

private def prolong (F : C(A,ℝ)) (s : ℝ) := F (projIcc 0 1 zero_le_one s)

private theorem prolong_cont : Continuous (Function.uncurry prolong) :=
  continuous_fst.eval ((show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc).comp continuous_snd)

theorem scalar_set (h : ∀ t ∈ Icc (0:ℝ) 1, Measurable (f t))
    (hl : ∀ z, LipschitzOnWith K (fun t => f t z) (Icc 0 1)) :
    MeasurableSet {p : ℝ × Ω | p.1 ∈ Ioo (0:ℝ) 1 →
      DifferentiableAt ℝ (fun s => f s p.2) p.1} := by
  let F : Ω → C(A,ℝ) := fun z => ⟨fun s => f s z,continuousOn_iff_continuous_restrict.mp
    (hl z).continuousOn⟩
  have hm : Measurable F := recording.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => h _ (denseSeq A n).property)
  have he : {p : ℝ × Ω | p.1 ∈ Ioo (0:ℝ) 1 →
      DifferentiableAt ℝ (fun s => f s p.2) p.1} =
      (Prod.fst ⁻¹' (Ioo (0:ℝ) 1))ᶜ ∪
        (fun p => (F p.2,p.1)) ⁻¹' {p | DifferentiableAt ℝ (prolong p.1) p.2} := by
    ext ⟨s,z⟩
    simp only [mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage]
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · simp only [hs,true_implies,not_true,false_or]
      have hh : prolong (F z) =ᶠ[𝓝 s] fun u => f u z := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
        rw [prolong,projIcc_of_mem _ hu]
        rfl
      exact ⟨fun hf => hf.congr_of_eventuallyEq hh,fun hf => hf.congr_of_eventuallyEq hh.symm⟩
    simp [hs]
  rw [he]
  exact ((measurableSet_Ioo.preimage measurable_fst).compl).union
    ((measurableSet_of_differentiableAt_with_param ℝ prolong_cont).preimage
      ((hm.comp measurable_snd).prodMk measurable_fst))

theorem scalar_ae (h : ∀ t ∈ Icc (0:ℝ) 1, Measurable (f t))
    (hl : ∀ z, LipschitzOnWith K (fun t => f t z) (Icc 0 1)) :
    ∀ᵐ r : ℝ, ∀ᵐ z ∂μ, r ∈ Ioo (0:ℝ) 1 → DifferentiableAt ℝ (fun s => f s z) r := by
  apply (Measure.ae_ae_comm (p := fun r z => r ∈ Ioo (0:ℝ) 1 →
    DifferentiableAt ℝ (fun s => f s z) r) (scalar_set h hl)).mpr
  refine .of_forall fun z => ?_
  filter_upwards [(hl z).ae_differentiableWithinAt_of_mem_real] with r hr hs
  exact (hr (Ioo_subset_Icc_self hs)).differentiableAt (Icc_mem_nhds hs.1 hs.2)

end Critical.LinearFlow.Meter.Tight

