import Critical.ContactNoise
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! A restored tape has the same law as the extended tape, although the
restoration map need not preserve the extended law. We carry an arbitrary
good set through the tape using compact subsets of its graph. -/
noncomputable section
namespace Critical.Shield.Spatial
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxHeartbeats 420000

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]
  [StandardBorelSpace X] [StandardBorelSpace T]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : X → T} {g : Y → T}

theorem match_event (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = ν.map g) {E : Set X} (hE : MeasurableSet E) :
    ∃ B, MeasurableSet B ∧ ν.real B ≤ μ.real E ∧
      ∀ y ∉ B, ∃ x ∉ E, f x = g y := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel T
  let q (x : X) := (x,f x)
  let A := {p : X × T | p.1 ∉ E ∧ f p.1 = p.2}
  have hq : Measurable q := measurable_id.prodMk hf
  have ha : MeasurableSet A := by
    have hd : MeasurableSet {p : T × T | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    exact (hE.compl.preimage measurable_fst).inter
      (hd.preimage ((hf.comp measurable_fst).prodMk measurable_snd))
  let σ := μ.map q
  haveI : IsProbabilityMeasure σ := ⟨by rw [show σ = μ.map q from rfl, Measure.map_apply hq MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hσ : σ A = μ Eᶜ := by
    rw [show σ = μ.map q from rfl, Measure.map_apply hq ha]
    congr 1
    ext x
    simp [q,A]
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he' : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose K hk hc hl using fun n => ha.exists_isCompact_lt_add (measure_ne_top σ A)
    (ENNReal.ofReal_pos.mpr (hε n)).ne'
  let H := ⋃ n, Prod.snd '' (K n)
  have hm : MeasurableSet H := MeasurableSet.iUnion fun n =>
    ((hc n).image continuous_snd).measurableSet
  have hm' : ν.real (g ⁻¹' H) = μ.real (f ⁻¹' H) := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply hf hm,← Measure.map_apply hg hm,he]
  refine ⟨(g ⁻¹' H)ᶜ,(hm.preimage hg).compl,?_,?_⟩
  · have hs : μ.real Eᶜ ≤ μ.real (f ⁻¹' H) := by
      have hh := he'.const_add (μ.real (f ⁻¹' H))
      rw [add_zero] at hh
      refine ge_of_tendsto hh (.of_forall fun n => ?_)
      have ht := hl n
      rw [hσ] at ht
      have hl' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top σ _,ENNReal.ofReal_ne_top⟩) ht.le
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (hε n).le] at hl'
      refine hl'.trans (add_le_add_right ?_ _)
      change σ.real (K n) ≤ _
      rw [show σ = μ.map q from rfl,measureReal_def,Measure.map_apply hq (hc n).measurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
        (fun x hx => mem_iUnion.mpr ⟨n,q x,hx,rfl⟩))
    rw [measureReal_compl (hm.preimage hg),hm']
    rw [measureReal_compl hE] at hs
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hs ⊢
    linarith
  · intro y hy
    have hh : g y ∈ H := not_not.mp hy
    obtain ⟨n,p,hp,hg'⟩ := mem_iUnion.mp hh
    exact ⟨p.1,(hk n hp).1,(hk n hp).2.trans hg'⟩

end Critical.Shield.Spatial
