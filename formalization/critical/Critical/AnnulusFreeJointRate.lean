import Critical.AnnulusFreeLedger

/-! A strongly measurable family of directions can be evaluated against
an operator known only on each fixed vector, even in a nonseparable target. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 440000

variable {E F Ω Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    [MeasurableSpace Γ] {μ : Measure Ω} {ν : Measure Γ}

theorem random_rate {T : Ω → E →L[ℝ] F} {f : Ω → E}
    (ht : ∀ u, AEStronglyMeasurable (fun z => T z u) μ)
    (hf : StronglyMeasurable f) :
    AEStronglyMeasurable (fun z => T z (f z)) μ := by
  obtain ⟨g,hg⟩ := hf
  refine aestronglyMeasurable_of_tendsto_ae atTop (f:=fun i z => T z (g i z))
    (fun i => ?_) (.of_forall fun z => ((T z).continuous.tendsto _).comp (hg z))
  have he : (fun z => T z (g i z)) = ∑ u ∈ (g i).range,
      ((g i) ⁻¹' {u}).indicator (fun z => T z u) := by
    funext z
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (g i z) ((g i).mem_range_self z)]
    · simp
    intro u _ hu
    exact Set.indicator_of_not_mem (show z ∉ (g i) ⁻¹' {u} from Ne.symm hu) _
  change AEStronglyMeasurable (fun z => T z (g i z)) μ
  exact he.symm ▸ (show AEStronglyMeasurable (∑ u ∈ (g i).range,
      ((g i) ⁻¹' {u}).indicator (fun z => T z u)) μ from by
    change AEStronglyMeasurable (fun z => (∑ u ∈ (g i).range,
      ((g i) ⁻¹' {u}).indicator (fun a => T a u)) z) μ
    simp only [Finset.sum_apply]
    refine Finset.aestronglyMeasurable_sum _ fun u _ => ?_
    exact (ht u).indicator ((g i).measurableSet_fiber u))

theorem random_rate_prod [SFinite μ] [SFinite ν]
    {T : Ω → E →L[ℝ] F} {f : Γ × Ω → E}
    (ht : ∀ u, AEStronglyMeasurable (fun z => T z u) μ)
    (hf : StronglyMeasurable f) :
    AEStronglyMeasurable (fun z => T z.2 (f z)) (ν.prod μ) :=
  random_rate (T:=fun z => T z.2) (fun u =>
    (ht u).comp_quasiMeasurePreserving (f:=@Prod.snd Γ Ω) Measure.quasiMeasurePreserving_snd) hf


theorem whirl_measured {n L : ℕ} (hm : 4*L ≤ n) (d₀ : ℝ)
    (Y Z : Γ → Cell n → Ω → ℝ)
    (h : Γ → Cell n → E) (P : Γ → Cell n → Ω → E)
    (hY : ∀ i, Measurable (fun u : Γ × Ω => Y u.1 i u.2))
    (hZ : ∀ i, Measurable (fun u : Γ × Ω => Z u.1 i u.2))
    (hh : ∀ i, StronglyMeasurable (fun u : Γ × Ω => h u.1 i))
    (hP : ∀ i, StronglyMeasurable (fun u : Γ × Ω => P u.1 i u.2)) :
    StronglyMeasurable (fun u : Γ × Ω =>
      whirl hm (Y u.1) (Z u.1) (h u.1) (P u.1) d₀ u.2) := by
  let G (i j : Cell n) (u : Γ × Ω) :=
    p hm i j • (Z u.1 j u.2 • P u.1 i u.2 - Y u.1 i u.2 • h u.1 j)
  have he : StronglyMeasurable (fun u => ∑ i, ∑ j, G i j u) :=
    Finset.stronglyMeasurable_sum _ fun i _ =>
      Finset.stronglyMeasurable_sum _ fun j _ =>
        (((hZ j).stronglyMeasurable.smul (hP i)).sub
          ((hY i).stronglyMeasurable.smul (hh j))).const_smul (p hm i j)
  exact he.const_smul d₀⁻¹

end Critical.Tangent.FreeSum
