import Critical.TangentSlotTwin
import Critical.AnnulusBallRaw
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 320000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {S T U D : Set α} (hm : m ≤ m₀)

private theorem symm_price (hs : MeasurableSet S) (ht : MeasurableSet T) :
    law μ hm (S ×ˢ T) =
      ∫⁻ x, (kernel μ hm x) S * (kernel μ hm x) T ∂μ := by
  let f := fun x => (kernel μ hm x) S
  let g := fun x => (kernel μ hm x) T
  have hf : Measurable f := Kernel.measurable_coe _ hs
  have hg : Measurable[m] g := measurable_condExpKernel ht
  have hh : (μ.restrict S).trim hm = (μ.withDensity f).trim hm := by
    apply @Measure.ext α m
    intro A hA
    rw [trim_measurableSet_eq hm hA,trim_measurableSet_eq hm hA,
      Measure.restrict_apply (hm _ hA),withDensity_apply f (hm _ hA)]
    have he := diagonal μ hm (hA.prod hs)
    rw [law,Measure.compProd_apply_prod (hm _ hA) hs] at he
    exact he.symm
  rw [law,Measure.compProd_apply_prod hs ht]
  change (∫⁻ x, g x ∂μ.restrict S) = (∫⁻ x, f x * g x ∂μ)
  rw [←lintegral_trim hm hg,hh,lintegral_trim hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hf (hg.mono hm le_rfl)]
  rfl

theorem exchange (hs : MeasurableSet S) (ht : MeasurableSet T) :
    law μ hm (S ×ˢ T) = law μ hm (T ×ˢ S) := by
  rw [symm_price hm hs ht,symm_price hm ht hs]
  simp_rw [mul_comm ((kernel μ hm _) S)]

theorem cross_rect (hs : MeasurableSet S) (ht : MeasurableSet[m] T)
    (hu : MeasurableSet U) (hu' : ∀ A, MeasurableSet[m] A → μ (A ∩ U) = μ A * μ U) :
    law μ hm (S ×ˢ (T ∩ U)) = μ (T ∩ S) * μ U := by
  have htu := (hm _ ht).inter hu
  rw [exchange hm hs htu,law,Measure.compProd_apply_prod htu hs]
  have hh : (μ.restrict (T ∩ U)).trim hm = ((μ U) • μ.restrict T).trim hm := by
    apply @Measure.ext α m
    intro A hA
    rw [trim_measurableSet_eq hm hA,trim_measurableSet_eq hm hA,
      Measure.smul_apply,Measure.restrict_apply (hm _ hA),Measure.restrict_apply (hm _ hA),
      ←inter_assoc,hu' (A ∩ T) (hA.inter ht),smul_eq_mul,mul_comm]
  have he := diagonal μ hm (ht.prod hs)
  rw [law,Measure.compProd_apply_prod (hm _ ht) hs] at he
  have hf : Measurable[m] (fun x => (kernel μ hm x) S) := measurable_condExpKernel hs
  rw [←lintegral_trim hm hf,hh,lintegral_trim hm hf,lintegral_smul_measure,he,mul_comm]
  rfl

variable {E G : Type} [MeasurableSpace E] [MeasurableSpace G]
  {F : α → E} {Y : α → G}

private theorem pair_map (hs : MeasurableSet S) (hf : Measurable F) (hy : Measurable Y)
    (hF : ∀ B, MeasurableSet B → ∃ A, MeasurableSet[m] A ∧ (F ⁻¹' B) =ᵐ[μ] A)
    (hY : ∀ C, MeasurableSet C → ∀ A, MeasurableSet[m] A →
      μ (A ∩ (Y ⁻¹' C)) = μ A * μ (Y ⁻¹' C)) :
    ((μ.restrict S).map F).prod (μ.map Y) =
      ((law μ hm).restrict (S ×ˢ univ)).map (fun z => (F z.2,Y z.2)) := by
  apply Measure.prod_eq
  intro B C hB hC
  obtain ⟨A,hA,h⟩ := hF B hB
  have he : ((fun z : α × α => (F z.2,Y z.2)) ⁻¹' (B ×ˢ C) ∩ (S ×ˢ univ) : Set (α × α))
      =ᵐ[law μ hm] (S ×ˢ (A ∩ Y ⁻¹' C) : Set (α × α)) := by
    filter_upwards [(second μ hm).quasiMeasurePreserving.ae h] with z hz
    apply propext
    change (F z.2 ∈ B ∧ Y z.2 ∈ C) ∧ (z.1 ∈ S ∧ z.2 ∈ (univ : Set α)) ↔
      z.1 ∈ S ∧ z.2 ∈ A ∧ Y z.2 ∈ C
    change (F z.2 ∈ B) = (z.2 ∈ A) at hz
    rw [hz]
    simp only [mem_univ,and_true]
    exact and_comm
  have he' : ((F ⁻¹' B) ∩ S : Set α) =ᵐ[μ] (A ∩ S : Set α) := by
    filter_upwards [h] with x hx
    exact congrArg (· ∧ x ∈ S) hx
  have hu : Measurable (fun z : α × α => (F z.2,Y z.2)) := (hf.comp measurable_snd).prodMk (hy.comp measurable_snd)
  rw [Measure.map_apply hu (hB.prod hC),Measure.restrict_apply (hu (hB.prod hC)),
    measure_congr he,cross_rect hm hs hA (hy hC) (hY C hC),
    Measure.map_apply hf hB,Measure.map_apply hy hC,Measure.restrict_apply (hf hB),
    measure_congr he']

theorem split_price (hs : MeasurableSet S) (hf : Measurable F) (hy : Measurable Y)
    (hF : ∀ B, MeasurableSet B → ∃ A, MeasurableSet[m] A ∧ (F ⁻¹' B) =ᵐ[μ] A)
    (hY : ∀ C, MeasurableSet C → ∀ A, MeasurableSet[m] A →
      μ (A ∩ (Y ⁻¹' C)) = μ A * μ (Y ⁻¹' C))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ B, MeasurableSet B → μ.real (S ∩ (F ⁻¹' B)) ≤ a * μ.real (F ⁻¹' B) + b)
    (hd : MeasurableSet D) {Z : Set (E × G)} (hZ : MeasurableSet Z)
    (hD : D =ᵐ[μ] ((fun z => (F z,Y z)) ⁻¹' Z)) :
    (law μ hm).real (S ×ˢ D) ≤ a * μ.real D + b := by
  have he {A : Set α} (hA : MeasurableSet A) :
      law μ hm (A ×ˢ D) = (((μ.restrict A).map F).prod (μ.map Y)) Z := by
    have hu : Measurable (fun z : α × α => (F z.2,Y z.2)) :=
      (hf.comp measurable_snd).prodMk (hy.comp measurable_snd)
    rw [pair_map hm hA hf hy hF hY,Measure.map_apply hu hZ,Measure.restrict_apply (hu hZ)]
    apply measure_congr
    filter_upwards [(second μ hm).quasiMeasurePreserving.ae hD] with z hz
    change (z.1 ∈ A ∧ z.2 ∈ D) = ((F z.2,Y z.2) ∈ Z ∧ z.1 ∈ A ∧ z.2 ∈ (univ : Set α))
    change (z.2 ∈ D) = ((F z.2,Y z.2) ∈ Z) at hz
    rw [hz]
    simp only [mem_univ,and_true]
    exact propext and_comm
  have hu : μ D = ((μ.map F).prod (μ.map Y)) Z := by
    have hh := he MeasurableSet.univ
    rw [Measure.restrict_univ] at hh
    rw [←hh]
    conv_lhs => rw [←(second μ hm).map_eq]
    rw [Measure.map_apply measurable_snd hd]
    congr 1
    ext z
    simp
  have hi (B : Set E) (hB : MeasurableSet B) :
      (μ.restrict S).map F B ≤ ENNReal.ofReal a * μ.map F B + ENNReal.ofReal b := by
    have hv := ENNReal.ofReal_le_ofReal (hp B hB)
    rw [Measure.map_apply hf hB,Measure.map_apply hf hB,Measure.restrict_apply (hf hB),inter_comm]
    unfold Measure.real at hv
    rwa [ENNReal.ofReal_add (mul_nonneg ha ENNReal.toReal_nonneg) hb,ENNReal.ofReal_mul ha,
      ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top μ _)] at hv
  have hp' : law μ hm (S ×ˢ D) ≤ ENNReal.ofReal a * μ D + ENNReal.ofReal b := by
    rw [he hs,hu,Measure.prod_apply_symm hZ,Measure.prod_apply_symm hZ]
    letI : IsProbabilityMeasure (μ.map Y) := isProbabilityMeasure_map hy.aemeasurable
    refine (lintegral_mono fun y => hi _ (hZ.preimage (measurable_id.prodMk measurable_const))).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    simp only [id_eq]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_right hZ)]
  simpa only [Measure.real,ENNReal.toReal_add (by finiteness : ENNReal.ofReal a * μ D ≠ ⊤)
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    using ENNReal.toReal_mono (by finiteness) hp'

end Critical.Tangent.Even.Pieces.Twin
