import Critical.AnnulusBallTransfer

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-! The restrictions of the entire countable sequence of white noises
to disjoint regions are independent, including arbitrary tests in L². -/
private theorem product_coordinates {D Z X A B : Type} [MeasurableSpace X] [Fintype D]
    [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Z} [IsProbabilityMeasure μ] {f : D → Z → X}
    (hf : ∀ i, Measurable (f i)) (hh : iIndepFun f μ)
    {p : X → A} {q : X → B} (hp : Measurable p) (hq : Measurable q)
    (hi : ∀ i, IndepFun p q (μ.map (f i))) :
    IndepFun (fun ω i => p (f i ω)) (fun ω i => q (f i ω)) μ := by
  let g (i : D) (ω : Z) := p (f i ω)
  let h (i : D) (ω : Z) := q (f i ω)
  let u (i : D) (ω : Z) := (g i ω, h i ω)
  have hg (i : D) : Measurable (g i) := hp.comp (hf i)
  have hk (i : D) : Measurable (h i) := hq.comp (hf i)
  have hu (i : D) : Measurable (u i) := (hg i).prodMk (hk i)
  have hi' (i : D) : μ.map (u i) = (μ.map (g i)).prod (μ.map (h i)) := by
    haveI : IsProbabilityMeasure (μ.map (f i)) := isProbabilityMeasure_map (hf i).aemeasurable
    have H := (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hq.aemeasurable).mp (hi i)
    rw [Measure.map_map (hp.prodMk hq) (hf i),Measure.map_map hp (hf i),
      Measure.map_map hq (hf i)] at H
    exact H
  have H := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hu i).aemeasurable)).mp
    (hh.comp (fun _ x => (p x,q x)) (fun _ => hp.prodMk hq))
  have H₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hg i).aemeasurable)).mp
    (hh.comp (fun _ => p) (fun _ => hp))
  have H₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hk i).aemeasurable)).mp
    (hh.comp (fun _ => q) (fun _ => hq))
  letI (i : D) : IsProbabilityMeasure (μ.map (g i)) := isProbabilityMeasure_map (hg i).aemeasurable
  letI (i : D) : IsProbabilityMeasure (μ.map (h i)) := isProbabilityMeasure_map (hk i).aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B D
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_lambda _ hg).aemeasurable (measurable_pi_lambda _ hk).aemeasurable).mpr
  change μ.map (e ∘ fun ω i => u i ω) = _
  rw [← Measure.map_map e.measurable (measurable_pi_lambda _ hu),H,H₁,H₂]
  simp_rw [hi']
  exact (measurePreserving_arrowProdEquivProdArrow A B D
    (fun i => μ.map (g i)) (fun i => μ.map (h i))).map_eq

abbrev RawTest (U : Set UnitTorus) :=
  {f : RealTorusL2 // ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f x = 0}

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def rawRead (U : Set UnitTorus) (z : ℕ → Ω) (i : ℕ × RawTest U) :=
  W.evaluate i.2.val (z i.1)

theorem rawRead_measurable (U : Set UnitTorus) : Measurable (rawRead W U) :=
  measurable_pi_lambda _ fun i => (W.measurable_evaluate _).comp (measurable_pi_apply i.1)

def rawInfo (U : Set UnitTorus) : RawInfo Ω :=
  ⟨MeasurableSpace.comap (rawRead W U) inferInstance,(rawRead_measurable W U).comap_le⟩

theorem raw_test_measurable {U : Set UnitTorus} {f : RealTorusL2}
    (j : ℕ) (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f x = 0) :
    Measurable[(rawInfo W U).space] ((Seed.copy W j).evaluate f) := by
  have hr : Measurable[(rawInfo W U).space] (rawRead W U) := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (j,(⟨f,hf⟩ : RawTest U))).comp hr

theorem rawRead_indep {U V : Set UnitTorus} (hd : Disjoint U V) :
    IndepFun (rawRead W U) (rawRead W V) ν₀ := by
  classical
  let g (A : Set UnitTorus) (ω : Ω) (f : RawTest A) := W.evaluate f.val ω
  have hm (A : Set UnitTorus) : Measurable (g A) :=
    measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  have hi : IndepFun (g U) (g V) (P : Measure Ω) :=
    whiteNoise_disjoint_region_data W (fun f : RawTest U => f.val) (fun f : RawTest V => f.val)
      hd (fun f => f.property) (fun f => f.property)
  refine indepFun_realFamily_of_finset _ _
    (fun i => (measurable_pi_apply i).comp (rawRead_measurable W U))
    (fun i => (measurable_pi_apply i).comp (rawRead_measurable W V)) ?_
  intro s t
  let r := s.image Prod.fst ∪ t.image Prod.fst
  let f (i : r) (z : ℕ → Ω) := z i.val
  have hf (i : r) : Measurable (f i) := measurable_pi_apply _
  have hh : iIndepFun f ν₀ :=
    (Seed.projections_independent P).precomp (g := fun a : r => a.val) Subtype.val_injective
  have hi' (i : r) : IndepFun (g U) (g V) ((ν₀).map (f i)) := by
    rw [show (ν₀).map (f i) = (P : Measure Ω) from Seed.projection_law _ _]
    exact hi
  let a (i : s) : r := ⟨i.val.1,Finset.mem_union.mpr
    (.inl (Finset.mem_image_of_mem _ i.property))⟩
  let b (i : t) : r := ⟨i.val.1,Finset.mem_union.mpr
    (.inr (Finset.mem_image_of_mem _ i.property))⟩
  let F (z : r → RawTest U → ℝ) (i : s) := z (a i) i.val.2
  let G (z : r → RawTest V → ℝ) (i : t) := z (b i) i.val.2
  have hF : Measurable F := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hG : Measurable G := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  exact (product_coordinates hf hh (hm U) (hm V) hi').comp hF hG

end Critical.Shield.Alarm.OffBall

