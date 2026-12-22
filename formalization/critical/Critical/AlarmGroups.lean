import Critical.LocalMaskFactor

/-! Independence of finitely many local observables on the actual
noise tape. Their regions may be disconnected, including empty cells.
The proof groups the full collection of auxiliary fields before taking
any nonlinear function of them. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Seed Method

private theorem product_pairing {D Z X A B : Type} [MeasurableSpace X] [Fintype D]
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


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

private theorem probes {ε : ℝ} (hε : 0 < ε) {U E : Set UnitTorus}
    (hE : IsCompact E) (h : ∀ x ∈ E, Metric.closedBall x (ε*φ.radius) ⊆ U) :
    ∃ (f : ℕ → RealTorusL2) (p : (ℕ → ℝ) → RegionalNoiseSample E), Measurable p ∧
      (∀ a, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f a x = 0) ∧
      (∀ᵐ z ∂(P : Measure Ω), p (fun a => W.evaluate (f a) z) = part E (φ.sample W ε z)) := by
  letI := isCompact_iff_compactSpace.mp hE
  by_cases hn : Nonempty E
  · letI := hn
    obtain ⟨p,hp,hp'⟩ := φ.exists_regionalSample_from_dense_probes W hε E
    let x := TopologicalSpace.denseSeq E
    refine ⟨fun a => φ.test hε (x a).val,p,hp,?_,hp'⟩
    intro a
    have hu := φ.test_zero_outside_enlargedBall hε (x a).val 0
      (Metric.mem_closedBall_self (x := (x a).val) le_rfl)
    rw [zero_add] at hu
    exact hu.mono fun _ hy hz => hy (fun ht => hz (h _ (x a).property ht))
  · refine ⟨fun _ => 0,fun _ => 0,measurable_const,?_,?_⟩
    · intro a
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus)] with x hx _
      exact hx
    · exact ae_of_all _ fun _ => ContinuousMap.ext fun x => (hn ⟨x⟩).elim

private theorem independent_views {ε : ℝ} (hε : 0 < ε) {A B U V : Set UnitTorus}
    (hA : IsCompact A) (hB : IsCompact B) (hU : ∀ x ∈ A, Metric.closedBall x (ε*φ.radius) ⊆ U)
    (hV : ∀ x ∈ B, Metric.closedBall x (ε*φ.radius) ⊆ V) (hd : Disjoint U V) :
    IndepFun (part A) (part B) ((P : Measure Ω).map (φ.sample W ε)) := by
  obtain ⟨f,p,hp,hf,hp'⟩ := probes W φ hε hA hU
  obtain ⟨g,q,hq,hg,hq'⟩ := probes W φ hε hB hV
  have hh := ((whiteNoise_disjoint_region_data W f g hd hf hg).comp hp hq).congr hp' hq'
  have ha := part_measurable A
  have hb := part_measurable B
  have hs := φ.measurable_sample W ε
  haveI := isProbabilityMeasure_map (hs.aemeasurable (μ := (P : Measure Ω)))
  rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable,
    Measure.map_map (ha.prodMk hb) hs,Measure.map_map ha hs,Measure.map_map hb hs]
  exact (indepFun_iff_map_prod_eq_prod_map_map (ha.comp hs).aemeasurable
    (hb.comp hs).aemeasurable).mp hh

private theorem independent_regions (hj : j < r.k) {A B U V : Set UnitTorus}
    (hA : IsCompact A) (hB : IsCompact B)
    (hU : ∀ x ∈ A, Metric.closedBall x (m.padding φ i r j) ⊆ U)
    (hV : ∀ x ∈ B, Metric.closedBall x (m.padding φ i r j) ⊆ V) (hd : Disjoint U V) :
    IndepFun (fun ω => parts A (m.data W φ i r j ω))
      (fun ω => parts B (m.data W φ i r j ω)) (supply P) := by
  apply product_pairing (fun _ => m.entry_measurable W φ i r _)
    (m.independent_entries W φ i r j) (part_measurable _) (part_measurable _)
  rintro ⟨a,ha⟩
  cases a with
  | zero =>
    rw [m.entry_law_zero]
    exact independent_views W φ i.positive hA hB
      (fun x hx => (Metric.closedBall_subset_closedBall (le_max_left _ _)).trans (hU x hx))
      (fun x hx => (Metric.closedBall_subset_closedBall (le_max_left _ _)).trans (hV x hx)) hd
  | succ a =>
    rw [m.entry_law_succ]
    have h : Real.sqrt (r.t (a+1))*m.d.φ.radius ≤ m.padding φ i r j :=
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (r.increasing (show a+1 ≤ j+1 by omega) hj))
        m.d.φ.radius_nonneg).trans (le_max_right _ _)
    exact independent_views W m.d.φ (Real.sqrt_pos.mpr (r.pos _)) hA hB
      (fun x hx => (Metric.closedBall_subset_closedBall h).trans (hU x hx))
      (fun x hx => (Metric.closedBall_subset_closedBall h).trans (hV x hx)) hd

private theorem depends {A : Set UnitTorus} (ha : IsCompact A)
    {S : Set (Tape j)} (hs : MeasurableSet S)
    (hu : ∀ u v : Tape j, (∀ a, ∀ x ∈ A, (u a x).re = (v a x).re) → u ∈ S → v ∈ S) :
    ∃ T : Set (Fin (j+2) → RegionalNoiseSample A), MeasurableSet T ∧ S = parts A ⁻¹' T := by
  letI := isCompact_iff_compactSpace.mp ha
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  let f := parts (d := j+2) A
  have hf : Measurable f := parts_measurable A
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hu x y (fun a z hz => congrArg
      (fun p : RegionalNoiseSample A => p (⟨z,hz⟩ : A)) (congrFun he.symm a)) hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_⟩
  intro x hx
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp hc
    (Set.mem_image_of_mem f (show x ∈ Sᶜ from hn)) hx

theorem separated_groups (hj : j < r.k) {I : Type} (A U : I → Set UnitTorus)
    (ha : ∀ a, IsCompact (A a))
    (hu : ∀ a, ∀ x ∈ A a, Metric.closedBall x (m.padding φ i r j) ⊆ U a)
    (hd : Pairwise (Disjoint on U))
    (X : I → Tape j → ℝ) (hm : ∀ a, Measurable (X a))
    (hx : ∀ a, ∀ u v : Tape j, (∀ b, ∀ x ∈ A a, (u b x).re = (v b x).re) → X a u = X a v) :
    iIndepFun (fun a z => X a (m.data W φ i r j z)) (supply P) := by
  classical
  let Y (a : I) (z : Space Ω) := X a (m.data W φ i r j z)
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro t T hT
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hta ih =>
    let B := ⋃ b : t, A b.1
    let V := ⋃ b : t, U b.1
    have hc : IsCompact B := isCompact_iUnion fun b => ha b.1
    have hv : ∀ x ∈ B, Metric.closedBall x (m.padding φ i r j) ⊆ V := by
      intro x h
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h
      exact (hu b.1 x hb).trans (Set.subset_iUnion (fun c : t => U c.1) b)
    have he : Disjoint (U a) V := by
      refine Set.disjoint_left.mpr fun x h h' => ?_
      obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h'
      exact Set.disjoint_left.mp (hd (show a ≠ b.1 from fun he => hta (he ▸ b.2))) h hb
    let S := ⋂ b : t, X b.1 ⁻¹' T b.1
    have hs : MeasurableSet S := MeasurableSet.iInter fun b =>
      hm _ (hT b.1 (Finset.mem_insert_of_mem b.2))
    have ht : MeasurableSet (X a ⁻¹' T a) := hm _ (hT a (Finset.mem_insert_self _ _))
    obtain ⟨P₁,hP₁,h₁⟩ := depends j (ha a) ht (by
      intro u v huv hu'
      change X a v ∈ T a
      rw [← hx a u v huv]
      exact hu')
    obtain ⟨P₂,hP₂,h₂⟩ := depends j hc hs (by
      intro u v huv hu'
      refine Set.mem_iInter.mpr fun b => ?_
      have he := hx b.1 u v (fun k x h =>
        huv k x (Set.mem_iUnion.mpr ⟨b,h⟩))
      change X b.1 v ∈ T b.1
      rw [← he]
      exact Set.mem_iInter.mp hu' b)
    have e₁ : (fun z => parts (A a) (m.data W φ i r j z)) ⁻¹' P₁ = Y a ⁻¹' T a := by
      exact congrArg (fun D => m.data W φ i r j ⁻¹' D) h₁.symm
    have e₂ : (fun z => parts B (m.data W φ i r j z)) ⁻¹' P₂ = ⋂ b ∈ t, Y b ⁻¹' T b := by
      change m.data W φ i r j ⁻¹' (parts B ⁻¹' P₂) = _
      rw [← h₂]
      ext z
      simp only [Set.mem_preimage,S,Set.mem_iInter,Subtype.forall,Y]
    have h := (independent_regions W φ i m r j hj (ha a) hc (hu a) hv he).measure_inter_preimage_eq_mul
      P₁ P₂ hP₁ hP₂
    rw [e₁,e₂] at h
    change (supply P) (⋂ b ∈ insert a t, Y b ⁻¹' T b) =
      ∏ b ∈ insert a t, (supply P) (Y b ⁻¹' T b)
    rw [Finset.set_biInter_insert,Finset.prod_insert hta,h]
    exact congrArg (fun d => (supply P) (Y a ⁻¹' T a)*d)
      (ih fun b hb => hT b (Finset.mem_insert_of_mem hb))

end Critical.Shield.Alarm
