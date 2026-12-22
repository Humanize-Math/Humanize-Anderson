import Critical.ContactClusterGroups
import Critical.AlarmSplice

/-! A countable family of mollifications uses one and the same white
noise. Restrictions to disjoint enlarged regions are independent
jointly in the family, not only for a fixed convolution radius. -/
noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

theorem independent_paths {D Z A B X : Type} [MeasurableSpace X] [Fintype D]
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
  (φ : UnitTorusMollifier)
  {ε : ℕ → ℝ} {D R : ℝ}

theorem regional_path (he : ∀ n, 0 < ε n) (x y : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, ε n*φ.radius ≤ D) (hd : 2*(R+D) < dist x y) :
    IndepFun (fun ω n => φ.regionalSample W (ε n) (testing R x) ω)
      (fun ω n => φ.regionalSample W (ε n) (testing R y) ω) (P : Measure Ω) := by
  let E (z) := Metric.closedBall (z : UnitTorus) R
  letI (z : UnitTorus) : Nonempty (E z) := ⟨⟨z,Metric.mem_closedBall_self hr⟩⟩
  letI (z : UnitTorus) : CompactSpace (E z) :=
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let d (z) := TopologicalSpace.denseSeq (E z)
  let f (z) (i : ℕ × ℕ) := φ.test (he i.1) (d z i.2).1
  let X (z) (ω) (i) := W.evaluate (f z i) ω
  let Y (z) (ω) (n) := φ.regionalSample W (ε n) (E z) ω
  have hdis : Disjoint (Metric.closedBall x (R+D)) (Metric.closedBall y (R+D)) := by
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    linarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,dist_triangle x z y,
      dist_comm x z,hd]
  have hs (z) (i : ℕ × ℕ) : ∀ᵐ p ∂(volume : Measure UnitTorus),
      p ∉ Metric.closedBall z (R+D) → f z i p = 0 := by
    filter_upwards [φ.test_zero_outside_enlargedBall (he i.1) z R (d z i.2).2] with p hp
    exact fun h => hp (fun h₀ => h (Metric.closedBall_subset_closedBall
      (add_le_add le_rfl (hu _)) h₀))
  have hi : IndepFun (X x) (X y) (P : Measure Ω) :=
    whiteNoise_disjoint_region_data W (f x) (f y) hdis (hs x) (hs y)
  have recovers (z) : ∃ T : (ℕ × ℕ → ℝ) → (ℕ → RegionalNoiseSample (E z)),
      Measurable T ∧ T ∘ X z =ᵐ[(P : Measure Ω)] Y z := by
    choose t hm ht using fun n => φ.exists_regionalSample_from_dense_probes W (he n) (E z)
    refine ⟨fun u n => t n (fun k => u (n,k)),
      measurable_pi_lambda _ (fun n => (hm n).comp
        (measurable_pi_lambda _ (fun k => measurable_pi_apply (n,k)))),?_⟩
    filter_upwards [ae_all_iff.mpr ht] with ω hω
    exact funext hω
  obtain ⟨F,hF,hx⟩ := recovers x
  obtain ⟨G,hG,hy⟩ := recovers y
  exact (hi.comp hF hG).congr hx hy

end Critical.Shield.Method.Paths
