import Critical.OriginLocalPatch

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : ℕ → UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

theorem regional_mixed (he : ∀ n, 0 < ε n) (x y : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, ε n*(φ n).radius ≤ D) (hd : 2*(R+D) < dist x y) :
    IndepFun (fun ω n => (φ n).regionalSample W (ε n) (testing R x) ω)
      (fun ω n => (φ n).regionalSample W (ε n) (testing R y) ω) (P : Measure Ω) := by
  let E (z) := Metric.closedBall (z : UnitTorus) R
  letI (z : UnitTorus) : Nonempty (E z) := ⟨⟨z,Metric.mem_closedBall_self hr⟩⟩
  letI (z : UnitTorus) : CompactSpace (E z) :=
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let d (z) := TopologicalSpace.denseSeq (E z)
  let f (z) (i : ℕ × ℕ) := (φ i.1).test (he i.1) (d z i.2).1
  let X (z) (ω) (i) := W.evaluate (f z i) ω
  let Y (z) (ω) (n) := (φ n).regionalSample W (ε n) (E z) ω
  have hdis : Disjoint (Metric.closedBall x (R+D)) (Metric.closedBall y (R+D)) := by
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    linarith only [Metric.mem_closedBall.mp hx,Metric.mem_closedBall.mp hy,dist_triangle x z y,
      dist_comm x z,hd]
  have hs (z) (i : ℕ × ℕ) : ∀ᵐ p ∂(volume : Measure UnitTorus),
      p ∉ Metric.closedBall z (R+D) → f z i p = 0 := by
    filter_upwards [(φ i.1).test_zero_outside_enlargedBall (he i.1) z R (d z i.2).2] with p hp
    exact fun h => hp (fun h₀ => h (Metric.closedBall_subset_closedBall
      (add_le_add le_rfl (hu _)) h₀))
  have hi : IndepFun (X x) (X y) (P : Measure Ω) :=
    whiteNoise_disjoint_region_data W (f x) (f y) hdis (hs x) (hs y)
  have recovers (z) : ∃ T : (ℕ × ℕ → ℝ) → (ℕ → RegionalNoiseSample (E z)),
      Measurable T ∧ T ∘ X z =ᵐ[(P : Measure Ω)] Y z := by
    choose t hm ht using fun n => (φ n).exists_regionalSample_from_dense_probes W (he n) (E z)
    refine ⟨fun u n => t n (fun k => u (n,k)),
      measurable_pi_lambda _ (fun n => (hm n).comp
        (measurable_pi_lambda _ (fun k => measurable_pi_apply (n,k)))),?_⟩
    filter_upwards [ae_all_iff.mpr ht] with ω hω
    exact funext hω
  obtain ⟨F,hF,hx⟩ := recovers x
  obtain ⟨G,hG,hy⟩ := recovers y
  exact (hi.comp hF hG).congr hx hy

def mixed (j : ℕ) (z : ℕ → Ω) (n : ℕ) :=
  m.restoredTape W (φ n) (i n) r j z

theorem mixed_meas (j : ℕ) : Measurable (mixed W φ m r i j) :=
  measurable_pi_lambda _ fun n => m.restoredTape_meas W (φ n) (i n) r j

theorem mixed_raw (j : ℕ) :
    ∀ᵐ z ∂μ, ∀ n : ℕ, mixed W φ m r i j z n = m.raw W (φ n) (i n) r j z := by
  refine ae_all_iff.mpr fun n => ?_
  have he (l : Fin (j+2)) :
      ∀ᵐ z ∂μ, mixed W φ m r i j z n l = m.raw W (φ n) (i n) r j z l := by
    rcases l with ⟨k,hk⟩
    cases k with
    | zero =>
      filter_upwards [Seed.copy_sample W (φ n) 0 (i n).positive] with z hz
      exact (restore_field W (φ n) (i n) z).trans hz
    | succ k =>
      filter_upwards [Seed.copy_sample W m.d.φ (k+1) (Real.sqrt_pos.mpr (r.pos (k+1)))] with z hz
      exact hz
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact funext hz

theorem mixed_independent (hj : j < r.k) (x y : UnitTorus) (hr : 0 ≤ R)
    (hu : ∀ n, m.padding (φ n) (i n) r j ≤ D) (hd : 2*(R+D) < dist x y) :
    IndepFun (restriction (testing R x) ∘ mixed W φ m r i j)
      (restriction (testing R y) ∘ mixed W φ m r i j) μ := by
  let f (l : Fin (j+2)) (ω : ℕ → Ω) := ω l.val
  let g (l : Fin (j+2)) (z : Ω) (n : ℕ) :=
    (m.probeAt (φ n) l.val).sample W (scaleAt (i n) r l.val) z
  let p (x : UnitTorus) (u : ℕ → FieldSample) := fun n => part (testing R x) (u n)
  have hg (l) : Measurable (g l) :=
    measurable_pi_lambda _ (fun n => (m.probeAt (φ n) l.val).measurable_sample _ _)
  have hf : iIndepFun f μ := (Seed.projections_independent P).precomp Fin.val_injective
  let F (l) := g l ∘ f l
  have hm (l) : Measurable (F l) := (hg l).comp (measurable_pi_apply _)
  have hp (x) : Measurable (p x) :=
    measurable_pi_lambda _ fun n => (part_measurable _).comp (measurable_pi_apply n)
  have hhi (l) : IndepFun (p x) (p y) ((μ).map (F l)) := by
    unfold F
    rw [← Measure.map_map (hg l) (Seed.projection P l.val).measurable,
      (Seed.projection P l.val).map_eq]
    letI : IsProbabilityMeasure ((P : Measure Ω).map (g l)) := isProbabilityMeasure_map (hg l).aemeasurable
    rw [indepFun_iff_map_prod_eq_prod_map_map (hp x).aemeasurable (hp y).aemeasurable,
      Measure.map_map ((hp x).prodMk (hp y)) (hg l),
      Measure.map_map (hp x) (hg l),Measure.map_map (hp y) (hg l)]
    exact (indepFun_iff_map_prod_eq_prod_map_map ((hp x).comp (hg l)).aemeasurable
      ((hp y).comp (hg l)).aemeasurable).mp
      (regional_mixed W (fun n => m.probeAt (φ n) l.val) (fun n => scaleAt_pos (i n) r l.val) x y hr
        (fun n => (m.scaleAt_bound (φ n) (i n) r j hj l).trans (hu n)) hd)
  have hi := independent_paths hm (hf.comp g hg) (hp x) (hp y) hhi
  have he (x) : (fun z l => p x (F l z)) =ᵐ[μ]
      restriction (testing R x) ∘ mixed W φ m r i j := by
    filter_upwards [mixed_raw W φ m r i j] with z hz
    rw [Function.comp_apply,funext hz]
    rfl
  exact hi.congr (he x) (he y)

private theorem factor_joint {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {S : Set X} (hs : MeasurableSet S)
    (hu : ∀ x y, f x = f y → x ∈ S → y ∈ S) :
    ∃ T : Set Y, MeasurableSet T ∧ S = f ⁻¹' T := by
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hu x y he.symm hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_⟩
  exact fun x hx => by
    by_contra hn
    exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f (Set.mem_compl hn)) hx


theorem patched_mixed_independent (hj : j < r.k) (x y : UnitTorus) {ρ : ℝ}
    (hr : 0 ≤ R) (hρ : 0 < ρ)
    (hu : ∀ n, m.padding (φ n) (i n) r j ≤ D) (hd : 2*(R+ρ+D) < dist x y) :
    IndepFun (patch x R ρ ∘ mixed W φ m r i j)
      (patch y R ρ ∘ mixed W φ m r i j) μ := by
  let T := mixed W φ m r i j
  have he (z) {S : Set (ℕ → Tape j)} (hs : MeasurableSet S) :
      ∃ V : Set (Fin (j+2) → ℕ → RegionalNoiseSample (testing (R+ρ) z)),
      MeasurableSet V ∧ (patch z R ρ ∘ T) ⁻¹' S =
        (restriction (testing (R+ρ) z) ∘ T) ⁻¹' V := by
    let E := testing (R+ρ) z
    letI : CompactSpace E := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
    letI : BorelSpace FieldSample := ⟨rfl⟩
    letI : PolishSpace FieldSample := inferInstance
    letI : BorelSpace (Tape j) := inferInstance
    letI : PolishSpace (Tape j) := inferInstance
    letI : BorelSpace (ℕ → Tape j) := inferInstance
    letI : PolishSpace (ℕ → Tape j) := inferInstance
    obtain ⟨V,hV,h'⟩ := factor_joint (restriction_meas (j:=j) E) (patch_meas z R ρ hs)
      (fun a b hab ha => show patch z R ρ b ∈ S from by
        have hp : patch z R ρ a = patch z R ρ b :=
          funext fun n => Alarm.splice_congr hρ (fun l u hu' =>
            congrArg (fun f : RegionalNoiseSample E => f ⟨u,hu'⟩) (congrFun (congrFun hab l) n))
        rw [← hp]; exact ha)
    refine ⟨V,hV,?_⟩
    rw [Set.preimage_comp,h']
    rfl
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S F hs hf
  obtain ⟨U,hU,h₁⟩ := he x hs
  obtain ⟨V,hV,h₂⟩ := he y hf
  rw [h₁,h₂]
  exact (mixed_independent W φ m r i hj x y (by positivity) hu hd).measure_inter_preimage_eq_mul
    _ _ hU hV

end Critical.Shield.Method.Paths
