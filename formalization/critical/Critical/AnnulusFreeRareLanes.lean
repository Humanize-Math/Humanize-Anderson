import Critical.AnnulusFreeRareExchange
import Critical.SpatialRestartReadTape
import Critical.AnnulusFreeAtlas

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularRareLaneFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem lane_coordinates {D Z X A B : Type} [MeasurableSpace X] [Fintype D]
    [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure Z} [IsProbabilityMeasure μ] {f : D → Z → X}
    (hf : ∀ i, Measurable (f i)) (hh : iIndepFun f μ)
    {p : D → X → A} {q : D → X → B} (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i))
    (hi : ∀ i, IndepFun (p i) (q i) (μ.map (f i))) :
    IndepFun (fun ω i => p i (f i ω)) (fun ω i => q i (f i ω)) μ := by
  let g (i : D) (ω : Z) := p i (f i ω)
  let h (i : D) (ω : Z) := q i (f i ω)
  let u (i : D) (ω : Z) := (g i ω, h i ω)
  have hg (i : D) : Measurable (g i) := (hp i).comp (hf i)
  have hk (i : D) : Measurable (h i) := (hq i).comp (hf i)
  have hu (i : D) : Measurable (u i) := (hg i).prodMk (hk i)
  have hi' (i : D) : μ.map (u i) = (μ.map (g i)).prod (μ.map (h i)) := by
    haveI : IsProbabilityMeasure (μ.map (f i)) := isProbabilityMeasure_map (hf i).aemeasurable
    have H := (indepFun_iff_map_prod_eq_prod_map_map (hp i).aemeasurable (hq i).aemeasurable).mp (hi i)
    rw [Measure.map_map ((hp i).prodMk (hq i)) (hf i),Measure.map_map (hp i) (hf i),
      Measure.map_map (hq i) (hf i)] at H
    exact H
  have H := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hu i).aemeasurable)).mp
    (hh.comp (fun i x => (p i x,q i x)) (fun i => (hp i).prodMk (hq i)))
  have H₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hg i).aemeasurable)).mp
    (hh.comp p hp)
  have H₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hk i).aemeasurable)).mp
    (hh.comp q hq)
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

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def lane {ι : Type} (u : ℕ → ι → RealTorusL2) (z : ℕ → Ω) (i : ℕ × ι) :=
  W.evaluate (u i.1 i.2) (z i.1)

theorem lane_meas {ι : Type} (u : ℕ → ι → RealTorusL2) : Measurable (lane W u) :=
  measurable_pi_lambda _ fun i => (W.measurable_evaluate _).comp (measurable_pi_apply i.1)

theorem lane_indep {ι π : Type} (u : ℕ → ι → RealTorusL2) (v : ℕ → π → RealTorusL2)
    (R : ℕ → Set UnitTorus)
    (hu : ∀ l i, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ R l → u l i x = 0)
    (hv : ∀ l i, ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ (R l)ᶜ → v l i x = 0) :
    IndepFun (lane W u) (lane W v) ν₀ := by
  classical
  let g (l : ℕ) (ω : Ω) (i : ι) := W.evaluate (u l i) ω
  let h (l : ℕ) (ω : Ω) (i : π) := W.evaluate (v l i) ω
  have hm (l : ℕ) : Measurable (g l) :=
    measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  have hn (l : ℕ) : Measurable (h l) :=
    measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  have hi (l : ℕ) : IndepFun (g l) (h l) (P : Measure Ω) :=
    whiteNoise_disjoint_region_data W (u l) (v l) disjoint_compl_right (hu l) (hv l)
  refine indepFun_realFamily_of_finset _ _
    (fun i => (measurable_pi_apply i).comp (lane_meas W u))
    (fun i => (measurable_pi_apply i).comp (lane_meas W v)) ?_
  intro s t
  let r := s.image Prod.fst ∪ t.image Prod.fst
  let f (i : r) (z : ℕ → Ω) := z i.val
  have hf (i : r) : Measurable (f i) := measurable_pi_apply _
  have hh : iIndepFun f ν₀ :=
    (Seed.projections_independent P).precomp (g := fun a : r => a.val) Subtype.val_injective
  have hi' (i : r) : IndepFun (g i.val) (h i.val) ((ν₀).map (f i)) := by
    rw [show (ν₀).map (f i) = (P : Measure Ω) from Seed.projection_law _ _]
    exact hi i.val
  let a (i : s) : r := ⟨i.val.1,Finset.mem_union.mpr
    (.inl (Finset.mem_image_of_mem _ i.property))⟩
  let b (i : t) : r := ⟨i.val.1,Finset.mem_union.mpr
    (.inr (Finset.mem_image_of_mem _ i.property))⟩
  let F (z : r → ι → ℝ) (i : s) := z (a i) i.val.2
  let G (z : r → π → ℝ) (i : t) := z (b i) i.val.2
  have hF : Measurable F := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hG : Measurable G := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  exact (lane_coordinates hf hh (fun i => hm i.val) (fun i => hn i.val) hi').comp hF hG

end Critical.Shield.Alarm.OffBall
