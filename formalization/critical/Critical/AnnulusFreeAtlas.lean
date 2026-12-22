import Critical.AnnulusAtlasRestrict
import Critical.AnnulusAtlasProjection
import Critical.AnnulusFreePrimitive
import Critical.AnnulusFreeCompleted
import Critical.AnnulusFreeRaw
import Critical.AnnulusTube

/-! The local Gaussian tape is measurable with respect to the full raw noise record. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance freeAtlasLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Raw
open Channel Local FreeSum Shield.Alarm.OffBall



local instance freeAtlasLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeAtlasLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


theorem atlas_separating (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] :
    ∃ ℓ : ℕ → E →L[ℝ] ℝ, MeasurableEmbedding (fun z i => ℓ i z) := by
  choose x h₁ h₂ using fun n => exists_dual_vector'' ℝ (denseSeq E n)
  have hc : Continuous (fun z i => x i z) := continuous_pi fun i => (x i).continuous
  refine ⟨x,hc.measurableEmbedding ?_⟩
  intro u v huv
  by_contra hn
  let w := u-v
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt w (half_pos hw)
  have hx : x i w = 0 := by
    rw [show w = u-v from rfl,map_sub,sub_eq_zero]
    exact congrFun huv i
  have hh := (x i).le_opNorm (w - denseSeq E i)
  rw [map_sub,hx,zero_sub,norm_neg,h₂,Real.norm_eq_abs] at hh
  change |‖denseSeq E i‖| ≤ _ at hh
  rw [abs_of_nonneg (norm_nonneg _)] at hh
  have hu := hh.trans (mul_le_of_le_one_left (norm_nonneg _) (h₁ i))
  rw [dist_eq_norm] at hi
  linarith only [norm_sub_norm_le w (denseSeq E i),hu,hi]

private theorem atlas_pi {X : Type*} (m : MeasurableSpace X) (F : ℕ → X → ℝ)
    (h : ∀ i, Measurable[m] (F i)) : Measurable[m] (fun x i => F i x) := by
  letI : MeasurableSpace X := m
  exact measurable_pi_lambda _ h

theorem projected_tape (a : Fin n → Channel) (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)
    {U : Set UnitTorus} (hu : ∀ u i, Supported (k u i) U) :
    ∃ V : (ℕ → Ω) → Tape a, Measurable[(rawInfo W U).space] V ∧
      V =ᵐ[ν₀] Raw.localField W a k := by
  obtain ⟨ℓ,hℓ⟩ := atlas_separating (Tape a)
  let c (x : Tape a) (i : ℕ) := ℓ i x
  let g := Function.extend c id (fun _ => (0:Tape a))
  have hg : Measurable g := hℓ.measurable_extend measurable_id measurable_const
  have he (x : Tape a) : g (c x) = x := hℓ.injective.extend_apply id (fun _ => (0:Tape a)) x
  let u (i : ℕ) := project k (probe (fullShift a) (ℓ i))
  have hs (i : ℕ) : ∀ᵐ z ∂ν₀, (joint W n).read (u i) z = ℓ i (Raw.localField W a k z) := by
    have hh := (Raw.local_test W a k).linear (ℓ i)
    rw [Projection.local_probe,projection_probe] at hh
    exact hh
  have hm (i : ℕ) : Measurable[(rawInfo W U).space] ((joint W n).read (u i)) := by
    change Measurable[(rawInfo W U).space]
      (fun z : ℕ → Ω => ∑ j : Fin n, W.evaluate (u i j) (z j))
    exact Finset.measurable_sum _ fun j _ => raw_test_measurable W j.val (hu _ j)
  have hm' : Measurable[(rawInfo W U).space]
      (fun z i => (joint W n).read (u i) z) := by
    exact atlas_pi _ (fun i => (joint W n).read (u i)) hm
  refine ⟨fun z => g (fun i => (joint W n).read (u i) z),
    hg.comp hm',?_⟩
  filter_upwards [ae_all_iff.mpr hs] with z hz
  exact (congrArg g (show (fun i => (joint W n).read (u i) z) =
    c (Raw.localField W a k z) from funext hz)).trans (he _)

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace Readings
variable (v : Readings a Γ I A) (d : Stencil Γ I n A)

theorem inside (p : I) (t : Γ) {U : Set UnitTorus}
    (hu : ∀ u i, Supported (d.region p t u i) U) :
    Measurable[(regions W).completed.info U] ((v.realize W d).Y p t) := by
  obtain ⟨F,hF,he⟩ := projected_tape W a _ hu
  have hh : Measurable (v.F W d p t) :=
    (v.measured_F W d p).comp (measurable_const.prodMk measurable_id)
  refine (regions W).version (hh.comp hF) ?_
  filter_upwards [(v.realize W d).local_test p t,he] with z hz hf
  rw [hz,Function.comp_apply,hf]

theorem centered (p : I) (t : Γ) : (∫ z, (v.realize W d).Y p t z ∂ν₀) = 0 := by
  rw [integral_congr_ae ((v.realize W d).local_test p t)]
  exact (v.price W d p t).2.1

private theorem atlas_norm {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E]
    {U : Γ → X → E} (hm : StronglyMeasurable (Function.uncurry U)) (t : Γ) :
    Measurable (fun z => ‖U t z‖) :=
  hm.norm.measurable.comp (measurable_const.prodMk measurable_id)

private theorem ready_price {X : Type} [MeasurableSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} (Y : X → ℝ) (N : X → ℝ) (U : X → E)
    {c B : ℝ} (hy : Bill μ (fun z => c * Y z) B)
    (hu : Measurable (fun z => ‖U z‖))
    (p : ∃ b : Region μ Y N U, b.Regular ∧ ∀ u, ‖b.includeLocal u‖ = ‖u‖) :
    Bill μ (fun z => ‖c • U z‖) (Turn.stop*B) := by
  obtain ⟨b,hr,hi⟩ := p
  exact b.signed_primitive (c:=c) hr hi hu hy

theorem primitive_bound (p : I × I) (hp : p ∈ d.active) (t : Γ) {c B : ℝ}
    (hy : Bill ν₀ (fun z => c * (v.motion W d).localY t p.1 z) B) :
    Bill ν₀ (fun z => ‖c • (v.motion W d).primitive t p.1 z‖) (Turn.stop*B) := by
  let m := v.motion W d
  refine ready_price (m.localY t p.1) (m.noise t p.2) (m.primitive t p.1) hy ?_ ?_
  · exact atlas_norm (U:=(v.realize W d).U p.1) ((v.realize W d).moved p.1) t
  obtain ⟨b,hr,hi,_⟩ := v.single W d t p hp
  exact ⟨b,hr,hi⟩


private theorem measurable_by_probes {X H : Type} (m : MeasurableSpace X)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H] [CompleteSpace H]
    (F : X → H) (h : ∀ L : H →L[ℝ] ℝ, Measurable[m] (fun z => L (F z))) :
    StronglyMeasurable[m] F := by
  letI : MeasurableSpace X := m
  letI : MeasurableSpace H := borel _
  letI : BorelSpace H := ⟨rfl⟩
  obtain ⟨ℓ,hℓ⟩ := atlas_separating H
  exact (hℓ.measurable_comp_iff.mp
    (measurable_pi_lambda _ fun i => h (ℓ i))).stronglyMeasurable

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem score_local (p : I) (t : Γ) (u : Directions n) :
    Measurable (fun x : Tape a => ∫ q,
      v.F W d p t (spinPair (-q.2) (x,Raw.localField W a (d.region p t) q.1)).1 *
        scalarSample W u q.1 ∂(ν₀).prod Turn.arc) := by
  let X := Raw.localField W a (d.region p t)
  let G (q : Tape a × ((ℕ → Ω) × ℝ)) :=
    v.F W d p t (spinPair (-q.2.2) (q.1,X q.2.1)).1 * scalarSample W u q.2.1
  have hx : Measurable X := (Raw.local_test W a (d.region p t)).measured
  have hf : Measurable (v.F W d p t) :=
    (v.measured_F W d p).comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (scalarSample W u) :=
    (scalarSample_measurable W (F:=fun _ : ℝ => u) stronglyMeasurable_const).comp
      (f:=fun z : ℕ → Ω => ((0:ℝ),z)) (measurable_const.prodMk measurable_id)
  have hg : Measurable G :=
    (hf.comp (spinPair_cont.measurable.comp
      ((measurable_fst.prodMk (hx.comp measurable_snd.fst)).prodMk measurable_snd.snd.neg)).fst).mul
      (hn.comp measurable_snd.fst)
  exact (hg.stronglyMeasurable.integral_prod_right' (ν:=(ν₀).prod Turn.arc)).measurable

theorem primitive_inside (p : I) (t : Γ) {U : Set UnitTorus}
    (hu : ∀ u i, Supported (d.region p t u i) U) :
    StronglyMeasurable[(regions W).completed.info U] ((v.realize W d).U p t) := by
  obtain ⟨V,hV,he⟩ := projected_tape W a _ hu
  let j := d.region p t
  let F := v.F W d p t
  let X := Raw.localField W a j
  have hf : Measurable F :=
    (v.measured_F W d p).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z => F (X z)^2) ν₀ := (v.price W d p t).1
  apply measurable_by_probes
  intro L
  let u := project j (L.adjoint 1)
  have hh := Raw.integralSample_ae W (j:=j) (X:=X) (a:=a)
    (Filter.EventuallyEq.rfl) hf hi L
  refine (regions W).version ((v.score_local W d p t u).comp hV) ?_
  filter_upwards [hh,(v.realize W d).identity p t,he] with z hz hv hV'
  rw [hv,← hz,Function.comp_apply,hV']
  rfl

theorem primitive_projection (p : I) (t : Γ) :
    ∀ᵐ z ∂ν₀, (v.realize W d).U p t z ∈ Set.range (d.region p t) := by
  filter_upwards [(v.realize W d).identity p t] with z hz
  rw [hz]
  exact ⟨_,rfl⟩

end Readings
end Raw
end Critical.Tangent.Cylindrical
