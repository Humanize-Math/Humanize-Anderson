import PaperAlignment.CommonPhiWindow
import Critical.ContactNoise
import Critical.LocalMaskFactor

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRestoreFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

namespace Exposure
variable {δ : ℝ} {hₐ : matrixCube Gₐ (1/8)} (p : Exposure (Space Ω) hₐ s δ)

def onSource (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    Exposure (ℕ → Ω) hₐ s δ where
  bare := restrictSample (restore_measurable W) p.bare
  pos := p.pos
  lower z := p.lower (restore W z)

theorem onSource_resolved (z : ℕ → Ω) :
    (p.onSource W).resolved z = p.resolved (restore W z) :=
  ((p.onSource W).inverse z).unique (p.inverse (restore W z))

theorem onSource_detector (hσ : 0 < σ) (f : UnitTorusL2) :
    (p.onSource W).detector σ f = p.detector σ f ∘ restore W := by
  funext z
  rw [Function.comp_apply,applies _ hσ,applies _ hσ,p.onSource_resolved]

theorem detector_measurable (f : UnitTorusL2) : Measurable (p.detector σ f) := by
  have he := (Lens.Scalar.entry f).measurable.comp (p.model.atDamping_measurable σ)
  change Measurable (fun z => Trajectory.FirstContact.H (Lens.Scalar.entry f (p.model.atDamping σ z)))
  have hh : Measurable Trajectory.FirstContact.H := Complex.continuous_re.measurable.comp
    (show Continuous (fun z : ℂ => 1 - Complex.I*z) by fun_prop).measurable.inv
  exact hh.comp he

end Exposure

open scoped ContinuousMap
variable [StandardBorelSpace Ω] {i : Cutoff} {j : ℕ}
theorem restored_event {S : Set (Space Ω)} (hS : MeasurableSet S)
    (he : ∀ u v, m.data W φ i a.grid j u = m.data W φ i a.grid j v → u ∈ S → v ∈ S) :
    P₀ (restore W ⁻¹' S) = Q₀ S := by
  let f := m.data W φ i a.grid j
  have hf : Measurable f := m.data_measurable W φ i a.grid j
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hy'⟩
    exact hy (he x y hy'.symm hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hS.analyticSet_image hf).measurablySeparable (hS.compl.analyticSet_image hf) hd
  have hs : S = f ⁻¹' T := by
    refine Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f (Set.mem_compl hn)) hx
  rw [hs,← Set.preimage_comp,← Measure.map_apply (hf.comp (restore_measurable W)) hm,
    ← Measure.map_apply hf hm, m.restore_law W φ i a.grid j]

theorem restored_average {δ : ℝ} {hₐ : matrixCube Gₐ (1/8)}
    (p : Exposure (Space Ω) hₐ s δ)
    (he : ∀ u v, m.data W φ i a.grid j u = m.data W φ i a.grid j v → p.bare.V u = p.bare.V v)
    (hσ : 0 < σ) (f : UnitTorusL2) :
    (p.onSource W).average (Seed.product P) σ f =
      p.average (normalProduct (Seed.product P)) σ f := by
  have hm := p.detector_measurable (σ:=σ) f
  have hr := hm.comp (restore_measurable W)
  have heq : (P₀).map (p.detector σ f ∘ restore W) = (Q₀).map (p.detector σ f) := by
    ext S hS
    rw [Measure.map_apply hr hS,Measure.map_apply hm hS,Set.preimage_comp]
    apply restored_event (W:=W) (φ:=φ) (a:=a) (i:=i) (j:=j) (hm hS)
    intro u v huv
    have hv : p.resolved u = p.resolved v := by
      rw [(p.graph_rule u).2,(p.graph_rule v).2,Exposure.graph,Exposure.graph,he u v huv]
    simp only [Set.mem_preimage,Exposure.applies _ hσ,hv,imp_self]
  have hi := congrArg (fun μ : Measure ℝ => ∫ y, y ∂μ) heq
  dsimp only at hi
  rw [integral_map hr.aemeasurable (show Measurable (fun y : ℝ => y) from measurable_id).aestronglyMeasurable,
    integral_map hm.aemeasurable (show Measurable (fun y : ℝ => y) from measurable_id).aestronglyMeasurable] at hi
  unfold Exposure.average
  rw [p.onSource_detector hσ]
  exact hi

#print axioms restored_average
end Critical.Shield.Prescribed
