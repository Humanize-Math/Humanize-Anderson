import Critical.AnnulusUnpack

/-! A centered local test gives the OU primitive and all the data of an annular region. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {B : Type} [MeasurableSpace B] [NormedAddCommGroup B] [BorelSpace B]
  [SecondCountableTopology B] [BorelSpace E] [SecondCountableTopology E]
  {β : Measure B} [IsProbabilityMeasure β] {μ : Measure E} [IsProbabilityMeasure μ]
local notation "γ" => gaussianReal 0 1


variable {A C : Type} [MeasurableSpace A] [MeasurableSpace C]
  {ν : Measure A} [IsProbabilityMeasure ν] {ρ : Measure C} [IsProbabilityMeasure ρ]

theorem angle_ae (r : Turn ν ρ) {G : A × ℝ → Prop}
    (h : ∀ᵐ x ∂ν.prod γ, G x) :
    ∀ᵐ t ∂γ, ∀ᵐ p ∂ν.prod ρ, G (p.1,t) ∧ G ((r.mix Turn.stop p).1,t) ∧
      ∀ᵐ u : ℝ, G ((r.mix u p).1,t) := by
  obtain ⟨S,hs,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have he : ∀ᵐ z ∂ν.prod γ, z ∉ S := by rw [ae_iff];simpa using h₀
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [hh] with t ht
  have hv : ∀ᵐ p ∂ν.prod ρ, (p.1,t) ∉ S := Measure.quasiMeasurePreserving_fst.ae ht
  have hM : MeasurableSet {q : (A × C) × ℝ | ((r.mix q.2 q.1).1,t) ∉ S} :=
    hm.compl.preimage (r.joint.fst.prodMk measurable_const)
  have hu : ∀ᵐ p ∂ν.prod ρ, ∀ᵐ u : ℝ, ((r.mix u p).1,t) ∉ S :=
    (Measure.ae_ae_comm hM).mpr (.of_forall fun u => (r.law u).quasiMeasurePreserving.ae hv)
  have hi {p : A × ℝ} (hp : p ∉ S) : G p := by
    by_contra hn
    exact hp (hs hn)
  filter_upwards [hv,(r.law Turn.stop).quasiMeasurePreserving.ae hv,hu] with p ha hb hc
  exact ⟨hi ha,hi hb,hc.mono fun _ hh => hi hh⟩

end Critical.Tangent.Cylindrical

