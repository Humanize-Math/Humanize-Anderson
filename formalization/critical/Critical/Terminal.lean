import Critical.Bounded
import Critical.ModelInputs
import Critical.Corollary
import Critical.EndpointTrace
import Critical.RecordProjection
import Critical.ProbabilityComplete

/-!
Sections 15–16. One initial construction for the law at order 16.
Each further order may use its own shooting midpoint, dyadic cutoff,
and screening parameters. The masses in the
window are still evaluated using the original physical reference mass.
-/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] fourier_separable
set_option maxHeartbeats 1000000
namespace Trajectory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ)

/-- Coarse and terminal physical points share the same mollifier,
white noise and constants. Only the parameters and screened insertion
chains vary along the path. -/
structure Fine (t : ℝ) (K : Type*) [TopologicalSpace K] where
  model : Model K
  control : Control model φ W u
  tests : PhysicalStays model φ W u
  α : ℝ
  ξ : ℝ
  a : ℝ
  B : ℝ
  sizes : 0 < α ∧ 0 < ξ ∧ 0 < a ∧ 2 ≤ B ∧ 4*ξ < 2*t*α ∧ 32*α + a ≤ model.rate/2
  endpoint : EndpointTrace model φ W u B ξ a
  recorded : ∀ R : ℝ, 0 < R → ∃ L : ℝ, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j (model.last i), Alive model i b k →
      ∃ p : Record.Point (scale k) L,
        model.law k (model.record i (parameter model i b) k) = p.law φ W ∧
        Nonempty (p.Layers φ W endpoint.C endpoint.β)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {φ W u} {t : ℝ} {ν : ℝ → Law}

private theorem first (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u m : ℝ) :
    Tendsto Prod.fst (window φ W u (𝓝 m)) (Cutoff.approach u) :=
  ((window_spec φ W).mp (show Tendsto id (window φ W u (𝓝 m)) (window φ W u (𝓝 m))
    from tendsto_id)).1

omit [CompactSpace K] in
theorem Fine.projected (f : Fine φ W u t K) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j (f.model.last i), Alive f.model i b k →
        Nonempty (Projected Ω (f.model.law k
          (f.model.record i (parameter f.model i b) k)) f.B f.ξ f.a (scale k)) := by
  obtain ⟨L,hl⟩ := f.recorded R hR
  have he := Record.projected φ W L f.endpoint.large f.endpoint.pos f.sizes.2.2.1
    f.endpoint.small f.endpoint.size
  obtain ⟨j₀,hj⟩ := eventually_atTop.1 (scale_tendsto.eventually he)
  filter_upwards [hl,eventually_ge_atTop j₀] with j hj' hmin
  filter_upwards [hj'] with i hi
  intro b hb k hk ha
  obtain ⟨p,hp,hs⟩ := hi b hb k hk ha
  rw [hp]
  exact hj k (hmin.trans (Finset.mem_Ico.mp hk).1) p hs.some.stages

def Fine.bands (f : Fine φ W u t K) (hl : WindowLimit φ W u ν) :
    SpectralBands φ W lawHomeo u t (Ω × ℝ) where
  lp := ⟨3,by norm_num,fun _ _ => le_rfl⟩
  α := f.α
  ξ := f.ξ
  a := f.a
  c := f.model.rate/2
  B := f.B
  parameters := f.sizes
  last z := f.model.last z.1
  covers m := ((first φ W u m).eventually f.model.covers).mono fun _ h => h.2.le
  terminal m := by
    obtain ⟨R,hR,hr⟩ := f.control.bounded f.tests.stays hl m
    have he := f.endpoint.terminal f.control f.sizes.2.2.1 hR
    filter_upwards [hr,(first φ W u m).eventually he] with z hz ht
    have hh := ht (relative f.model z) hz
    rw [restore] at hh
    exact ⟨hh.some.interpolated.traceData⟩
  comparison m := by
    obtain ⟨R,hR,hr⟩ := f.control.bounded f.tests.stays hl m
    filter_upwards [f.projected hR,f.control.path hR] with j hj hpath
    filter_upwards [hr,(first φ W u m).eventually hj,(first φ W u m).eventually hpath]
      with z hz hrec hp
    intro k hk
    let b := relative f.model z
    obtain ⟨ha,hd⟩ := hp b hz k hk
    refine ⟨f.model.law k (f.model.record z.1 (parameter f.model z.1 b) k),?_,
      ⟨(hrec b hz k hk ha).some.interpolated.traceData⟩⟩
    change dist (lawHomeo.symm (physicalLaw φ W z.1 (parameter f.model z.1 b)))
      (lawAt f.model φ W z.1 b k) ≤ _ at hd
    rw [lawAt,if_pos (Finset.mem_Ico.mp hk).2] at hd
    have he : physicalLaw φ W z.1 (parameter f.model z.1 b) = actual φ W z := by
      unfold b
      rw [restore]; rfl
    rw [he] at hd
    exact hd.trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (le_trans (by norm_num : (1:ℝ) ≤ 2) f.sizes.2.2.2.1))

end Trajectory

open Trajectory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {K J : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [TopologicalSpace J] [CompactSpace J]
    {d : Model K}

/-- The two remaining sets of finite-scale analytic hypotheses are Inputs
(comparison and tests) and Fine (individual spectra). -/
theorem theorem_1_1
    (h : Inputs d φ W u)
    (b : ∀ t : ℝ, 0 < t → t < 16 → Nonempty (Fine φ W u t J)) :
    Theorem11 φ W u := by
  letI := levyProkhorov_complete Fourier
  let c := h.construction
  have he := physical_estimates φ W lawHomeo (scheme d φ W u) c.localEstimates
  obtain ⟨ν,hν⟩ := critical_window_16 φ W lawHomeo (scheme d φ W u) he
  refine ⟨ν,hν,fun t ht => ?_⟩
  rcases lt_or_ge t 16 with h₁ | h₁
  · obtain ⟨f⟩ := b t ht h₁
    exact improve_order φ W lawHomeo hν h₁
      (((f.bands hν).estimates ht ScaledLP.BL).fourierTails ht h₁)
  · exact lower_order φ W hν h₁

end Critical
