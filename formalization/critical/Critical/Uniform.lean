import Critical.KernelFamily
import Critical.Budget

/-! The order of choices in §§15–16. Obtain a positive rate uniform
over the small screening parameters, then choose the Sobolev bandwidth
and only then select β. The estimates may come from different schemes
for different β. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] fourier_separable
set_option maxHeartbeats 950000

namespace Trajectory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ)

/-- The comparison exponent has a lower bound ρ. The trace prefactor
may depend on β. No Sobolev parameters are inputs to this construction. -/
structure Regime (K : Type*) [TopologicalSpace K] (ρ β : ℝ) where
  model : Model K
  control : Control model φ W u
  tests : PhysicalStays model φ W u
  speed : ρ ≤ model.rate
  C : ℝ
  large : 160000 ≤ C
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Nonempty (TerminalSpectrum.Layers φ W i (parameter model i b) (scale (model.last i)) C β)
  recorded : ∀ R : ℝ, 0 < R → ∃ L : ℝ, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j (model.last i), Alive model i b k →
      ∃ p : Record.Point (scale k) L,
        model.law k (model.record i (parameter model i b) k) = p.law φ W ∧
        Nonempty (p.Layers φ W C β)

def Uniform (K : Type*) [TopologicalSpace K] :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ), Nonempty (Regime φ W u K ρ β)

variable {K : Type*} [TopologicalSpace K] {φ W u}

theorem Uniform.orders (h : Uniform φ W u K) (t : ℝ) (ht : 0 < t) (_ht' : t < 16) :
    Nonempty (Fine φ W u t K) := by
  obtain ⟨ρ,hρ,hsmall⟩ := h
  obtain ⟨p⟩ := Budget.choose hρ (by norm_num : (0:ℝ) < 1) ht
  obtain ⟨a,ha,hs,hξ,hr⟩ := p.tail
  have htiny : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ β < p.β := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds p.stopping.1)] with β hβ hβ'
    exact ⟨hβ,hβ'⟩
  obtain ⟨β,⟨d⟩,hb,hb'⟩ := (hsmall.and_eventually htiny).exists
  let B := max 2 (max (4+3*d.C*Real.exp 2+d.C) (3*d.C+2*Wegner.constant*d.C))
  have hsmall' : 5*β+a ≤ p.ξ := by linarith only [hb',hs]
  have hB : 4+3*d.C*Real.exp 2+d.C ≤ B ∧ 3*d.C+2*Wegner.constant*d.C ≤ B :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  let he : EndpointTrace d.model φ W u B p.ξ a :=
    ⟨d.C,β,d.large,hb,hsmall',hB,d.terminal⟩
  exact ⟨⟨d.model,d.control,d.tests,p.α,p.ξ,a,B,
    ⟨p.projection.1,p.margin.1,ha,le_max_left _ _,hξ,hr.trans
      (div_le_div_of_nonneg_right d.speed (by norm_num))⟩,he,d.recorded⟩⟩

end Trajectory
open Trajectory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {K J : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
    [TopologicalSpace J] [CompactSpace J]
    {d : Model K}

/-- A sequence of arbitrarily small screening parameters with uniform
law comparison rate gives all orders simultaneously. -/
theorem critical_window_uniform (h : Inputs d φ W u) (b : Uniform φ W u J) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν ∧
      ∀ m₁ m₂, Tendsto (fun j => h.construction.localEstimates.observable.value j (ν m₂) -
        h.construction.localEstimates.observable.value j (ν m₁)) atTop (𝓝 (m₂-m₁)) :=
  critical_window_main h b.orders

end Critical
