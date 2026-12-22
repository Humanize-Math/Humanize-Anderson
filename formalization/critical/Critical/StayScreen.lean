import Critical.OuterLocalization
import Critical.StayInterior
import Critical.ReadoutStep

/-! Continuation of the chart tested on the physical operator up to
the first failure. The separate scalar test does not use a prefix
continued to the observation radius. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}

structure PrefixScreen (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  continuation : q.Continuation φ W u
  tests : q.RawContacts φ W u
    (fun f R g K δ => Nonempty (FirstContact.KernelEvidence φ W f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  C : ℝ
  large : 160000 ≤ C
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Nonempty (TerminalSpectrum.Layers φ W i (parameter (q.model φ W) i b) (scale i.last) C β)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ W) i b
      q.valid i x k → Nonempty ((q.point k (q.record i x k)).Layers φ W C β)

variable {q : Chart} {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {u : ℝ}

theorem PrefixScreen.stays {ρ β : ℝ} (h : q.PrefixScreen φ W u ρ β) :
    PhysicalStays (q.model φ W) φ W u :=
  (h.tests.contacts (Outer.threshold_nonneg φ) (Outer.outer_bounds φ W)).physical
    (kernels_interior φ W)

def PrefixScreen.regime {ρ β : ℝ} (h : q.PrefixScreen φ W u ρ β) :
    Regime φ W u Record.Box ρ β where
  model := q.model φ W
  control := h.continuation.path.control
  tests := h.stays
  speed := h.speed
  C := h.C
  large := h.large
  terminal := h.terminal
  recorded R hR := by
    refine ⟨q.L,?_⟩
    filter_upwards [h.recorded R hR] with j hj
    filter_upwards [hj] with i hi
    intro b hb k hk hv
    exact ⟨q.point k (q.record i (parameter (q.model φ W) i b) k),rfl,hi b hb k hk hv⟩

end Critical.Trajectory.Chart
