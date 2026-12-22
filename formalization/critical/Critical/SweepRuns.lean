import Critical.TransitSweepTests
import Critical.PathHarmonicMotion

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)

/-- The same large scales and measuring rules must realize the trajectory and the
last comparison. Keeping that comparison as a parameter permits a new rule for fixing
the terminal radius without changing the earlier tests. -/
def SweepRunsWith (B κ : ℝ) (hu : d.s.β ≤ 1/100000000)
    (finish : ℝ → ℝ → Rules → Prop) : Prop :=
  ∃ᶠ R in atTop, Gauge.BoardTests W φ m B R κ ∧ ∃ᶠ J in atTop,
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      (∃ θ > 0, θ ≤ 1/100000000 ∧ ∃ M > 0, ∃ d₀ > 0, ∃ F ≥ 0,
        ∀ K₁ K₂ K₃ : ℝ, ∀ᶠ N in atTop,
          OuterSweepTests W φ m B J R N C θ M hu d₀ F K₁ K₂ K₃) ∧
      finish J R (observe W φ m B J R a)

def SweepRuns (B κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  SweepRunsWith φ W d s m B κ hu (fun J R r => Batch.StripControl W φ m e B J R r κ)

variable {φ W d s m e} in
theorem SweepRunsWith.complete {hu : d.s.β ≤ 1/100000000}
    {finish : ℝ → ℝ → Rules → Prop} (h : SweepRunsWith φ W d s m B κ hu finish)
    (hf : ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∀ r, finish J R r → Batch.StripControl W φ m e B J R r κ) :
    SweepRuns φ W d s m e B κ hu := by
  refine (h.and_eventually hf).mono ?_
  rintro R ⟨⟨hr,hj⟩,hp⟩
  refine ⟨hr,(hj.and_eventually hp).mono ?_⟩
  rintro J ⟨hJ,h'⟩ Kₓ δ₀ hδ
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',hb,hs⟩ := hJ Kₓ δ₀ hδ
  exact ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',hb,h' _ hs⟩

open Alarm.Selection

def SweepEstimates {α b β γ : ℝ} (p : Parameters α b β) (e : Parameters α b γ)
    (κ : ℝ) : Prop :=
  ∀ᶠ B in atTop, Seed.OffNodes γ γ B →
    ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop, ∃ l' : Alarm.Direct.List, ∃ n' : ℕ,
      SweepRuns φ W p.readout (p.heatSeed φ W B) (p.heatCandidate φ W B l n)
        (e.heatCandidate φ W B l' n') B κ p.tiny

end Critical.Trajectory.Chart
