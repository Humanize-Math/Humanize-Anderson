import Critical.BornTests
import Critical.MeterActivity
import Critical.ShortCubicRuns

/-! Every short reading is on a contact produced by the actual
mesh. Signed local derivatives are used in the velocity tests. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance frozenRunsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def FrozenRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ a : Rules, K₀ ≤ a.K ∧ a.δ ≤ 1/100 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, Measures W φ m B J b.B N a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, FrozenTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.PhysicalPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}

theorem FrozenRuns.physical (h : FrozenRuns φ W u d s m B r)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    PhysicalRuns φ W u d s m B r := by
  refine (h.and_eventually hv).mono ?_
  rintro R ⟨hR,hv⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (eventually_ge_atTop (0:ℝ)))).mono ?_
  rintro J ⟨hJ,hg,hj⟩ f hf K₀
  obtain ⟨a,hk,hd,hc,ha,ht,hw⟩ := hJ f hf (max 1 K₀)
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  let v := observe W φ m B J b.B a
  refine ⟨a,hk₂,hd,hc,?_,frozen_tests W φ m B hj v hk₁ hd (hg v) ht,hw⟩
  obtain ⟨T,ht'⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  filter_upwards [Gauge.rooms W φ m B J b.B,eventually_ge_atTop T,ha] with N hn hT hh
  intro n h₁ w h₂
  obtain ⟨d,hd,h₃⟩ := hh n h₁ w h₂
  refine ⟨d,hd,?_⟩
  filter_upwards [h₃] with z hz
  refine ⟨hz.1,?_⟩
  intro L A g he hA hu hs p
  exact (hz.2 g he hA hu hs p).balanced (ht' A (hT.trans hA) g) (hn g he hA z hu hs)

end Critical.Trajectory.Chart
