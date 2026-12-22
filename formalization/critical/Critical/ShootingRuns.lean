import Critical.PivotRuns
import Critical.PivotRecursion
import Critical.ClockCubicTests

/-! Construct the boundary problem from the initial estimates,
the block inequalities and the outer observation. Use the Fourier
coordinates on the moving strip. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def ShootingRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 0 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, ShootingTests W φ m B J b.B N C θ a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, ModalTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.CostPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}

theorem ShootingRuns.pivot (h : ShootingRuns φ W u d s m B r) (hb : 0 < B)
    (g : Alarm.Family m) (hu : d.s.β ≤ 1/100000000)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a)
    (hc : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N) :
    PivotRuns φ W u d s m B r := by
  refine (h.and_eventually (hv.and hc)).mono ?_
  rintro R ⟨hR,hv,hc⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv hc
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and hc)).mono ?_
  rintro J ⟨hJ,hg,hC⟩ f hf K₀
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨a,C,ha,hK,hk,hd,hr,⟨θ,ht,hθ,hb'⟩,hm,hw⟩ := hJ f hf K₀
  let v := observe W φ m B J b.B a
  exact ⟨a,C,ha,hK,hk,hd,hr,ShootingTests.centers ha hu ht hθ hC hb',
    SpectrumTests.integrated W φ m g hb he v (hg v)
      (ModalTests.spectrum W φ m g hb he v (hg v) hm),hw⟩

end Critical.Trajectory.Chart
