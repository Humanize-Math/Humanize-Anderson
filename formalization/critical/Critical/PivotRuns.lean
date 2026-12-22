import Critical.ResidualRuns
import Critical.PivotTests

/-! The local direction is selected once. Its shot estimates are
only needed at that center on a fixed mesh and under a prefix cap. -/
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


def PivotRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 0 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, CenterTests W φ m B J b.B N C a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, IntegratedTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.CostPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}




theorem PivotRuns.integrated (h : PivotRuns φ W u d s m B r)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N) :
    IntegratedRuns φ W u d s m B r := by
  refine (h.and_eventually hv).mono ?_
  rintro R ⟨hR,hv⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (eventually_gt_atTop (0:ℝ)))).mono ?_
  rintro J ⟨hJ,hg',hj⟩ f hf K₀
  obtain ⟨a,C,hC,hK,hk,hd,hc,ha,ht,hw⟩ := hJ f hf K₀
  refine ⟨a,C,hC,hK,hk,hd,hc,?_,ht,hw⟩
  filter_upwards [ha,hg',NearSite.rooms W φ m B J hg hj,eventually_gt_atTop (0:ℝ)]
    with N hN hV hr hn
  exact hN.focused hV hn hr

end Critical.Trajectory.Chart
