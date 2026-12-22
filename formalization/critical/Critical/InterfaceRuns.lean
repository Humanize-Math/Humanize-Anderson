import Critical.OrdinaryRuns
import Critical.ClockCutBox
import Critical.MeterFrozen

/-! The fourth cumulant is estimated on the retained arcs.
The only new comparison between grids concerns an integer endpoint. -/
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


def InterfaceRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, (∃ c > (0:ℝ), ∀ᶠ N in atTop,
      Gauge.BoundaryValues W φ m B J b.B N (Real.exp (-(c*N)))) ∧
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (a₀ : Rules) (C : ℝ),
        let a := observe W φ m.half B J b.B a₀
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, ReadSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, FrozenMeasurements W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          p.SignalTests u J A f →
          ∃ z : Batch.Transit, 8*v.accumulated ≤ z.D ∧ p.GuidedTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

theorem InterfaceRuns.ordinary {hu : d.s.β ≤ 1/100000000}
    (h : InterfaceRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    OrdinaryRuns φ W u d s m B r hu := by
  refine (h.and_eventually hv).mono ?_
  rintro R ⟨hR,hv⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually hv).mono ?_
  rintro J ⟨⟨⟨c,hc,hval⟩,hJ⟩,hg⟩
  obtain ⟨e,he⟩ := hpeel J
  refine ⟨Gauge.box_control he hb g,?_⟩
  intro f hf K₀ δ₀ hδ
  obtain ⟨c₁,K₁,hc₁,hs⟩ := Gauge.screen_diff he hb hu g
  let δ := min δ₀ (min c₁ (c/4))
  obtain ⟨a₀,C,hC,hK,hk,hd,hd',hr,hr',ht,hm,hw⟩ :=
    hJ f hf (max K₀ K₁) δ (by unfold δ; positivity)
  let a := observe W φ m.half B J b.B a₀
  let v := observe W φ m B J b.B a
  refine ⟨a₀,C,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk,hd,
    hd'.trans (min_le_left _ _),hr,ht,?_,hw⟩
  have hh : v.c ≤ min c₁ (c/4) := hr'.trans (min_le_right _ _)
  have hc' : 4*v.c ≤ c := by linarith only [hh.trans (min_le_right _ _)]
  have hs' := hs (a:=v) ((le_max_right _ _).trans hk) (hh.trans (min_le_left _ _))
  filter_upwards [hm,hval,hs',hg v,eventually_ge_atTop (0:ℝ)] with N hm h₀ h₁ h₂ hn
  refine hm.meter (h₁ h₂ ?_)
  intro A M L g' v' x hA hM hL hu hx hp
  obtain ⟨hvar,hmat⟩ := h₀ g' v' hA hM hL hu hx hp
  have hfee := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc' hn))
  exact ⟨hvar.trans hfee,fun i l => (hmat i l).trans hfee⟩

end Critical.Trajectory.Chart
