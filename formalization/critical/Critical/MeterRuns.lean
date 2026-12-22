import Critical.ModulationStrip
import Critical.MeterFocus
import Critical.BornRuns

/-! Only derivatives at the point where a velocity is selected
are used to generate a trajectory. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance focusRunsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def FocusedRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 0 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, Focused W φ m B J b.B N C a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, ProjectedTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.PhysicalPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}


theorem FocusedRuns.generated (h : FocusedRuns φ W u d s m B r)
    (hu : d.s.β ≤ 1/100000000) (hb : 0 < B) (g : Alarm.Family m)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hs : ∀ J : ℝ, Spatial.ScarceAt W φ m 2 B J (r.height φ d.s.β J))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    PhysicalGenerated φ W u d s m B r := by
  refine (h.and_eventually (hv.and (eventually_ge_atTop (40:ℝ)))).mono ?_
  rintro R ⟨hR,hv,h₀⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv h₀
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and
    ((eventually_gt_atTop b.M).and ((eventually_gt_atTop (massPrice φ B b.B)).and
      (large_height φ r s.beta (2*b.B)))))).mono ?_
  rintro J ⟨hJ,hg',hj,hp,ha⟩ f hf
  have hβ : d.s.β ≤ 1 := by linarith only [hu]
  have hshort : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨K₁,h₁⟩ := operator_tests W φ m B J b.B hβ
  obtain ⟨K₂,h₂⟩ := Batch.direct (rates := r) b hshort h₀ hg hj hp (by linarith only [ha,h₀]) (hs J).scarce
  obtain ⟨a,C,hC,hK,hk,hd,hc,ha,ht,hk'⟩ := hJ f hf (max K₁ K₂)
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  let v := observe W φ m B J b.B a
  have hh : ∀ᶠ N in atTop, v.Local N ∧ ObservesMean W φ m B J b.B N v := by
    filter_upwards [focused_local W φ m J b.B hu hclip hC,ha] with N hf hh
    exact hf a hd hK (by linarith only [hc,hu]) hh
  have hd' : a.δ ≤ 1/100 := by linarith only [hd]
  have hk₀ : 1 ≤ a.K := by linarith only [a.size]
  obtain ⟨e,he⟩ := hpeel J
  have hj' := (zero_le_one.trans hb₃).trans hj.le
  have hp := projected_tests W φ m g hb hj' he v hk₀ hd' (hg' v) ht
  have ht' := frozen_tests W φ m B hj' v hk₀ hd' (hg' v) hp
  have h₃ := h₂ v hk₂ hd' hc (hg' v) (hh.mono fun _ h => h.2) (h₁ v hk₁ hd' ht')
  refine ⟨v,lt_of_le_of_lt hd' (by norm_num : (1:ℝ)/100 < 1/4),(hk'.and_eventually
    ((Batch.generate v (hh.mono fun _ h => h.1) hg).and h₃)).mono ?_⟩
  rintro k ⟨h₄,⟨w⟩,h₅⟩
  exact ⟨w,h₅ w.canonical u _ f,h₄ w⟩

end Critical.Trajectory.Chart
