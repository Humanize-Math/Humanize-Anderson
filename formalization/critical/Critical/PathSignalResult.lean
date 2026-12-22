import Critical.AlarmPinLocal
import Critical.StripApply
import Critical.RadialCalibration

/-! The estimates on the shooting trajectories are required only on
prefixes satisfying the closed barriers. Uniform radial recovery and
the inner moment tests are deduced from the same analytic data. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance signalMotionResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α L ρ B : ℝ} (d : LocalPlan (α/2)) (hL : 0 < L)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def SignalRuns (hL : 0 < L) (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∃ a : Rules, a.δ < 1/4 ∧ (∀ᶠ N in atTop, a.Local N) ∧
        ∃ᶠ k in atTop, ∀ p : Batch W φ m B a k,
          let A := r.height φ d.s.β J
          p.SignalTests u J A f ∧
          ∃ (q : Chart) (mesh : (p.install f A (q.dimensions α hL)).RadialChoice d B s)
            (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.install f A (q.dimensions α hL)
            v.Continues φ W u s m B J A k f →
              v.PinPathTests φ W u d B J s m mesh align r k f

def SignalMotionInputs (hL : 0 < L) : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ m.ReadyBasis φ (L+1) B ∧ |m.badRate|+12 ≤ H ∧
    ∃ᶠ l in atTop, SignalRuns φ W u d s m hL B (rateAt l)

def SignalMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α L : ℝ) (hL : 0 < L) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ SignalMotionInputs φ W u d hL

variable {φ W u d hL} [StandardBorelSpace Ω] [Nonempty Ω]

theorem SignalMotionInputs.observations (h : SignalMotionInputs φ W u d hL)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hr : 0 < ρ) (hs' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000) :
    ∃ (q : Chart) (p : q.FixedObservations φ W u ρ), p.d.s.β = d.s.β := by
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,h₀,ha,hclip,ht⟩,hB,hseed,hc,hv,hg⟩ := (h.and_eventually
    ((fixed_range φ W d hL.le hp).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
        ((Alarm.OffBall.clipping W φ hH).and ((calibrate_closed W φ u hu hT).and
          (Gauge.exists_large (β := d.s.β) W φ)))))).exists
  have hb := hB.positive
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hl,h₁,h₂,hhalf,h₃,hgain⟩ := (ht.and_eventually
    ((uniform_closed W φ m 2 (by norm_num) g hb hT).and
      ((uniform_closed W φ m L (by linarith) g hb hT).and
        ((uniform_closed W φ m.half L (by linarith) g.half hb hT).and
          ((hv s m hd hδ g hh).and (gains W φ m g hh hb hδ hu hT)))))).exists
  obtain ⟨a,hta,hm₁⟩ := h₁ (Outer.threshold φ + 1)
  obtain ⟨z,htz,hm₂⟩ := h₂ (Outer.threshold φ + 1)
  obtain ⟨R,hR,⟨b,hb₁,hb₂,hb₃,hb₄,hJ⟩,hgain⟩ := (hl.and_eventually (h₃.and hgain)).exists
  rw [← hb₂] at hgain
  obtain ⟨J,hh',hs₀,hgain,hprice,hlarge,hA'⟩ := ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually
    (hJ.and (hgain.and ((eventually_gt_atTop (massPrice φ B b.B)).and
      ((eventually_gt_atTop (Method.Half.threshold φ L B (2*b.B))).and
      (large_height φ (rateAt l) s.half.beta (2*b.B))))))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  obtain ⟨hA,hJ',⟨f,hf⟩,hcontrol⟩ := hs₀
  obtain ⟨a,har,hal,ha'⟩ := hh' f hf
  have hb' : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨k,hw,⟨ht,hk₀⟩,p,hs₁⟩ := (ha'.and_eventually
    (hcontrol.and (Batch.signal a har hb' u hal (hg s m hd) b hJ' hprice (hgain a)))).exists
  obtain ⟨he₀,q,mesh,align,hq⟩ := hw p
  let v := p.install f ((rateAt l).height φ d.s.β J) (q.dimensions α hL)
  have he := hs₁ f hf he₀ (q.dimensions α hL)
  have hist := he.shooting hf hA hb' ht hk₀
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip]) i.length_pos.le))⟩
  have hw' := ((hq he).toCore hd).core hL hd hseed hlarge hA' hist hT hB g hK hk' hm hh hh₀ hehalf hJ'.le
    (hr.trans_le hs) hs' ha
  exact ⟨v.guarded,hw'.resolve hT hp hs hB h₀ hd hK hk'
    hta htz g hm (hm₁ K hm) (hm₂ K hm) hL (hr.trans_le hs) hs' hh ha hh₀ hf hehalf hseed hJ'.le hA
    (by linarith only [hu]) ht hk₀⟩

theorem SignalMotionFamily.observations (h : SignalMotionFamily φ W u) (hT : TalentiSharpSobolev4) :
    FixedObservationFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,L,hL,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact h.observations hT hp hs hρ hr hu

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance signalMotionResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_signal_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SignalMotionFamily φ W u) : Theorem11 φ W u :=
  (h.observations hT).result

theorem critical_window_signal_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.SignalMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_signal_motion hT h).family

theorem theorem_1_1_from_signal_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.SignalMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_signal_motion hT h).change_noise V

end Critical
