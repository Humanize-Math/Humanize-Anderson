import Critical.AlarmPriorClock
import Critical.AlarmFluxMixLimit

/-! The retained mixed marginal is the only marked input. Short
prefixes end before any mixed estimate is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

def PrefixMixed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
    Timing v → ∀ step : ∀ n, (v n).Retained, Mark.MixedAnchors step

theorem PrefixControl.mixedMode (h : PrefixControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hmixed : PrefixMixed W φ q m L B J rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PrefixMode W φ q m L B J K rates := by
  intro v hv ha t
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
    let u := v ∘ ρ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : ObservedRecord W φ q m L B J rates (u n).p (u n).j := ha (ρ n)
    have ho (n) := (h₀ n).1.origin
    have hd := Mark.reduce_cost d.profiles ho hu (lt_min e.top zero_lt_one)
      (min_le_right _ _) e.rate e.strength (h.capped hu h₀) b hs
    have he := Mark.endpoint_bound ho d.profiles d.moving hu (by positivity) hb
      (Boot.size_record hu (fun n => (h₀ n).1)) hK hd
    exact hr.tendsto_atTop.frequently he.frequently
  by_cases hm : ∃ᶠ n in atTop, (v n).site.microscopic
  · obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop hm
    apply hh ρ hr (fun n => Scan.Base.micro (hi n))
    simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
    exact tendsto_const_nhds
  obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have h₀ (n) : ObservedRecord W φ q m L B J rates (u n).p (u n).j := ha (ρ n)
  have ho (n) := (h₀ n).1.origin
  let step n := Classical.choice (Visit.after_start (v := u n) (ho n).regular (hi n))
  obtain ⟨r⟩ := AdmissibleRecord.reference hu (fun n => (h₀ n).1)
  exact hh ρ hr (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit (hanchor u hu h₀ step) r ho hu
      (hmixed u hu h₀ (restrictTiming t hr) step))

theorem PrefixControl.priorMixed (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hmixed : PrefixMixed W φ q m L B J rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K :=
  h.priorMode hl hb d (h.mixedMode hb d hK hmixed hanchor) hanchor

end Critical.Shield.Method

