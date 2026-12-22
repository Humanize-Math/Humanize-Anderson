import Critical.AlarmPriorUniform
import Critical.AlarmFluxMeanLimit

/-! The two alarm branches need only a one-sided bound on the actual
constant-mode energy at a single time before the mask. No marked
expectation limit or probe concentration is a hypothesis. -/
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




def PrefixMode (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B J K : ℝ)
    (rates : Contact.Rates) : Prop :=
  ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
    Timing v → ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K

theorem PrefixControl.mean (h : PrefixControl W φ q m L B J rates e)
    (d : Family m) (hmean : PrefixMode W φ q m L B J K rates) :
    PrefixMean W φ q m L B J K rates := by
  intro v hv ha t
  obtain ⟨ξ,hξ,h₀⟩ := extraction_of_frequently_atTop (hmean v hv ha t)
  have hc (n) : Mark.zeroMode (v (ξ n)) 0 ∈ Set.Icc (0:ℝ) K :=
    ⟨Mark.nonnegative (ha (ξ n)).1.origin _,h₀ n⟩
  obtain ⟨c,hc,γ,hγ,hh⟩ := isCompact_Icc.tendsto_subseq hc
  let ρ := ξ ∘ γ
  have hr : StrictMono ρ := hξ.comp hγ
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have ha' (n) : ObservedRecord W φ q m L B J rates (u n).p (u n).j := ha (ρ n)
  refine ⟨ρ,hr,c,hc,?_⟩
  exact Mark.from_zeroMode d.profiles d.moving (fun n => (ha' n).1.origin) hu
    (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate e.strength (h.capped hu ha')
    (restrictTiming t hr) hh

theorem PrefixControl.priorMode (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hmean : PrefixMode W φ q m L B J K rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K := by
  exact h.priorTests hl hb d (h.mean d hmean) hanchor

end Critical.Shield.Method
