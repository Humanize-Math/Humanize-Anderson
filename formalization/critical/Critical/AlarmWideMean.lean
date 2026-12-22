import Critical.AlarmWidePeel
import Critical.AlarmWideAnchors

/-! The retained mixed evolution follows from the same unmarked low
orders and local estimates as the ordinary scan. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

namespace SurveyRange

theorem mode (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hv : Tendsto (length v) atTop atTop) (ha : ∀ n, (v n).Trusted) :
    ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
  obtain ⟨p,hp,ht⟩ := h.points
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
    let u := v ∘ ρ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : (u n).Trusted := ha (ρ n)
    have ho (n) := h.origin _ (u n).allowed
    have hd := Mark.reduce_cost d.profiles ho hu p.top hp p.rate p.strength (ht u hu h₀) b hs
    have he := Mark.endpoint_bound ho d.profiles d.moving hu (by positivity) hb
      (WideRecord.size hu (fun n => h.record _ (u n).allowed)) hK hd
    exact hr.tendsto_atTop.frequently he.frequently
  by_cases hm : ∃ᶠ n in atTop, (v n).site.microscopic
  · obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop hm
    apply hh ρ hr (fun n => Scan.Base.micro (hi n))
    simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
    exact tendsto_const_nhds
  obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have h₀ (n) : (u n).Trusted := ha (ρ n)
  have ho (n) := h.origin _ (u n).allowed
  let step n := Classical.choice (Visit.after_start (v := u n) (ho n).regular (hi n))
  have hm := fun n => h.record _ (u n).allowed
  obtain ⟨r⟩ := WideRecord.reference hu hm
  have hc := h.anchors hb d hu h₀ step
  have hd := Mark.mixed_third (step := step) d.profiles d.moving p.strength p.top hp p.rate ho hu
    (ht u hu h₀) hb (by positivity) (WideRecord.size hu hm)
  have he := hd.smooth hc r ho hu d.profiles p.top hp p.rate p.strength (ht u hu h₀)
  exact hh ρ hr (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit hc r ho hu (he.anchors d.profiles d.moving hu r hc ho))

theorem mean (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (d : Family m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hv : Tendsto (length v) atTop atTop) (ha : ∀ n, (v n).Trusted) (t : Timing v) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ c ∈ Set.Icc (0:ℝ) K,
      Mark.Average (v ∘ ρ) (show (0:ℝ) < 1/4 by norm_num) c := by
  obtain ⟨ξ,hξ,h₀⟩ := extraction_of_frequently_atTop (h.mode hb d hK hv ha)
  have hc (n) : Mark.zeroMode (v (ξ n)) 0 ∈ Set.Icc (0:ℝ) K :=
    ⟨Mark.nonnegative (h.origin _ (v (ξ n)).allowed) _,h₀ n⟩
  obtain ⟨c,hc,γ,hγ,hh⟩ := isCompact_Icc.tendsto_subseq hc
  let ρ := ξ ∘ γ
  have hr : StrictMono ρ := hξ.comp hγ
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have ha' (n) : (u n).Trusted := ha (ρ n)
  refine ⟨ρ,hr,c,hc,?_⟩
  obtain ⟨p,hp,ht⟩ := h.points
  exact Mark.from_zeroMode d.profiles d.moving (fun n => h.origin _ (u n).allowed) hu
    p.top hp p.rate p.strength (ht u hu ha')
    (restrictTiming t hr) hh

end SurveyRange
end Critical.Shield.Method

