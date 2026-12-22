import Critical.ScoreControlPoint
import Critical.ScoreVisits

/-! One bounded zero-mode reading is enough in each recurrent
family. No common limit of the probe lists is required here. -/
noncomputable section
namespace Critical.Shield.Method.SelectionBounds
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open Alarm.Mass.Force Set Scan
variable {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
private theorem retained_anchors (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) : Anchors W φ (L+1) B step := by
  obtain ⟨e',h'⟩ := h.prefix
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B pr mv
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := (ha n).1
  obtain ⟨r⟩ := AdmissibleRecord.reference hl he
  refine BareSources.anchors ?_ pr mv hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [OffBall.Source.Boot.size_record hl he,hl.eventually hh,h.retained hl ha K hK,
    h'.lower hl ha,seed_height (le_refl 3) hb hl he,seed_height (show 3 ≤ 4 by decide) hb hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  refine ⟨⟨c,hc,hu⟩,hh (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)⟩
  intro j hj x hx z hz
  exact hp _ j hj x hx z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩


theorem zero_mode (h : PrefixControl W φ q m L B J rates e)
    {e' : TailRange} (hh' : PeelControl W φ q m L B J rates e')
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    {K : ℝ} (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
    let u := v ∘ ρ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : ObservedRecord W φ q m L B J rates (u n).p (u n).j := ha (ρ n)
    have ho (n) := (h₀ n).1.origin
    have hd := Mark.reduce_cost pr ho hu (lt_min e.top zero_lt_one)
      (min_le_right _ _) e.rate e.strength (h.capped hu h₀) b hs
    have he := Mark.endpoint_bound ho pr mv hu (by positivity) hb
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

  have hp := h.capped hu h₀
  have hc := retained_anchors hh' hb pr mv hu h₀ step
  have ht := Mark.mixed_third (step := step) pr mv e.strength
    (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate ho hu hp hb
    (by positivity) (Boot.size_record hu (fun n => (h₀ n).1))
  have hs := ht.smooth hc r ho hu pr (lt_min e.top zero_lt_one) (min_le_right _ _)
    e.rate e.strength hp
  exact hh ρ hr (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit hc r ho hu (hs.anchors pr mv hu r hc ho))

end Critical.Shield.Method.SelectionBounds
