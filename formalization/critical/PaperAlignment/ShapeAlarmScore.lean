import PaperAlignment.ShapeAlarmMode
import PaperAlignment.ShapeAlarmMixed

/-! A bounded zero-mode reading for every recurrent family on the full segment. -/
noncomputable section
namespace Critical.Shield.Method.SelectionBounds
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmScoreModeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {β B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open Alarm.Mass.Force Set Scan
variable {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

theorem vary_retained_anchors (h : SegmentPeelControl W φ ψ q m L B J κ rates e)
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hχ : OnSegment χ φ ψ) (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) : VaryAnchors W χ (L+1) B step := by
  obtain ⟨e',h'⟩ := h.prefix
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.segment_hierarchy W φ ψ m (L+1) B pr mv
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := (ha n).1
  obtain ⟨r⟩ := AdmissibleRecord.shape_reference hl he
  refine VaryBareSources.anchors ?_ hχ pr mv hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [OffBall.Source.Boot.vary_size_record hl he,hl.eventually hh,h.retained hχ hl ha K hK,
    h'.lower hχ hl ha,segment_seed_height (le_refl 3) hb hχ hl he,segment_seed_height (show 3 ≤ 4 by decide) hb hχ hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  obtain ⟨t₀,ht₀,heq⟩ := hχ n
  refine ⟨⟨c,hc,hu⟩,?_⟩
  rw [heq] at hc
  refine hh ht₀ (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)
  intro j hj x hx z hz
  exact hp _ j hj x hx z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem vary_zero_mode (h : SegmentPrefixControl W φ ψ q m L B J κ rates e)
    {e' : TailRange} (hh' : SegmentPeelControl W φ ψ q m L B J κ rates e')
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    {K : ℝ} (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hχ : OnSegment χ φ ψ) (hv : Tendsto (length v) atTop atTop)
    (ha : ∀ n, CappedRecord W q m L B J κ (χ n) (v n).p (v n).j) :
    ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
    let u := v ∘ ρ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : CappedRecord W q m L B J κ ((χ ∘ ρ) n) (u n).p (u n).j := ha (ρ n)
    have ho (n) := (h₀ n).1.origin
    have hd := Mark.vary_reduce_cost pr (hχ.sub ρ) ho hu (lt_min e.top zero_lt_one)
      (min_le_right _ _) e.rate e.strength (h.capped (hχ.sub ρ) hu h₀) b hs
    have he := Mark.vary_endpoint_bound (hχ.sub ρ) ho pr mv hu (by positivity) hb
      (Boot.vary_size_record hu (fun n => (h₀ n).1)) hK hd
    exact hr.tendsto_atTop.frequently he.frequently
  by_cases hm : ∃ᶠ n in atTop, (v n).site.microscopic
  · obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop hm
    apply hh ρ hr (fun n => Scan.Base.micro (hi n))
    simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
    exact tendsto_const_nhds
  obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have h₀ (n) : CappedRecord W q m L B J κ ((χ ∘ ρ) n) (u n).p (u n).j := ha (ρ n)
  have ho (n) := (h₀ n).1.origin
  let step n := Classical.choice (Visit.after_start (v := u n) (ho n).regular (hi n))
  obtain ⟨r⟩ := AdmissibleRecord.shape_reference hu (fun n => (h₀ n).1)

  have hp := h.capped (hχ.sub ρ) hu h₀
  have hc := vary_retained_anchors hh' hb pr mv (hχ.sub ρ) hu h₀ step
  have ht := Mark.vary_mixed_third (step := step) pr mv e.strength
    (lt_min e.top zero_lt_one) (min_le_right _ _) e.rate (hχ.sub ρ) ho hu hp hb
    (by positivity) (Boot.vary_size_record hu (fun n => (h₀ n).1))
  have hs := ht.vary_smooth (hχ.sub ρ) hc r ho hu pr (lt_min e.top zero_lt_one) (min_le_right _ _)
    e.rate e.strength hp
  exact hh ρ hr (fun n => Scan.Base.grain (step n))
    (Mark.vary_prefix_limit (hχ.sub ρ) hc r ho hu (hs.vary_anchors pr mv hu r (hχ.sub ρ) hc ho))

end Critical.Shield.Method.SelectionBounds
end
