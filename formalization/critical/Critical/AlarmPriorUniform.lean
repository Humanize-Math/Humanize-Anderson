import Critical.AlarmPriorRecords
import Critical.ContactSurveyVanishing

/-! The projection data and the marked tests before stopping are
constructed jointly. In the retained case only the cumulants up to
the cut are called for. -/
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



theorem PrefixControl.priorTests (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hmean : PrefixMean W φ q m L B J K rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step) :
    PriorTests W φ m (L+1) B (CourseRange W φ m L B) (ObservedRecord W φ q m L B J rates) K := by
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hp := d.profiles
  have hmv := d.moving
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  have hu : min e.z 1 ≤ 1 := min_le_right _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  refine ⟨fun _ h => h,⟨d⟩,?_,?_,?_⟩
  · intro v M hv _ _ _ ha _ k hj
    exact ⟨AdmissibleRecord.reference hv (fun n => (ha n).1),
      AdmissibleRecord.direct hv (fun n => (ha n).1) hj⟩
  · intro v M hv hm _ _ ha hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := hmean v hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have hmw : Tendsto (margin w) atTop (𝓝 M) := hm.comp hr.tendsto_atTop
    have h₀ (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
    have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing hw h₀ hmv a hα h₁
    have h₅ := h.capped hw h₀
    have h₆ := Boot.size_record hw (fun n => (h₀ n).1)
    refine ⟨ρ,hr,AdmissibleRecord.reference hw (fun n => (h₀ n).1),?_,
      Flux.early t' a hα le_rfl,?_⟩
    · exact Mark.raw_marks hp hl hb (fun n => (h₀ n).1.origin) hw hmv hz hu e.rate e.strength
        h₅ M hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    exact Boot.record_changes hp hl hb (fun n => (h₀ n).1) hw hmv hz hu e.rate e.strength h₅
      hmw h₃ t' a hα h₁ le_rfl h₄
  · intro v M hv _ _ _ ha hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := hmean v hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
    have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing hw h₀ hmv a hα h₁
    have h₅ := h.capped hw h₀
    have ho (n) := (h₀ n).1.origin
    let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
    refine ⟨ρ,hr,AdmissibleRecord.reference hw (fun n => (h₀ n).1),?_,step,hanchor w hw h₀ step,
      Flux.late t' a hα le_rfl hw,?_⟩
    · exact Mark.cut_marks hp hl hb ho hw hmv hz hu e.rate e.strength h₅ M hα h₁ h₂
        step t' hlim hu'.1 hu'.2
    exact Scan.cut_changes hp hl hb ho hw hmv hz hu e.rate e.strength h₅ M step t' a
      hα h₁ le_rfl h₄

end Critical.Shield.Method

