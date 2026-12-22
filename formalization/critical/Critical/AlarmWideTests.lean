import Critical.AlarmWideMean

/-! Any fixed physical range with verified local estimates admits
the stopped alarm induction, even when the mesh is shorter than
the logarithmic cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

namespace SurveyRange

theorem tests (h : SurveyRange W φ m L B J scope rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK' : 1 < (β/6)^(1/4:ℝ)*K) :
    PriorTests W φ m (L+1) B scope (fun a j => priorSafe a P j) K := by
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hp := d.profiles
  have hmv := d.moving
  obtain ⟨p,hu,hp'⟩ := h.points
  have hz := p.top
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  refine ⟨h.origin,⟨d⟩,?_,?_,?_⟩
  · intro v M hv _ _ _ _ _ k hj
    exact ⟨WideRecord.reference hv (fun n => h.record _ (v n).allowed),
      WideRecord.direct hv (fun n => h.record _ (v n).allowed) hj⟩
  · intro v M hv hm _ ha _ hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := h.mean hb d hK' hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have hmw : Tendsto (margin w) atTop (𝓝 M) := hm.comp hr.tendsto_atTop
    have h₀ (n) : (w n).Trusted := ha (ρ n)
    have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing hw h₀ hmv a hα h₁
    have h₅ := hp' w hw h₀
    have h₆ := WideRecord.size hw (fun n => h.record _ (w n).allowed)
    refine ⟨ρ,hr,WideRecord.reference hw (fun n => h.record _ (w n).allowed),?_,
      Flux.early t' a hα le_rfl,?_⟩
    · exact Mark.raw_marks hp hl hb (fun n => h.origin _ (w n).allowed) hw hmv hz hu p.rate p.strength
        h₅ M hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    exact Boot.raw_changes hp hl hb (fun n => h.origin _ (w n).allowed) hw hmv hz hu p.rate
      p.strength h₅ M h₃ t' a hα h₁ le_rfl h₄ (Faults.ceiling
        (fun n => (h.origin _ (w n).allowed).regular) hmw) (by positivity) h₆
  · intro v M hv _ _ ha _ hi t
    obtain ⟨ρ,hr,u,hu',hlim⟩ := h.mean hb d hK' hv ha t
    let w := v ∘ ρ
    let t' := restrictTiming t hr
    have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : (w n).Trusted := ha (ρ n)
    have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
    have h₄ := h.vanishing hw h₀ hmv a hα h₁
    have h₅ := hp' w hw h₀
    have ho (n) := h.origin _ (w n).allowed
    let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
    refine ⟨ρ,hr,WideRecord.reference hw (fun n => h.record _ (w n).allowed),?_,step,h.anchors hb d hw h₀ step,
      Flux.late t' a hα le_rfl hw,?_⟩
    · exact Mark.cut_marks hp hl hb ho hw hmv hz hu p.rate p.strength h₅ M hα h₁ h₂
        step t' hlim hu'.1 hu'.2
    exact Scan.cut_changes hp hl hb ho hw hmv hz hu p.rate p.strength h₅ M step t' a
      hα h₁ le_rfl h₄

end SurveyRange
end Critical.Shield.Method

