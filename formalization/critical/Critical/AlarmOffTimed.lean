import Critical.AlarmOffSettled

/-! High-price off-ball tests on stopped records. The phase
and the marked zero mode may be selected before the probes. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmOffTimedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


theorem PrefixControl.off_timed (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hmean : PrefixMean W φ q m L B J K rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hv : Tendsto (length v) atTop atTop) (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (hκ : Tendsto κ atTop (𝓝 0)) (he : ∀ n, OffBall.Trial W φ (v n) (E n) (κ n) (κ n) H)
    (t : Timing v)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) : False := by
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hd := d.profiles
  have hmv := d.moving
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  have hu : min e.z 1 ≤ 1 := min_le_right _ _
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  obtain ⟨ρ,hr,u,hu',hlim⟩ := hmean v hv ha t
  let w := v ∘ ρ
  let t' := restrictTiming t hr
  have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
  have hmw : Tendsto (margin w) atTop (𝓝 M) := hm.comp hr.tendsto_atTop
  have hκw := hκ.comp hr.tendsto_atTop
  have h₀ (n) : ObservedRecord W φ q m L B J rates (w n).p (w n).j := ha (ρ n)
  have ho n := (h₀ n).1.origin
  obtain ⟨r⟩ := AdmissibleRecord.reference hw (fun n => (h₀ n).1)
  have h₄ := h.vanishing hw h₀ hmv a hα h₁
  have h₅ := h.capped hw h₀
  have h₆ := Boot.size_record hw (fun n => (h₀ n).1)
  have hs n := (he (ρ n)).2.1
  suffices hi' : Settled ho (E ∘ ρ) H K from
    hi'.impossible hw hκw (fun n => he (ρ n)) r hH hc d hT hh hk hK
  rcases hi with hi|hi
  · have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    obtain ⟨b⟩ := Mark.raw_marks hd hl hb ho hw hmv hz hu e.rate e.strength
      h₅ (ticket H) hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    let s := Flux.early t' a hα le_rfl
    refine raw_settled hH hw r ho hκw hs s ?_ b
    exact Scan.raw_changes hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H)
      h₃ t' a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho hw hmv h₃ t' s h₁
        hc r (by positivity) h₆)
  have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
  let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
  obtain ⟨b⟩ := Mark.cut_marks hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H)
    hα h₁ h₂ step t' hlim hu'.1 hu'.2
  refine later_settled hH hw r ho hκw hs hmv hmw hp step (hanchor w hw h₀ step)
    (Flux.late t' a hα le_rfl hw) ?_ b
  exact Scan.cut_changes hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H) step t' a
    hα h₁ le_rfl h₄

end Critical.Shield.Method

