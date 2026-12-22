import Critical.AlarmWideTests

/-! Simultaneous off-ball and unconditional tests on a physical
trajectory. The only probabilistic inputs to the induction concern
the low orders and one local heat window. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideBoundsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

variable {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
namespace SurveyRange

private theorem timed (h : SurveyRange W φ m L B J scope rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hK' : 1 < (β/6)^(1/4:ℝ)*K)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hv : Tendsto (length v) atTop atTop) (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (ha : ∀ n, (v n).Trusted)
    (hκ : Tendsto κ atTop (𝓝 0)) (he : ∀ n, OffBall.Trial W φ (v n) (E n) (κ n) (κ n) H)
    (t : Timing v)
    (hi : (∀ n, (v n).site.microscopic) ∨ (∀ n, ¬ (v n).site.microscopic)) : False := by
  obtain ⟨a⟩ := exists_rareWeightedProbeFamily
  have hd := d.profiles
  have hmv := d.moving
  obtain ⟨p,hu,hp'⟩ := h.points
  have hz := p.top
  have hα : (0:ℝ) < 1/4 := by norm_num
  have h₁ : (1:ℝ)/8 ≤ 1/4 := by norm_num
  have h₂ : (1:ℝ)/4 ≤ 1 := by norm_num
  obtain ⟨ρ,hr,u,hu',hlim⟩ := h.mean hb d hK' hv ha t
  let w := v ∘ ρ
  let t' := restrictTiming t hr
  have hw : Tendsto (length w) atTop atTop := hv.comp hr.tendsto_atTop
  have hmw : Tendsto (margin w) atTop (𝓝 M) := hm.comp hr.tendsto_atTop
  have hκw := hκ.comp hr.tendsto_atTop
  have h₀ (n) : (w n).Trusted := ha (ρ n)
  have ho n := h.origin _ (w n).allowed
  obtain ⟨r⟩ := WideRecord.reference hw (fun n => h.record _ (w n).allowed)
  have h₄ := h.vanishing hw h₀ hmv a hα h₁
  have h₅ := hp' w hw h₀
  have h₆ := WideRecord.size hw (fun n => h.record _ (w n).allowed)
  have hs n := (he (ρ n)).2.1
  suffices hi' : Settled ho (E ∘ ρ) H K from
    hi'.impossible hw hκw (fun n => he (ρ n)) r hH hc d hT hh hk hK
  rcases hi with hi|hi
  · have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    obtain ⟨b⟩ := Mark.raw_marks hd hl hb ho hw hmv hz hu p.rate p.strength
      h₅ (ticket H) hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    let s := Flux.early t' a hα le_rfl
    refine raw_settled hH hw r ho hκw hs s ?_ b
    exact Scan.raw_changes hd hl hb ho hw hmv hz hu p.rate p.strength h₅ (ticket H)
      h₃ t' a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho hw hmv h₃ t' s h₁
        hc r (by positivity) h₆)
  have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
  let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
  obtain ⟨b⟩ := Mark.cut_marks hd hl hb ho hw hmv hz hu p.rate p.strength h₅ (ticket H)
    hα h₁ h₂ step t' hlim hu'.1 hu'.2
  refine later_settled hH hw r ho hκw hs hmv hmw hp step (h.anchors hb d hw h₀ step)
    (Flux.late t' a hα le_rfl hw) ?_ b
  exact Scan.cut_changes hd hl hb ho hw hmv hz hu p.rate p.strength h₅ (ticket H) step t' a
    hα h₁ le_rfl h₄

theorem bounds (h : SurveyRange W φ m L B J scope rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hK' : 1 < (β/6)^(1/4:ℝ)*K) :
    SurveyBounds W φ m (L+1) B scope H := by
  refine ⟨h.origin,⟨d⟩,?_,?_⟩
  · obtain ⟨T,ht⟩ := (h.tests hl hb d hK').uniform hT hh hk hK
    exact ⟨T,fun a ha hn => ht _ ha hn _ le_rfl (fun _ _ hp => hp)⟩
  by_contra! hfail
  let κ (n : ℕ) := 1/(n+1:ℝ)
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v A hv hd using fun n : ℕ => hfail (κ n) (by unfold κ; positivity) n
  have hlen : Tendsto (length v) atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have ho n := h.origin _ (v n).allowed
  have hj := shrink_deep ho hκ (fun n => (hd n).2.1)
  have hm (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (ho n).regular.margin _ (v n).inside
  obtain ⟨γ,hγ,σ,hσ,hγt⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  obtain ⟨M,hM,ξ,hξ,hm⟩ := isCompact_Icc.tendsto_subseq (fun n => hm (σ n))
  let ρ := σ ∘ ξ
  have hρ := hσ.comp hξ
  have hγ' : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr
    (add_pos zero_lt_one q.setup.ratio)) hγ.1
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  have htim : Timing (v ∘ ρ) :=
    ⟨γ,hγ',hγt.comp hξ.tendsto_atTop,hj.comp hρ.tendsto_atTop⟩
  have he (t : ℕ → ℕ) (ht : StrictMono t)
      (hi : (∀ n, (v (ρ (t n))).site.microscopic) ∨ (∀ n, ¬ (v (ρ (t n))).site.microscopic)) :
      False := by
    have hr := (hρ.comp ht).tendsto_atTop
    exact h.timed (v := v ∘ ρ ∘ t) (E := A ∘ ρ ∘ t) hl hb d hK' hH hc hT hh hk hK (hlen.comp hr)
      (hm.comp ht.tendsto_atTop) hp (fun n => (hd (ρ (t n))).1) (hκ.comp hr)
      (fun n => hd (ρ (t n))) (restrictTiming htim ht) hi
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop hx
    exact he t ht (.inl hi)
  obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
  exact he t ht (.inr hi)

end SurveyRange
end Critical.Shield.Method

