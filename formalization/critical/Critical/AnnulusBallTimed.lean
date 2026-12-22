import Critical.AnnulusBallSettled

/-! High-price off-ball tests on stopped records. The phase
and the marked zero mode may be selected before the probes. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallTimedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


theorem PrefixControl.shield_timed (h : PrefixControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hmean : PrefixMean W φ q m L B J K rates)
    (hanchor : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
      Tendsto (length v) atTop atTop → (∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) →
      ∀ step : ∀ n, (v n).Retained, Anchors W φ (L+1) B step)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hv : Tendsto (length v) atTop atTop) (hm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (hκ : Tendsto κ atTop (𝓝 0)) (he : ∀ n, OffBall.ShieldTrial W φ (v n) (E n) (κ n) (κ n) H)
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
    hi'.shield_impossible hw hκw (fun n => he (ρ n)) r hH hc d hT hh hk hK
  rcases hi with hi|hi
  · have h₃ (n) : (w n).site.microscopic := hi (ρ n)
    obtain ⟨b⟩ := Mark.raw_marks hd hl hb ho hw hmv hz hu e.rate e.strength
      h₅ (ticket H) hα h₁ h₂ (by positivity) h₆ h₃ t' hlim hu'.1 hu'.2
    let s := Flux.early t' a hα le_rfl
    refine raw_settled_shield hH hw r ho hκw hs s ?_ b
    exact Scan.raw_changes hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H)
      h₃ t' a hα h₁ le_rfl h₄ (Boot.initial_ticket hd hl hb ho hw hmv h₃ t' s h₁
        hc r (by positivity) h₆)
  have h₃ (n) : ¬ (w n).site.microscopic := hi (ρ n)
  let step n := Classical.choice (Visit.after_start (v := w n) (ho n).regular (h₃ n))
  obtain ⟨b⟩ := Mark.cut_marks hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H)
    hα h₁ h₂ step t' hlim hu'.1 hu'.2
  refine later_settled_shield hH hw r ho hκw hs hmv hmw hp step (hanchor w hw h₀ step)
    (Flux.late t' a hα le_rfl hw) ?_ b
  exact Scan.cut_changes hd hl hb ho hw hmv hz hu e.rate e.strength h₅ (ticket H) step t' a
    hα h₁ le_rfl h₄

theorem PeelControl.shield_forbid (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∃ T : ℝ,
      ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) (A : Set (Space Ω)),
      T ≤ v.p.i.length → ObservedRecord W φ q m L B J rates v.p v.j →
        ¬ OffBall.ShieldTrial W φ v A κ κ H := by
  obtain ⟨_,u⟩ := h.prefix
  have hmean := u.mean d (u.mixedMode hb d hk' (h.mixed hb d) (fun _ => h.retained_anchors hb d))
  by_contra! hfail
  let κ (n : ℕ) := 1/(n+1:ℝ)
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v A hv ha hd using fun n : ℕ => hfail (κ n) (by unfold κ; positivity) n
  have hlen : Tendsto (length v) atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have ho n := (ha n).1.origin
  have hj := shield_deep ho hκ (fun n => (hd n).2.1)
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
    exact u.shield_timed (v := v ∘ ρ ∘ t) (E := A ∘ ρ ∘ t) hl hb d hmean
      (fun _ => h.retained_anchors hb d) hH hc hT hh hk hK (hlen.comp hr)
      (hm.comp ht.tendsto_atTop) hp (fun n => ha (ρ (t n))) (hκ.comp hr)
      (fun n => hd (ρ (t n))) (restrictTiming htim ht) hi
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop hx
    exact he t ht (.inl hi)
  obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
  exact he t ht (.inr hi)

end Critical.Shield.Method


