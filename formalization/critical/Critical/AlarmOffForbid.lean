import Critical.AlarmOffTimed

/-! A sequence violating the conditional estimate has a subsequence
of a single type, with both its mesh phase and clock margin convergent.
Its insertion index necessarily diverges. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmOffForbidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


theorem PeelControl.off_forbid (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∃ T : ℝ,
      ∀ (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) (A : Set (Space Ω)),
      T ≤ v.p.i.length → ObservedRecord W φ q m L B J rates v.p v.j →
        ¬ OffBall.Trial W φ v A κ κ H := by
  obtain ⟨_,u⟩ := h.prefix
  have hmean := u.mean d (u.mixedMode hb d hk' (h.mixed hb d) (fun _ => h.retained_anchors hb d))
  by_contra! hfail
  let κ (n : ℕ) := 1/(n+1:ℝ)
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v A hv ha hd using fun n : ℕ => hfail (κ n) (by unfold κ; positivity) n
  have hlen : Tendsto (length v) atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  have ho n := (ha n).1.origin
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
    exact u.off_timed (v := v ∘ ρ ∘ t) (E := A ∘ ρ ∘ t) hl hb d hmean
      (fun _ => h.retained_anchors hb d) hH hc hT hh hk hK (hlen.comp hr)
      (hm.comp ht.tendsto_atTop) hp (fun n => ha (ρ (t n))) (hκ.comp hr)
      (fun n => hd (ρ (t n))) (restrictTiming htim ht) hi
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop hx
    exact he t ht (.inl hi)
  obtain ⟨t,ht,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
  exact he t ht (.inr hi)

end Critical.Shield.Method

