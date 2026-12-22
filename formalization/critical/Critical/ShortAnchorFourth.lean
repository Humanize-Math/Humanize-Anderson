import Critical.ShortAnchorPrefix

/-! The retained hierarchy supplies the fourth cumulant throughout
the interior of a sampled course. The retained stage is selected from
the last visit, so the estimate also covers the intervening insertions. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

private theorem seed_four (hB : 0 < B) (scope : Course (Space Ω) m → Prop) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → AdmissibleRecord W φ q m L B J b.p →
      ∀ r : b.Retained, r.SeedHeight 4 1 := by
  by_contra hf
  rw [eventually_atTop] at hf
  have bad (n : ℕ) : ∃ b : Visit (law P : Measure (Space Ω)) scope,
      (n:ℝ) ≤ b.p.i.length ∧ AdmissibleRecord W φ q m L B J b.p ∧
        ∃ r : b.Retained, ¬ r.SeedHeight 4 1 := by
    by_contra h'
    apply hf
    refine ⟨n,fun N hn b he h₀ r => ?_⟩
    subst N
    exact not_not.mp fun h'' => h' ⟨b,hn,h₀,r,h''⟩
  choose v hn ha step hs using bad
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨n,hh⟩ := (seed_height (by decide : 3 ≤ 4) hB hl ha).exists
  exact hs n (hh (step n))

theorem SurveyRange.retained_fourth (h : SurveyRange W φ m L B J scope rates e)
    {H : ℝ} (ht : SurveyBounds W φ m (L+1) B scope H) (hB : 0 < B) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ v : Visit (law P : Measure (Space Ω)) scope,
      v.p.i.length = N → AdmissibleRecord W φ q m L B J v.p →
      ∀ r : v.Retained, r.Upper 4 := by
  obtain ⟨K,hK,hs⟩ := Visit.Retained.Peel.estimates W φ m (L+1) B
    e.strength (min_le_right e.z 1) e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨T,ht'⟩ := ht.trust
  filter_upwards [h.estimates K hK,hs,eventually_ge_atTop T,
    seed_four (W := W) (φ := φ) (L := L) (J := J) hB scope,
    Visit.Retained.upper_eventually W φ m (L+1) B hm hz (half_pos e.rate)
      zero_le_one (by decide : 3 ≤ 4) le_rfl] with N he hw hT h₄ hu
  intro v hv ha r
  refine hu r ha.origin hv (hw r ha.origin hv ?_) (h₄ v hv ha r)
  intro j hj x hx z hz'
  have hj' := hj.trans r.prior
  have hy := scan_arc hj' (retained_arc r hj hx)
  have he' := (he v.p hv v.allowed j (hj'.trans_lt v.inside)
    (fun i hi => ht' v.p v.allowed (hT.trans_eq hv.symm) i
      (hi.trans (hj'.trans_lt v.inside))) x hy).2
  rw [PeelPoints,retained_field ha.origin r hj hx] at he'
  exact he' z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩

theorem SurveyRange.fourth (h : SurveyRange W φ m L B J scope rates e)
    {H : ℝ} (ht : SurveyBounds W φ m (L+1) B scope H) (hB : 0 < B) (hm : m.Profiles)
    {t : ℝ} (hd : β < t) :
    ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m, a.i.length = N → a.i.length = a.N →
      scope a → AdmissibleRecord W φ q m L B J a →
      ∀ k < a.r.k, a.r.t k ≤ Real.exp (-t*N)^2 → Real.exp (-t*N)^2 < a.r.t (k+1) →
        Force.cost 0 (-t*N) (Force.tensor (I := Fin 4) (supply P)
          (courseField a k (-t*N)) (-t*N)) ≤ N^(-(17/8:ℝ)) := by
  obtain ⟨T,ht'⟩ := ht.trust
  filter_upwards [h.retained_fourth ht hB hm,eventually_ge_atTop T,
    ShortPrefix.deep hd,eventually_ge_atTop 1] with N he hT hcut hN
  intro a ha heq hs hv k hk hl hu
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) scope := ⟨a,hs,a.r.k-1,hi,
    (a.r.tiles _).label 0,fun j hj => (ht' a hs (hT.trans_eq ha.symm) j (hj.trans hi)).safe⟩
  have hv' : Real.exp (-t*N)^2 ≤ v.cut := by
    change _ ≤ (a.i.length^(-20:ℝ) * Real.sqrt (a.r.t (a.r.k-1+1)))^2
    rw [show a.r.k-1+1 = a.r.k by omega,a.r.stop,← heq,ha]
    exact hcut
  obtain ⟨r⟩ := v.retain hv.origin.regular (((a.r.first _ hk.le).trans hl).trans hv')
  obtain ⟨hr,hx⟩ := ShortPrefix.contains r hk (Real.exp_pos _) hl hu hv'
  rw [Real.log_exp] at hx
  have hd := he v ha hv r _ hr _ hx
  rw [← retained_field hv.origin r hr hx] at hd
  refine hd.trans ?_
  change Force.budget a.i.length * Force.small a.i.length^19 ≤ _
  rw [ha]
  exact ShortPrefix.price_fourth hN

end Critical.Shield.Method
