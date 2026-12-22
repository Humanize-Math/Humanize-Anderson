import PaperAlignment.ShapeMasksRaw

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Readout ProbabilityTheory
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology
local instance maskVaryInduction : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {active : UnitTorusMollifier → Course (Space Ω) m → ℕ → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M J : ℝ}


open Method.PointCut.Look (OnSegment)


open TwoLoop.Return.FinitePart (segment)

theorem VaryTests.induction (a : VaryTests W φ ψ m L B scope active J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∀ v : ℕ → Visit (law P : Measure (Space Ω)) scope, Tendsto (length v) atTop atTop →
      (∀ n, (v n).Trusted) → ∀ {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ →
      (∀ n, active (χ n) (v n).p (v n).j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Priced (v ∘ ρ) := by
  obtain ⟨k⟩ := a.family
  intro v hl hprev χ hχ ha
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (a.origin _ _ _ (ha n)).regular.margin _ (v n).inside
  obtain ⟨γ,hγ,σ,hσ,hγt⟩ := isCompact_Icc.tendsto_subseq (fun n => (v n).phase_mem)
  obtain ⟨M,hM,ξ,hξ,hm⟩ := isCompact_Icc.tendsto_subseq (fun n => hb (σ n))
  let ρ := σ ∘ ξ
  have hρ := hσ.comp hξ
  have hγ' : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr
    (add_pos zero_lt_one q.setup.ratio)) hγ.1
  have htγ := hγt.comp hξ.tendsto_atTop
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop hx
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    by_cases hinf : Tendsto (fun n => (u n).j) atTop atTop
    · let τ : Timing u := ⟨γ,hγ',htγ.comp ht.tendsto_atTop,hinf⟩
      obtain ⟨l,hl',⟨r⟩,⟨hmarks⟩,s,hc⟩ := a.initial u M hu hz hp hs (hχ.sub (ρ ∘ t)) (fun n => ha (ρ (t n))) hh τ
      let w := u ∘ l
      have hw : Tendsto (length w) atTop atTop := hu.comp hl'.tendsto_atTop
      have hmw : Tendsto (margin w) atTop (𝓝 M) := hz.comp hl'.tendsto_atTop
      have hsw (n) : (w n).Trusted := hs (l n)
      have hhw (n) : (w n).site.microscopic := hh (l n)
      let f := s.left
      let g := s.right
      have hv := limit_strength (v := observations w) hw (fun n => (w n).inside)
        (fun n => ((w n).p.r.pos 0).trans_eq (w n).p.r.start) (.of_forall hhw) hmw hp r.G r.near r.clock
      have hr (n) := a.origin _ _ _ (ha (ρ (t (l n))))
      obtain ⟨b,he⟩ := s.vary_purchased (χ := χ ∘ ρ ∘ t ∘ l) hr hw r.matrices hc hmarks
      let d := vary_rawHeatProjections (χ ∘ ρ ∘ t ∘ l) (Seed.copy W 0) (fun n => (w n).p.i) hw hmw hp hv
        f g (fun n => (w n).radius_pos) (Visit.period hw (fun n => (hr n).high)) b.bad b.negligible
      obtain ⟨c,hc⟩ := (he.identified hT hw r.matrices).equations (hχ.sub (ρ ∘ t ∘ l)) k r.matrices hw hmw hsw
      let d' := d.translate (fun n => siteRaw W (χ (ρ (t (l n)))) w f g n)
        (fun n => raw_shifted W (χ (ρ (t (l n)))) w f g n) c.bad c.negligible
      exact ⟨ρ ∘ t ∘ l,hρ.comp (ht.comp hl'),Equations.estimate (b := w) d' hc
        (fun n z => (hr n).reflects _ z ((w n).p.r.pos _)) hT hH hj hJ⟩
    · have h : ∃ K : ℕ, ∃ᶠ n in atTop, (u n).j ≤ K := by
        by_contra h
        refine hinf (tendsto_atTop.mpr fun K => ?_)
        have ht := not_frequently.mp (show ¬ ∃ᶠ n in atTop, (u n).j ≤ K from
          fun hn => h ⟨K,hn⟩)
        exact ht.mono fun _ hs => (lt_of_not_ge hs).le
      obtain ⟨K,hK⟩ := h
      obtain ⟨s',hs',hb'⟩ := extraction_of_frequently_atTop hK
      have h₁ : Tendsto (length (u ∘ s')) atTop atTop := hu.comp hs'.tendsto_atTop
      have h₂ : Tendsto (margin (u ∘ s')) atTop (𝓝 M) := hz.comp hs'.tendsto_atTop
      obtain ⟨⟨r⟩,⟨b⟩⟩ := a.bounded (u ∘ s') M h₁ h₂ hp
        (fun n => hs (s' n)) (hχ.sub (ρ ∘ t ∘ s')) (fun n => ha (ρ (t (s' n)))) (fun n => hh (s' n)) K hb'
      exact ⟨ρ ∘ t ∘ s',hρ.comp (ht.comp hs'),b.priced (hχ.sub (ρ ∘ t ∘ s')) k r h₁ h₂ hp
        (fun n => hs (s' n)) (fun n => hh (s' n)) hT hH hj hJ⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hr (n) := a.origin _ _ _ (ha (ρ (t n)))
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    let τ : Timing u :=
      ⟨γ,hγ',htγ.comp ht.tendsto_atTop,vary_steps_of_later (v := u) (χ := χ ∘ ρ ∘ t) hr hu hh⟩
    obtain ⟨l,hl',⟨r⟩,⟨hmarks⟩,step,hr',s,hc⟩ := a.later u M hu hz hp hs (hχ.sub (ρ ∘ t))
      (fun n => ha (ρ (t n))) hh τ
    let w := u ∘ l
    have hw : Tendsto (length w) atTop atTop := hu.comp hl'.tendsto_atTop
    have hmw : Tendsto (margin w) atTop (𝓝 M) := hz.comp hl'.tendsto_atTop
    have hsw (n) : (w n).Trusted := hs (l n)
    have hrw (n) := a.origin _ _ _ (ha (ρ (t (l n))))
    obtain ⟨e,he⟩ := s.vary_signs_paid (χ := χ ∘ ρ ∘ t ∘ l) hrw hw r.matrices step hc hmarks
    obtain ⟨c,hc⟩ := (he.identified hT hw r.matrices).equations (hχ.sub (ρ ∘ t ∘ l)) k r.matrices hw hmw hsw
    let d := e.vary_statistics_mass (hχ.sub (ρ ∘ t ∘ l)) hrw k.moving hw hmw hp hr'
    let d' := d.translate e.siteX (e.vary_shifted (χ := χ ∘ ρ ∘ t ∘ l) hrw k.moving) c.bad c.negligible
    exact ⟨ρ ∘ t ∘ l,hρ.comp (ht.comp hl'),Equations.estimate (b := w) d' hc
      (fun n z => (hrw n).reflects _ z ((w n).p.r.pos _)) hT hH hj hJ⟩

theorem VaryTests.uniform (a : VaryTests W φ ψ m L B scope active J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1), ∀ p : Course (Space Ω) m, scope p → T ≤ p.i.length →
      ∀ k ≤ p.r.k, (∀ j < k, (∀ i < j, p.trusted (law P : Measure (Space Ω)) i) → active (segment φ ψ t ht) p j) →
        ∀ j < k, p.trusted (law P : Measure (Space Ω)) j := by
  have ha : ∃ T : ℝ, ∀ t : Set.Icc (0:ℝ) 1, ∀ w : Visit (law P : Measure (Space Ω)) scope, w.Trusted → active (segment φ ψ t.val t.property) w.p w.j →
      T ≤ w.p.i.length → (law P : Measure (Space Ω)).real w.site.relaxed ≤
        deviation w.p.i w.p.x w.p.τ (w.p.r.t (w.j+1)) := by
    by_contra! hfail
    choose t w hw hk ht he using fun n : ℕ => hfail n
    let χ n := segment φ ψ (t n).val (t n).property
    have hχ : OnSegment χ φ ψ := fun n => ⟨_,(t n).property,rfl⟩
    have hl := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨ρ,_,hd⟩ := a.induction hT hH hj hJ w hl hw hχ hk
    obtain ⟨n,hn⟩ := hd.exists
    exact not_le_of_gt (he (ρ n)) hn
  obtain ⟨T,ht⟩ := ha
  refine ⟨T,?_⟩
  intro t hmem p hp hL k hk he j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u
    exact ht ⟨t,hmem⟩ ⟨p,hp,j,hj.trans_le hk,u,fun i hi => (ih i hi (hi.trans hj)).safe⟩
      (fun i hi => ih i hi (hi.trans hj)) (he j hj (fun i hi => ih i hi (hi.trans hj))) hL

end Critical.Shield.Alarm
