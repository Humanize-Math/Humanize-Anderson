import Critical.AlarmTestingPaths
import Critical.ContactObservations

/-! Stopped version of the testing induction. Both the phase and the
mean of the marked zero mode may be selected before the probes are
fixed, without any condition on visits after the stopping step. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {active : Course (Space Ω) m → ℕ → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M J : ℝ}

structure PriorTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (active : Course (Space Ω) m → ℕ → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  bounded : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) → (∀ n, (v n).site.microscopic) →
    ∀ K : ℕ, (∀ n, (v n).j ≤ K) →
      Nonempty (Reference v) ∧ Nonempty (Direct.Start W φ L B v K)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) → (∀ n, (v n).site.microscopic) →
    Timing v → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Reference (v ∘ ρ)) ∧
      Nonempty (Marks (v ∘ ρ) M J) ∧ ∃ b : Schedule (v ∘ ρ),
        Changes (v ∘ ρ) M b.a b.pos (siteRaw W φ (v ∘ ρ) b.left b.right)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) → (∀ n, ¬ (v n).site.microscopic) →
    Timing v → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Reference (v ∘ ρ)) ∧
      Nonempty (Marks (v ∘ ρ) M J) ∧ ∃ step : ∀ n, ((v ∘ ρ) n).Retained,
        Anchors (b := v ∘ ρ) W φ L B step ∧ ∃ b : Schedule (v ∘ ρ),
          Changes (v ∘ ρ) M b.a b.pos (b.cutReading step)

theorem PriorTests.induction (a : PriorTests W φ m L B scope active J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∀ v : ℕ → Visit (law P : Measure (Space Ω)) scope, Tendsto (length v) atTop atTop →
      (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Priced (v ∘ ρ) := by
  obtain ⟨k⟩ := a.family
  intro v hl hprev ha
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (a.origin _ (v n).allowed).regular.margin _ (v n).inside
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
      obtain ⟨l,hl',⟨r⟩,⟨hmarks⟩,s,hc⟩ := a.initial u M hu hz hp hs (fun n => ha (ρ (t n))) hh τ
      let w := u ∘ l
      have hw : Tendsto (length w) atTop atTop := hu.comp hl'.tendsto_atTop
      have hmw : Tendsto (margin w) atTop (𝓝 M) := hz.comp hl'.tendsto_atTop
      have hsw (n) : (w n).Trusted := hs (l n)
      have hhw (n) : (w n).site.microscopic := hh (l n)
      let f := s.left
      let g := s.right
      have hv := limit_strength (v := observations w) hw (fun n => (w n).inside)
        (fun n => ((w n).p.r.pos 0).trans_eq (w n).p.r.start) (.of_forall hhw) hmw hp r.G r.near r.clock
      have hr (n) := a.origin _ (w n).allowed
      obtain ⟨b,he⟩ := s.purchased hr hw r.matrices hc hmarks
      let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (w n).p.i) hw hmw hp hv
        f g (fun n => (w n).radius_pos) (Visit.period hw (fun n => (hr n).high)) b.bad b.negligible
      obtain ⟨c,hc⟩ := (he.identified hT hw r.matrices).equations k r.matrices hw hmw hsw
      let d' := d.translate (siteRaw W φ w f g) (raw_shifted W φ w f g) c.bad c.negligible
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
        (fun n => hs (s' n)) (fun n => ha (ρ (t (s' n)))) (fun n => hh (s' n)) K hb'
      exact ⟨ρ ∘ t ∘ s',hρ.comp (ht.comp hs'),b.priced k r h₁ h₂ hp
        (fun n => hs (s' n)) (fun n => hh (s' n)) hT hH hj hJ⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hr (n) := a.origin _ (u n).allowed
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    let τ : Timing u :=
      ⟨γ,hγ',htγ.comp ht.tendsto_atTop,steps_of_later (v := u) hr hu hh⟩
    obtain ⟨l,hl',⟨r⟩,⟨hmarks⟩,step,hr',s,hc⟩ := a.later u M hu hz hp hs
      (fun n => ha (ρ (t n))) hh τ
    let w := u ∘ l
    have hw : Tendsto (length w) atTop atTop := hu.comp hl'.tendsto_atTop
    have hmw : Tendsto (margin w) atTop (𝓝 M) := hz.comp hl'.tendsto_atTop
    have hsw (n) : (w n).Trusted := hs (l n)
    have hrw (n) := a.origin _ (w n).allowed
    obtain ⟨e,he⟩ := s.signs_paid hrw hw r.matrices step hc hmarks
    obtain ⟨c,hc⟩ := (he.identified hT hw r.matrices).equations k r.matrices hw hmw hsw
    have ha : MassData step := hr'.mass hrw hw r.near (by intro n; rw [r.symbol]; rfl) r.clock
    let d := e.statistics_mass hrw k.moving hw hmw hp ha
    let d' := d.translate e.siteX (e.shifted hrw k.moving) c.bad c.negligible
    exact ⟨ρ ∘ t ∘ l,hρ.comp (ht.comp hl'),Equations.estimate (b := w) d' hc
      (fun n z => (hrw n).reflects _ z ((w n).p.r.pos _)) hT hH hj hJ⟩

theorem PriorTests.uniform (a : PriorTests W φ m L B scope active J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ p : Course (Space Ω) m, scope p → T ≤ p.i.length →
      ∀ k ≤ p.r.k, (∀ j < k, (∀ i < j, p.trusted (law P : Measure (Space Ω)) i) → active p j) →
        ∀ j < k, p.trusted (law P : Measure (Space Ω)) j := by
  have ha : ∃ T : ℝ, ∀ w : Visit (law P : Measure (Space Ω)) scope, w.Trusted → active w.p w.j →
      T ≤ w.p.i.length → (law P : Measure (Space Ω)).real w.site.relaxed ≤
        deviation w.p.i w.p.x w.p.τ (w.p.r.t (w.j+1)) := by
    by_contra! hfail
    choose w hw hk ht he using fun n : ℕ => hfail n
    have hl := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨ρ,_,hd⟩ := a.induction hT hH hj hJ w hl hw hk
    obtain ⟨n,hn⟩ := hd.exists
    exact not_le_of_gt (he (ρ n)) hn
  obtain ⟨T,ht⟩ := ha
  refine ⟨T,?_⟩
  intro p hp hL k hk he j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u
    exact ht ⟨p,hp,j,hj.trans_le hk,u,fun i hi => (ih i hi (hi.trans hj)).safe⟩
      (fun i hi => ih i hi (hi.trans hj)) (he j hj (fun i hi => ih i hi (hi.trans hj))) hL

end Critical.Shield.Alarm


