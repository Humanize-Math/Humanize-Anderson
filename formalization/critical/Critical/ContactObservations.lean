import Critical.AlarmCloudPaths

/-! Induction up to an arbitrary stopping index. The test at the
stopping index, and all later tests, can be absent. -/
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

structure PriorObservations (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (active : Course (Space Ω) m → ℕ → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      Observed (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, Observed (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem PriorObservations.induction (a : PriorObservations W φ m L B scope active J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∀ v : ℕ → Visit (law P : Measure (Space Ω)) scope, Tendsto (length v) atTop atTop →
      (∀ n, (v n).Trusted) → (∀ n, active (v n).p (v n).j) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Priced (v ∘ ρ) := by
  obtain ⟨k⟩ := a.family
  intro v hl hprev ha
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (a.origin _ (v n).allowed).regular.margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,hm⟩ := isCompact_Icc.tendsto_subseq hb
  have hp : 0 < M := lt_of_lt_of_le (div_pos q.setup.beta (by norm_num)) hM.1
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop hx
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    obtain ⟨⟨r⟩,f,g,b,he⟩ := a.initial u M hu hz hp hs (fun n => ha (ρ (t n))) hh
    have hv := limit_strength (v := observations u) hu (fun n => (u n).inside)
      (fun n => ((u n).p.r.pos 0).trans_eq (u n).p.r.start) (.of_forall hh) hz hp r.G r.near r.clock
    have hr (n) := a.origin _ (u n).allowed
    let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (u n).p.i) hu hz hp hv
      f g (fun n => (u n).radius_pos) (Visit.period hu (fun n => (hr n).high)) b.bad b.negligible
    obtain ⟨c,hc⟩ := ((he.matched hu r.matrices).identified hT r.matrices).equations k r.matrices hu hz hs
    let d' := d.translate (siteRaw W φ u f g) (raw_shifted W φ u f g) c.bad c.negligible
    exact ⟨ρ ∘ t,hρ.comp ht,Equations.estimate (b := u) d' hc
      (fun n z => (hr n).reflects _ z ((u n).p.r.pos _)) hT hH hj hJ⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hr (n) := a.origin _ (u n).allowed
    let step n := Classical.choice (Visit.after_start (v := u n) (hr n).regular (hh n))
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    obtain ⟨⟨⟨r⟩,hr'⟩,e,he⟩ := a.later u M hu hz hp hs (fun n => ha (ρ (t n))) hh step
    obtain ⟨c,hc⟩ := ((he.matched hu r.matrices).identified hT r.matrices).equations k r.matrices hu hz hs
    have hg : MassData step := hr'.mass hr hu r.near (by intro n; rw [r.symbol]; rfl) r.clock
    let d := e.statistics_mass hr k.moving hu hz hp hg
    let d' := d.translate e.siteX (e.shifted hr k.moving) c.bad c.negligible
    exact ⟨ρ ∘ t,hρ.comp ht,Equations.estimate (b := u) d' hc
      (fun n z => (hr n).reflects _ z ((u n).p.r.pos _)) hT hH hj hJ⟩

theorem PriorObservations.uniform (a : PriorObservations W φ m L B scope active J)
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
