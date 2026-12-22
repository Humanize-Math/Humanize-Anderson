import Critical.JointOffLater

/-! The two projection arguments use exactly the same observations.
Only the exceptional tests have to be discarded at a higher price
when estimating conditional probabilities on a prescribed small ball. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 97000

variable {β L B J H : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop}

structure Tests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J H : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      (∀ k, Cheap (supply P) (length v) H (a.bad k)) ∧
      Observed (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, (∀ k, Cheap (supply P) (length v) H (e.bad k)) ∧
        Observed (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem Tests.cloud (h : Tests W φ m L B scope J H) : CloudPaths W φ m L B scope J := by
  refine ⟨h.origin,h.family,?_,?_⟩
  · intro v M hl hm hp hs ht
    obtain ⟨r,f,g,b,_,he⟩ := h.initial v M hl hm hp hs ht
    exact ⟨r,f,g,b,he⟩
  · intro v M hl hm hp hs ht step
    obtain ⟨r,e,_,he⟩ := h.later v M hl hm hp hs ht step
    exact ⟨r,e,he⟩

theorem Tests.paths (a : Tests W φ m L B scope J H) (hH : 0 ≤ H) : Paths a.cloud H := by
  intro v κ A hl hk hprev hsmall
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
    obtain ⟨⟨r⟩,f,g,b,hb',he⟩ := a.initial u M hu hz hp hs hh
    have hr (n) := a.origin _ (u n).allowed
    exact ⟨ρ ∘ t,hρ.comp ht,⟨r⟩,_,_,_,hb',raw_exterior hH hu r hr
      (hk.comp (hρ.comp ht).tendsto_atTop) (fun n => hsmall (ρ (t n))) f g,he⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    have hr (n) := a.origin _ (u n).allowed
    let step n := Classical.choice (Visit.after_start (v := u n) (hr n).regular (hh n))
    have hs (n : ℕ) : (u n).Trusted := hprev (ρ (t n))
    obtain ⟨⟨⟨r⟩,hr'⟩,e,hb',he⟩ := a.later u M hu hz hp hs hh step
    have ha : MassData step := hr'.mass hr hu r.near (by intro n; rw [r.symbol]; rfl) r.clock
    exact ⟨ρ ∘ t,hρ.comp ht,⟨r⟩,_,_,_,hb',later_exterior e hr a.family.some.moving hu hz hp
      ha hH (hk.comp (hρ.comp ht).tendsto_atTop) (fun n => hsmall (ρ (t n))),he⟩

theorem Tests.uniform (a : Tests W φ m L B scope J H) (hH : 0 ≤ H) (hc : Clipping W φ H B)
    (ht : TalentiSharpSobolev4) (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ κ > 0, ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
      (b : Mesh q.setup N (micro L B i)), T ≤ i.length →
      scope (physical W φ m L B N i c x hG hn b) → m.SmallInput W φ i b hn hG c κ κ H :=
  (a.paths hH).uniform hH hc ht hh hj hJ

end Critical.Shield.Alarm.OffBall
