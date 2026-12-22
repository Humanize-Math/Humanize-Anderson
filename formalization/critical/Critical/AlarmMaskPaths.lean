import Critical.AlarmByMasks
import Critical.AlarmCumulantPaths

/-! First-exit induction from physical mask tests. Only estimates
on the strict prefix enter the sparse selection and variance terms. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {M J : ℝ}

structure MaskPaths (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      ByMasks (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, ByMasks (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem MaskPaths.induction (a : MaskPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    Induction (law P : Measure (Space Ω)) scope := by
  obtain ⟨k⟩ := a.family
  intro v hl hprev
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
    obtain ⟨⟨r⟩,f,g,b,he⟩ := a.initial u M hu hz hp hs hh
    have hv := limit_strength (v := observations u) hu (fun n => (u n).inside)
      (fun n => ((u n).p.r.pos 0).trans_eq (u n).p.r.start) (.of_forall hh) hz hp r.G r.near r.clock
    have hr (n) := a.origin _ (u n).allowed
    let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (u n).p.i) hu hz hp hv
      f g (fun n => (u n).radius_pos) (Visit.period hu (fun n => (hr n).high)) b.bad b.negligible
    obtain ⟨c,hc⟩ := (he.identified hT hu r.matrices).equations k r.matrices hu hz hs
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
    obtain ⟨⟨⟨r⟩,hr'⟩,e,he⟩ := a.later u M hu hz hp hs hh step
    obtain ⟨c,hc⟩ := (he.identified hT hu r.matrices).equations k r.matrices hu hz hs
    have ha : MassData step := hr'.mass hr hu r.near (by intro n; rw [r.symbol]; rfl) r.clock
    let d := e.statistics_mass hr k.moving hu hz hp ha
    let d' := d.translate e.siteX (e.shifted hr k.moving) c.bad c.negligible
    exact ⟨ρ ∘ t,hρ.comp ht,Equations.estimate (b := u) d' hc
      (fun n z => (hr n).reflects _ z ((u n).p.r.pos _)) hT hH hj hJ⟩

theorem MaskPaths.uniform (a : MaskPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG ∧
        ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) j, j < r.k →
          ∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
            (m.loose W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
              ((r.tiles j).center u)) ≤ deviation i x (micro L B i) (r.t (j+1)) := by
  obtain ⟨T,ht⟩ := (a.induction hT hH hj hJ).uniform
  refine ⟨T,?_⟩
  intro N i c x G hG hi hf
  exact ⟨fun hn r j hk => (ht _ (hf hn r) hi j hk).safe,
    fun hn r j hk => ht _ (hf hn r) hi j hk⟩

end Critical.Shield.Alarm





