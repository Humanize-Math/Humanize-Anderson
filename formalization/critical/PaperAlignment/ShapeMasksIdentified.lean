import PaperAlignment.ShapeMasksFocus

noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter Readout ProbabilityTheory
open scoped ComplexConjugate ENNReal FixedMass InnerProductSpace Topology
local instance maskVaryIdentified : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {active : UnitTorusMollifier → Course (Space Ω) m → ℕ → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {M J : ℝ}


open Method.PointCut.Look (OnSegment)



variable {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω} {e h : EuclideanRealL2}

theorem vary_select_series (hr : ∀ n, (b n).p.Origin W (χ n) L B) (z : ℕ → Space Ω) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Nonempty (Series (b ∘ ρ) (z ∘ ρ)) := by
  obtain ⟨α,hα,t,ht,h⟩ := isCompact_Icc.tendsto_subseq (fun n => (b n).phase_mem)
  have hg := q.setup.ratio
  let d n := Classical.choice (track (hr n) (z n))
  obtain ⟨ρ,R,S,hρ,hh⟩ := select_responses
    (w := fun n => (b (t n)).site.window (z (t n))) (mul_pos (by norm_num) q.setup.pos)
    (fun j n => (d (t n)).level j) (fun j n => (d (t n)).prior j)
  exact ⟨t ∘ ρ,ht.comp hρ,⟨⟨fun n => d (t (ρ n)),α,lt_of_lt_of_le (by positivity) hα.1,
    h.comp hρ.tendsto_atTop,R,S,hh⟩⟩⟩

theorem vary_bounded_ray_unit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {ω : ℕ → Space Ω} {δ : ℝ} {e : EuclideanRealL2}
    {r : ∀ n, Ray ((v n).site.window (ω n)) δ}
    (a : Rays r e) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (j : ℕ) (hj : ∀ᶠ n in atTop, (v n).j ≤ j) : ‖e‖ = 1 := by
  refine a.unit (C := 4/3*(6*δ+(1+q.setup.g)^(j+1)*q.setup.potential)) ?_
  filter_upwards [hj] with n hn
  exact kinetic_bound (r n) _ (ω n) rfl ((hr n).principal _)
    ((hr n).bounded_steps _ (v n).inside j hn _)


namespace Series
variable (x : Series v z)

theorem vary_repair {p : LowIndex v z} (a : Rays p e) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : x.Known h e J) : Nonempty (Repair h (δ := 10*q.setup.δ) p J) := by
  let f := (1/100:ℝ) • e
  refine ⟨⟨e,x.R 0 f,fun n => (x.track n).now,fun n => (windows v z n).view.adjoint f,
    Classical.choice hk.now,a.pair f,(x.limits 0).pair f,?_⟩⟩
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · right
    intro η hη
    obtain ⟨d,⟨⟨he⟩,hh⟩,hs⟩ :=
      ((hk.back hj η hη).and_eventually (x.small.eventually (gt_mem_nhds hη))).exists
    exact ⟨id,strictMono_id,x.earlier a hj d hs he hh⟩
  · left
    rw [tendsto_atTop] at hj
    push_neg at hj
    obtain ⟨k,hk⟩ := hj
    obtain ⟨ρ,hρ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hk)
    exact vary_bounded_ray_unit (v := v ∘ ρ) (ω := z ∘ ρ) (a.sub hρ)
      (fun n => hr (ρ n)) k (.of_forall fun n => le_of_not_ge (hh n))


end Series

theorem vary_joint_low (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (a : Matrices v) (p : LowIndex v z)
    (hu : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      Rays (b := windows (v ∘ ρ) (z ∘ ρ)) (fun n => p (ρ n)) e ∧
      Nonempty (Series (v ∘ ρ) (z ∘ ρ)) := by
  obtain ⟨G,hg,hG,ha⟩ := a
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    have hh := Visit.period hl (fun n => (hr n).high)
    simp only [one_div] at hh
    exact hh
  obtain ⟨t,e,ht,he⟩ := extract_rays (p := p) (B := m.width.B) hp
    (fun n => le_rfl) hg hG ha hu
  obtain ⟨ρ,hρ,h⟩ := vary_select_series (b := v ∘ t) (fun n => hr (t n)) (z ∘ t)
  exact ⟨t ∘ ρ,e,ht.comp hρ,he.sub hρ,h⟩


namespace PulseLimit

private theorem vary_fixed_subsequence {I : Type} [Finite I] (j : ℕ → I) :
    ∃ (i : I) (ρ : ℕ → ℕ), StrictMono ρ ∧ ∀ n, j (ρ n) = i := by
  have hh : ∃ i : I, ∃ᶠ n in atTop, j n = i := by
    by_contra! h
    have hv : ∀ᶠ n in atTop, ∀ i, j n ≠ i := eventually_all.mpr
      fun i => not_frequently.mp (h i)
    obtain ⟨n,hn⟩ := hv.exists
    exact hn _ rfl
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,extraction_of_frequently_atTop hi⟩

end PulseLimit

theorem vary_joint_high (hr : ∀ n, (v n).p.Origin W (χ n) L B) (hl : Tendsto (length v) atTop atTop)
    (a : Family m) (p : HighIndex v z) :
    ∃ (ρ : ℕ → ℕ) (f : EuclideanRealL2), StrictMono ρ ∧ ‖f‖ = 1 ∧
      (∀ n, unitTorusL2Conjugation (p (ρ n)).test = (p (ρ n)).test) ∧
      Tendsto (fun n => (windows v z (ρ n)).view (p (ρ n)).test) atTop (𝓝 f) ∧
      Nonempty (Series (v ∘ ρ) (z ∘ ρ)) := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    have hh := Visit.period hl (fun n => (hr n).high)
    simp only [one_div] at hh
    exact hh
  obtain ⟨unit,hu⟩ := a.identify
  choose i hi using fun n => hu (v n).radius (p n).i (p n).y
  have he (n) : (p n).test = PulseLimit.chosen (Pulse.orbit a.u (i n)) unit (v n).radius (p n).y := hi n
  obtain ⟨j,t,ht,ht'⟩ := PulseLimit.vary_fixed_subsequence i
  obtain ⟨s,f,hs,hf,hh⟩ := PulseLimit.compact (Pulse.orbit a.u j)
    (windows v z ∘ t) (fun n => (p (t n)).y) (hp.comp ht.tendsto_atTop)
    (fun n => (p (t n)).near)
  have hc : Tendsto (fun n => (windows v z (t (s n))).view (p (t (s n))).test) atTop (𝓝 f) := by
    simp only [he,ht']
    exact PulseLimit.chosen_limit (Pulse.orbit a.u j) unit (windows v z ∘ t ∘ s)
      (fun n => (p (t (s n))).y) hf hh
  obtain ⟨ρ,hρ,h⟩ := vary_select_series (b := v ∘ t ∘ s) (fun n => hr (t (s n))) (z ∘ t ∘ s)
  refine ⟨t ∘ s ∘ ρ,f,ht.comp (hs.comp hρ),hf,?_,hc.comp hρ.tendsto_atTop,h⟩
  intro n
  rw [he]
  exact PulseLimit.chosen_real _ _ _ _


theorem VaryFocus.sparse {hr : ∀ n, (v n).p.Origin W (χ n) L B} {ρ : ℕ → ℕ}
    (b : VaryFocus hr ρ z) (hl : Tendsto (length v) atTop atTop) (hρ : StrictMono ρ) :
    Sparse W (v ∘ ρ) z := by
  have ht := hl.comp hρ.tendsto_atTop
  obtain ⟨K,_,hk⟩ := b.bounded
  refine ⟨fun n => (hr (ρ n)).regular,ht,?_,K,hk 1⟩
  have h := Visit.period (b := v ∘ ρ) ht (fun n => (hr (ρ n)).high)
  simpa only [one_div,← Pi.inv_def,inv_inv] using h.inv_tendsto_atTop


variable {ρ : ℕ → ℕ} {ω : ℕ → Space Ω}
  {f : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ} {bad : ℕ → ℕ → Set (Space Ω)}
  {hr : ∀ n, (v n).p.Origin W (χ n) L B}

theorem VaryFocus.sub (a : VaryFocus hr ρ ω) {t : ℕ → ℕ} (ht : StrictMono t) :
    VaryFocus hr (ρ ∘ t) (ω ∘ t) := by
  obtain ⟨K,hK,h⟩ := a.bounded
  exact ⟨ht.tendsto_atTop.eventually a.clean,K,hK,fun d => ht.tendsto_atTop.eventually (h d)⟩

structure VaryIdentified (hr : ∀ n, (v n).p.Origin W (χ n) L B) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (g : EuclideanRealL2), ‖g‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 g) →
    Nonempty (Solution h (x.R 0 g) g zero_lt_one)
  tests : ∀ ρ ω h, Along f X bad ρ ω h → VaryFocus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.Known h e J

theorem VaryIdentified.compact (d : VaryIdentified hr f X bad J) (u : Family m) (hm : Matrices v)
    (hl : Tendsto (length v) atTop atTop) : VaryCompactTests hr f X bad J := by
  constructor
  · intro ρ ω h ha hs p
    have hh : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp ha.mono.tendsto_atTop
    obtain ⟨t,g,ht,hg,he,hc,⟨x⟩⟩ :=
      vary_joint_high (z := ω) (fun n => hr (ρ n)) hh u p
    obtain ⟨hi⟩ := d.probes _ _ _ (sub_along ha ht) (hs.sub ht) x (fun n => p (t n)) g hg hc
    exact ⟨t,ht,x.probe (p := fun n => p (t n)) he hc hg.le hi⟩
  · intro ρ ω h ha hs p hp
    have hh : Tendsto (length (v ∘ ρ)) atTop atTop := hl.comp ha.mono.tendsto_atTop
    obtain ⟨t,e,ht,he,⟨x⟩⟩ :=
      vary_joint_low (z := ω) (fun n => hr (ρ n)) hh (hm.sub ha.mono) p hp
    have hi := d.tests _ _ _ (sub_along ha ht) (hs.sub ht) x (fun n => p (t n)) e he
    exact ⟨t,ht,x.vary_repair he (fun n => hr (ρ (t n))) hi⟩

theorem VaryIdentified.equations (hχ : OnSegment χ φ ψ) {b : Faults v M} (d : VaryIdentified hr f X b.bad J)
    (u : Family m) (hg : Matrices v) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hs : ∀ n, (v n).Trusted) :
    ∃ c : Faults v M, Equations v f X c.bad J :=
  (d.compact u hg hl).equations hχ u.profiles hl hm hs

end Critical.Shield.Alarm
