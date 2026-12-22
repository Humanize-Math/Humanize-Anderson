import PaperAlignment.FormSelection

/-! Preserve an extra countable list of exclusions through the
compactness subsequences for the plates and the weak operators. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout OffBall Method
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {X : ℕ → Space Ω → ℕ → ℝ} {E : ℕ → Set (Space Ω)}
  {F : ℕ → EuclideanRealL2} {H M p : ℝ}
  {J : ℝ} {hr : ∀ n, (v n).p.Origin W φ L B}
  {bad : ℕ → ℕ → Set (Space Ω)} {ρ : ℕ → ℕ} {ω : ℕ → Space Ω}
  {h : EuclideanRealL2}

namespace Schedule
variable (b : Schedule v) (d : Marks v (ticket H) J)
variable (extra : Faults v (ticket H))

theorem sample_tests_with (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop)
    (hc : Changes v (ticket H) b.a b.pos X) :
    ∃ x : Faults v (ticket H), ∀ ρ ω h, Sample hr b.target X x.bad E ρ ω h →
      ∃ a : ProfileSelection hr b d X E h, extra.Skips a.ρ a.ω := by
  obtain ⟨cf,hcf⟩ := hc.faults
  obtain ⟨mf,hmf⟩ := d.faults
  obtain ⟨x,hx⟩ := cf.two mf
  obtain ⟨y,hy⟩ := quiet_faults hr hl x
  obtain ⟨y',hy'⟩ := y.two extra
  refine ⟨y',?_⟩
  intro τ z h hz
  have sp := hz.focus.sparse hl hz.mono
  obtain ⟨r,g,hr',hp'⟩ := sp.select (hy τ z (hy' τ z hz.avoid).1).2
  obtain ⟨s,hs,⟨op⟩⟩ := (hz.sub hr').extract hl b.timing.steps b.pos d.pos
  let ρ := (τ ∘ r) ∘ s
  let ω := (z ∘ r) ∘ s
  have a : Sample hr b.target X y'.bad E ρ ω h := (hz.sub hr').sub hs
  have hp₀ : Plates W (v ∘ ρ) ω g :=
    ⟨hp'.toSparse.sub hs,hp'.continuous,fun i x => (hp'.limit i x).comp hs.tendsto_atTop⟩
  obtain ⟨N,hN⟩ := hp₀.toSparse.cover
  obtain ⟨hf,hg⟩ := hx ρ ω (hy ρ ω (hy' ρ ω a.avoid).1).1
  have hj := b.timing.steps.comp a.mono.tendsto_atTop
  have hp : Tendsto (fun n => (windows (v ∘ ρ) ω n).L) atTop atTop := by
    simpa only [one_div] using Visit.period (b := v ∘ ρ)
      (hl.comp a.mono.tendsto_atTop) (fun n => (hr (ρ n)).high)
  have hw := hcf ρ ω a.mono hf op.x
  have hm := b.sample_matches a op.x
  have hu := op.x.relative_limit hj
  have he := Weighted.uniform_error (hw.weak op.potential)
    (fun j => mul_pos b.pos (op.x.depth_pos j)) hm
    (fun j => Real.sqrt_pos.mpr (op.x.depth_pos j)) (op.x.depth_upper hj)
    zero_lt_one (shrink_pos q) op.x.depth_lower hu
  have hs := Series.marked_pair_limit (x := op.x) (fun n => hr (ρ n))
    hj hp d.pos d.nonnegative d.probes (hmf ρ ω a.mono hg op.x) op.marked
  exact ⟨⟨ρ,ω,a.mono,a.event,a.focus,hp₀.toSparse,g,hp₀,
    ⟨N,fun i => hN i (g i) (hp₀.limit i)⟩,a.limit,op,hu,he,hs,hw,hm⟩,(hy' ρ ω a.avoid).2⟩

theorem select_with (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Reference v)
    (hf : m.Profiles) (hs : ∀ n, (v n).Trusted)
    (hl : Tendsto (length v) atTop atTop) (hm : 0 < M)
    (hp : 0 ≤ p) (hH : p ≤ H) (hc : Clipping W φ H B) (he : AtCost v p E)
    (hx : ProjectionRows v b.target X M) (hu : Changes v (ticket H) b.a b.pos X) :
    ∃ h : EuclideanRealL2, ‖h‖^2 ≤ 2*p*variance M ∧ ∃ a : ProfileSelection hr b d X E h, extra.Skips a.ρ a.ω := by
  obtain ⟨x,hx'⟩ := b.sample_tests_with (E := E) d extra hr hl hu
  obtain ⟨ρ,ω,h,hh,hw⟩ := hx.select hr ha hf hs hl hm hp hH hc he x
  exact ⟨h,hh,hx' ρ ω h hw⟩

theorem select_conditional_with (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Reference v)
    (hf : m.Profiles) (hs : ∀ n, (v n).Trusted)
    {A : ℕ → Set (Space Ω)} {γ : ℕ → ℝ}
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (he : Occupied (supply P) (length v) γ H A E)
    (hx : Exterior (supply P) (length v) H A X)
    (hu : Changes v (ticket H) b.a b.pos X) :
    ∃ a : ProfileSelection hr b d X E 0, extra.Skips a.ρ a.ω := by
  obtain ⟨x,hx'⟩ := b.sample_tests_with (E := E) d extra hr he.length hu
  obtain ⟨ρ,ω,a,hw,hω⟩ := he.focused hH ha hr hs hc hf hx b.target (cheap_ticket x)
  exact hx' ρ ω 0 ⟨a.mono,hω,a.limit,a.avoid,hw⟩

end Schedule
end Critical.Shield.Alarm