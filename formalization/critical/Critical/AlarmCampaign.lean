import Critical.AlarmCut
import Critical.AlarmScales
import Critical.AlarmScreen

/-! First-exit bounds from the two actual branches at the projection
cut. The input after the stochastic estimates consists of convergence
and energy statements about deterministic selected trajectories. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}
  {μ : Measure Z} {valid : Course Z m → Prop} {M J : ℝ}

abbrev observations (v : ℕ → Visit μ valid) (n : ℕ) := (v n).site

structure Along (f : ℕ → EuclideanRealL2) (X : ℕ → Z → ℕ → ℝ)
    (bad : ℕ → ℕ → Set Z) (ρ : ℕ → ℕ) (ω : ℕ → Z) (h : EuclideanRealL2) : Prop where
  mono : StrictMono ρ
  size : ‖h‖ ≤ (99/100)*Real.sqrt sobolevSq
  limit : ∀ i, Tendsto (fun n => X (ρ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)
  avoid : ∀ i, ∀ᶠ n in atTop, ω n ∉ bad i (ρ n)

structure Limits (v : ℕ → Visit μ valid) (f : ℕ → EuclideanRealL2)
    (X : ℕ → Z → ℕ → ℝ) (bad : ℕ → ℕ → Set Z) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along f X bad ρ ω h →
    ∀ p : ∀ n, High (observe (observations v) ρ ω n) m.H,
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (ProbeLimit (H := m.H)
      (b := observe (observations v) ρ ω ∘ η) h (fun n => p (η n)) (10*s.δ))
  tests : ∀ ρ ω h, Along f X bad ρ ω h →
    ∀ p : ∀ n, Ray (observe (observations v) ρ ω n) (10*s.δ),
    ∃ η : ℕ → ℕ, StrictMono η ∧ Nonempty (Passage (δ := 10*s.δ)
      (b := observe (observations v) ρ ω ∘ η) h (fun n => p (η n)) J)

theorem Limits.compact {v : ℕ → Visit μ valid}
    (d : Statistics (fun _ => μ) (observations v) M)
    (h : Limits v d.f d.X d.bad J) : Compactness d J where
  probes ρ ω u hu := h.probes ρ ω u ⟨hu.mono,hu.size,hu.limit,hu.avoid⟩
  tests ρ ω u hu := h.tests ρ ω u ⟨hu.mono,hu.size,hu.limit,hu.avoid⟩

abbrev length (v : ℕ → Visit μ valid) (n : ℕ) := (v n).p.i.length
abbrev margin (v : ℕ → Visit μ valid) (n : ℕ) := (v n).site.margin

structure Faults (v : ℕ → Visit μ valid) (M : ℝ) where
  bad : ℕ → ℕ → Set Z
  negligible : ∀ k, ∃ b > rate M, ∀ᶠ n in atTop,
    μ (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*length v n))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {scope : Course (Space Ω) m → Prop}

structure RawData (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M J : ℝ)
    extends Faults v M where
  f : ℕ → EuclideanRealL2
  ψ : ℕ → ℕ → C(UnitTorus,ℝ)
  size : ∀ (T : Finset ℕ) (q : T → ℚ), ∀ᶠ n in atTop,
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (∑ j : T, (q j : ℝ) • ψ n j)‖ ≤
      ‖∑ j : T, (q j : ℝ) • f j‖
  limits : Limits v f (fun n z j => raw φ (Seed.copy W 0) (v n).p.i (ψ n j) z) bad J

structure BlockData (v : ℕ → Visit μ valid) (M J : ℝ) extends Faults v M where
  f : ℕ → EuclideanRealL2
  step : ∀ n, (v n).Retained
  left : ℕ → ℕ → UnitTorusL2
  right : ℕ → ℕ → UnitTorusL2
  sums : ∀ (T : Finset ℕ) (q : T → ℚ), Screened (fun _ => μ)
    (fun n z => ∑ i : T, (q i : ℝ) * (step n).centered (left n i) (right n i) z)
    (length v) (variance M) (‖∑ i : T, (q i : ℝ) • f i‖^2)
  limits : Limits v f (fun n z j => (step n).centered (left n j) (right n j) z) bad J

/-- Only the past fields are constrained in each case. The step at
the projected radius on the screened side uses every earlier insertion
through that cut and none after it. -/
structure Campaign (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  regular : ∀ p, scope p → Regular p
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).site.microscopic) →
    (∃ G : ℕ → KineticMatrix, Tendsto G atTop (𝓝 1) ∧
      ∀ n, (v n).p.x = (v n).p.i.y*Real.sqrt (G n).det/length v n-1) ∧
    Nonempty (RawData W φ v M J)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, ¬ (v n).site.microscopic) → Nonempty (BlockData v M J)

variable {W φ}

theorem Campaign.prefix (a : Campaign W φ scope J) :
    Prefix (law P : Measure (Space Ω)) scope J := by
  intro v hl
  have hb (n : ℕ) : margin v n ∈ Set.Icc (β/3) (1+2*β/1000) :=
    (a.regular _ (v n).allowed).margin _ (v n).inside
  obtain ⟨M,hM,ρ,hρ,hm⟩ := isCompact_Icc.tendsto_subseq hb
  have hp : 0 < M := lt_of_lt_of_le (div_pos s.beta (by norm_num)) hM.1
  by_cases hx : ∃ᶠ n in atTop, (v (ρ n)).site.microscopic
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop hx
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    obtain ⟨⟨G,hg,hx⟩,⟨b⟩⟩ := a.initial u M hu hz hp hh
    have hv := limit_strength (v := observations u) hu (fun n => (u n).inside)
      (fun n => ((u n).p.r.pos 0).trans_eq (u n).p.r.start) (.of_forall hh) hz hp G hg hx
    let d := rawProjections φ (Seed.copy W 0) (fun n => (u n).p.i) hu hz hp hv
      b.f b.ψ b.size b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    obtain ⟨b⟩ := a.later u M hu hz hp hh
    let d := screenedProjections (μ := fun _ => (law P : Measure (Space Ω))) hu hz hp b.f
      (fun n z j => (b.step n).centered (b.left n j) (b.right n j) z)
      b.sums b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩

end Critical.Shield.Alarm

