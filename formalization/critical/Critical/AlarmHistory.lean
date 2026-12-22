import Critical.AlarmRawHeat
import Critical.AlarmTesting
import Critical.AlarmAmplitude
import Critical.AlarmTalenti

/-! Prefix induction with the same countable class of scaled heat
tensor probes in both branches. An observation after the initial
cut uses the entire retained potential and its screened inverse. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {s : Setup β} {m : Method s} {J : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {scope : Course (Space Ω) m → Prop}

structure Original (b : ℕ → Visit (law P : Measure (Space Ω)) scope) (M J : ℝ)
    extends Faults b M where
  high : ∀ n, (b n).p.i.length ≤ 2*(b n).p.N
  f : ℕ → Endpoint
  g : ℕ → Endpoint
  limits : Limits b (fun j => Endpoint.target (f j) (g j))
    (fun n z j => raw φ (Seed.copy W 0) (b n).p.i
      (Endpoint.diagonal f g (fun i => (b i).radius_pos) n j) z) bad J

structure History (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  regular : ∀ p, scope p → Regular p
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).site.microscopic) →
    (∃ G : ℕ → KineticMatrix, Tendsto G atTop (𝓝 1) ∧
      ∀ n, (v n).p.x = (v n).p.i.y*Real.sqrt (G n).det/length v n-1) ∧
    Nonempty (Original W φ v M J)
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, ¬ (v n).site.microscopic) → Nonempty (ProjectionCut v M J)

variable {W φ}

theorem History.prefix (a : History W φ scope J) :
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
    let d := rawHeatProjections φ (Seed.copy W 0) (fun n => (u n).p.i) hu hz hp hv
      b.f b.g (fun n => (u n).radius_pos) (Visit.period hu b.high) b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩
  · obtain ⟨t,ht,hh⟩ := extraction_of_frequently_atTop (not_frequently.mp hx).frequently
    let u := v ∘ ρ ∘ t
    have hu : Tendsto (length u) atTop atTop := hl.comp (hρ.comp ht).tendsto_atTop
    have hz : Tendsto (margin u) atTop (𝓝 M) := hm.comp ht.tendsto_atTop
    obtain ⟨c⟩ := a.later u M hu hz hp hh
    let b := c.blocks hu
    let d := screenedProjections (μ := fun _ => (law P : Measure (Space Ω))) hu hz hp b.f
      (fun n z j => (b.step n).centered (b.left n j) (b.right n j) z)
      b.sums b.bad b.negligible
    exact ⟨ρ ∘ t,M,d,hρ.comp ht,Limits.compact (v := u) d b.limits⟩

end Critical.Shield.Alarm

