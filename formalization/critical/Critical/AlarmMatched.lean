import Critical.AlarmPassageTests
import Critical.AlarmMarkedFull

/-! Compact tests of the potential, positive insertions and marked
mass suffice for identification. Each test can be handled on a
further subsequence, since both response operators have already
been selected on the original sequence. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

variable {J : ℝ} {e : EuclideanRealL2}

namespace Series
variable {x : Series v z}

def Measured (x : Series v z) (d : ℕ) (f h : EuclideanRealL2) : Prop :=
  ∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ) (a : TestingScale (windows (v ∘ ρ) (z ∘ ρ)))
    (raw : Bool), Nonempty ((x.sub ht).Contributions d f a raw h)

theorem Measured.solution (b : x.Measured d f h)
    (hT : TalentiSharpSobolev4) (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (Solution h (x.R d f) f hs) := by
  obtain ⟨ρ,hρ,_,_,⟨b⟩⟩ := b
  exact b.solution hT (fun n => hr (ρ n)) (hg.sub hρ) hs (ht.comp hρ.tendsto_atTop)

structure History (x : Series v z) (h e : EuclideanRealL2) (J : ℝ) : Prop where
  current : x.Measured 0 ((1/100:ℝ) • e) h
  past : Tendsto (fun n => (v n).j) atTop atTop →
    (∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ), Nonempty ((x.sub ht).Marked J)) ∧
    ∃ᶠ j in atTop, x.Measured (j+1) (x.earlier_input e j) h

theorem History.known (b : x.History h e J) (hT : TalentiSharpSobolev4)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : Matrices v)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) : x.Known h e J := by
  refine ⟨b.current.solution hT hr hg zero_lt_one x.current,?_⟩
  intro hj η hη
  obtain ⟨⟨ρ,hρ,⟨a⟩⟩,h₁⟩ := b.past hj
  have ht : Tendsto (x.mark e) atTop (𝓝 (a.μ * ‖e‖^2)) :=
    a.limit (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop) (hp.comp hρ.tendsto_atTop) (hg.sub hρ) e
  have he : a.μ * ‖e‖^2 < J * ‖e‖^2 + η :=
    (mul_le_mul_of_nonneg_right a.upper (sq_nonneg _)).trans_lt (lt_add_of_pos_right _ hη)
  exact (h₁.and_eventually (ht.eventually (gt_mem_nhds he))).mono fun j hh =>
    ⟨hh.1.solution hT hr hg (x.positive j) (x.ratio hj j),hh.2⟩

end Series

variable {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
  {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W φ L B}

structure Matched (hr : ∀ n, (v n).p.Origin W φ L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (g : EuclideanRealL2), ‖g‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 g) →
    x.Measured 0 g h
  tests : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.History h e J

theorem Matched.identified (b : Matched hr F X bad J) (hT : TalentiSharpSobolev4)
    (hg : Matrices v) : Identified hr F X bad J := by
  constructor
  · intro ρ ω h h₀ hc x p g hu ht
    exact (b.probes ρ ω h h₀ hc x p g hu ht).solution hT (fun n => hr (ρ n))
      (hg.sub h₀.mono) zero_lt_one x.current
  · intro ρ ω h h₀ hc x p e he
    exact (b.tests ρ ω h h₀ hc x p e he).known hT (fun n => hr (ρ n)) (hg.sub h₀.mono)
      he.period

end Critical.Shield.Alarm

