import Critical.AlarmCloud
import Critical.AlarmCumulantPaths

/-! The activation induction with cell support geometry and tested
microscopic pairings. Local concentration and all regularity of the
weak solution have been proved from the original screened dynamics. -/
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

def Observed (x : Series v z) (d : ℕ) (f h : EuclideanRealL2) : Prop :=
  ∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ) (a : TestingScale (windows (v ∘ ρ) (z ∘ ρ)))
    (raw : Bool), Nonempty ((x.sub ht).Observation d f a raw h)

theorem Observed.measured (b : x.Observed d f h)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hg : Matrices v) {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    x.Measured d f h := by
  obtain ⟨ρ,hρ,_,_,⟨b⟩⟩ := b
  obtain ⟨ι,hι,a,u,t⟩ := b.measured (fun n => hr (ρ n)) (hl.comp hρ.tendsto_atTop)
    (hg.sub hρ) hs (ht.comp hρ.tendsto_atTop)
  exact ⟨ρ ∘ ι,hρ.comp hι,a,u,t⟩

structure ObservedHistory (x : Series v z) (h e : EuclideanRealL2) (J : ℝ) : Prop where
  current : x.Observed 0 ((1/100:ℝ) • e) h
  past : Tendsto (fun n => (v n).j) atTop atTop →
    (∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ), Nonempty ((x.sub ht).Marked J)) ∧
    ∃ᶠ j in atTop, x.Observed (j+1) (x.earlier_input e j) h

theorem ObservedHistory.history (b : x.ObservedHistory h e J)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hg : Matrices v) : x.History h e J := by
  refine ⟨b.current.measured hr hl hg zero_lt_one x.current,fun hj => ?_⟩
  obtain ⟨hm,hf⟩ := b.past hj
  exact ⟨hm,hf.mono fun j hh => hh.measured hr hl hg (x.positive j) (x.ratio hj j)⟩

end Series

variable {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
  {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W φ L B}

structure Observed (hr : ∀ n, (v n).p.Origin W φ L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (g : EuclideanRealL2), ‖g‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 g) →
    x.Observed 0 g h
  tests : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.ObservedHistory h e J

theorem Observed.matched (b : Observed hr F X bad J) (hl : Tendsto (length v) atTop atTop)
    (hg : Matrices v) : Matched hr F X bad J := by
  constructor
  · intro ρ ω h h₀ hc x p g hu ht
    exact (b.probes ρ ω h h₀ hc x p g hu ht).measured (fun n => hr (ρ n))
      (hl.comp h₀.mono.tendsto_atTop) (hg.sub h₀.mono) zero_lt_one x.current
  · intro ρ ω h h₀ hc x p e he
    exact (b.tests ρ ω h h₀ hc x p e he).history (fun n => hr (ρ n))
      (hl.comp h₀.mono.tendsto_atTop) (hg.sub h₀.mono)

structure CloudPaths (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (scope : Course (Space Ω) m → Prop) (J : ℝ) : Prop where
  origin : ∀ p, scope p → p.Origin W φ L B
  family : Nonempty (Family m)
  initial : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, (v n).site.microscopic) →
    Nonempty (Reference v) ∧ ∃ (f g : ℕ → Endpoint) (a : Faults v M),
      Observed (fun n => origin _ (v n).allowed)
        (fun j => Endpoint.target (f j) (g j)) (siteRaw W φ v f g) a.bad J
  later : ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (M : ℝ),
    Tendsto (length v) atTop atTop → Tendsto (margin v) atTop (𝓝 M) → 0 < M →
    (∀ n, (v n).Trusted) → (∀ n, ¬ (v n).site.microscopic) → ∀ step : ∀ n, (v n).Retained,
      (Nonempty (Reference v) ∧ Anchors W φ L B step) ∧
        ∃ e : Signs v M step, Observed (fun n => origin _ (v n).allowed) e.f₀ e.siteX e.bad J

theorem CloudPaths.paths (a : CloudPaths W φ m L B scope J) :
    CumulantPaths W φ m L B scope J := by
  refine ⟨a.origin,a.family,?_,?_⟩
  · intro v M hl hm hp hs ht
    obtain ⟨⟨r⟩,f,g,b,h⟩ := a.initial v M hl hm hp hs ht
    exact ⟨⟨r⟩,f,g,b,h.matched hl r.matrices⟩
  · intro v M hl hm hp hs ht step
    obtain ⟨⟨⟨r⟩,d⟩,e,h⟩ := a.later v M hl hm hp hs ht step
    exact ⟨⟨⟨r⟩,d⟩,e,h.matched hl r.matrices⟩

theorem CloudPaths.induction (a : CloudPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    Induction (law P : Measure (Space Ω)) scope := a.paths.induction hT hH hj hJ

theorem CloudPaths.uniform (a : CloudPaths W φ m L B scope J)
    (hT : TalentiSharpSobolev4) (hH : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) :
    ∃ T : ℝ, ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
      (hG : matrixCube G (1/8)), T ≤ i.length →
      (∀ hn r, scope (physical W φ m L B N i c x hG hn r)) →
      Numbers W φ m L B N i c x hG ∧
        ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) j, j < r.k →
          ∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
            (m.loose W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
              ((r.tiles j).center u)) ≤ deviation i x (micro L B i) (r.t (j+1)) :=
  a.paths.uniform hT hH hj hJ

end Critical.Shield.Alarm


