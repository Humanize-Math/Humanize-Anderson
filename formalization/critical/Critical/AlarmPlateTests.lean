import Critical.AlarmPlateFaults
import Critical.AlarmCloudPaths

/-! Tested convergence for the actual, selected mask amplitudes.
The covering centres, concentration, and regularity are derived.
A common subsequence can be used for all the physical plates. -/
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


variable {J : ℝ} {e : EuclideanRealL2} {g : ℕ → Coordinates 4 → ℝ}

namespace Series
variable (x : Series v z) (d : ℕ) (f : EuclideanRealL2)
    (a : TestingScale (windows v z)) (raw : Bool)

structure Inspection (h : EuclideanRealL2) (g : ℕ → Coordinates 4 → ℝ) where
  μ : ℝ
  pos : 0 < μ
  potential : ∀ k, Tendsto (x.bulk d f a raw k) rareIteratedLimit
    (𝓝 (∫ y, h y*k.value y*(x.R d f) y))
  defect : ∀ k, Tendsto (x.loss d f a raw k) rareIteratedLimit (𝓝 0)
  changes : ∀ k i, Tendsto (x.cost d f a raw k i) rareIteratedLimit
    (𝓝 (μ * (∫ y, k.value y*g (d+i) y*(x.R d f) y)))
  bound : ∀ k, ∃ r : ℕ → ℝ, Summable r ∧
    ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖x.cost d f a raw k i p‖ ≤ r i

variable {x d f a raw}

def Inspected (x : Series v z) (d : ℕ) (f h : EuclideanRealL2) (g : ℕ → Coordinates 4 → ℝ) :=
  ∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ) (a : TestingScale (windows (v ∘ ρ) (z ∘ ρ)))
    (raw : Bool), Nonempty ((x.sub ht).Inspection d f a raw h g)

theorem Inspected.observed {ι : ℕ → ℕ} (hι : StrictMono ι)
    (b : (x.sub hι).Inspected d f h g) (ht : Plates W (v ∘ ι) (z ∘ ι) g) :
    x.Observed d f h := by
  obtain ⟨ρ,hρ,c,m',⟨b⟩⟩ := b
  obtain ⟨a,ha,hu⟩ := ht.cloud d b.pos ht.continuous ht.limit
  refine ⟨ι ∘ ρ,hι.comp hρ,c,m',⟨a,b.potential,b.defect,?_,b.bound⟩⟩
  intro k i
  rw [Cloud.charge,ha,hu]
  exact b.changes k i

structure InspectedHistory (x : Series v z) (h e : EuclideanRealL2) (J : ℝ)
    (g : ℕ → Coordinates 4 → ℝ) : Prop where
  current : x.Inspected 0 ((1/100:ℝ) • e) h g
  past : Tendsto (fun n => (v n).j) atTop atTop →
    (∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ), Nonempty ((x.sub ht).Marked J)) ∧
    ∃ᶠ j in atTop, x.Inspected (j+1) (x.earlier_input e j) h g

theorem InspectedHistory.observed {ι : ℕ → ℕ} (hι : StrictMono ι)
    (b : (x.sub hι).InspectedHistory h e J g) (ht : Plates W (v ∘ ι) (z ∘ ι) g) :
    x.ObservedHistory h e J := by
  refine ⟨b.current.observed hι ht,fun hj => ?_⟩
  obtain ⟨⟨ρ,hρ,hm⟩,hf⟩ := b.past (hj.comp hι.tendsto_atTop)
  exact ⟨⟨ι ∘ ρ,hι.comp hρ,hm⟩,hf.mono fun j hh => hh.observed hι ht⟩

end Series

variable {F : ℕ → EuclideanRealL2} {X : ℕ → Space Ω → ℕ → ℝ}
  {bad : ℕ → ℕ → Set (Space Ω)} {hr : ∀ n, (v n).p.Origin W φ L B}

structure Inspected (hr : ∀ n, (v n).p.Origin W φ L B) (F : ℕ → EuclideanRealL2)
    (X : ℕ → Space Ω → ℕ → ℝ) (bad : ℕ → ℕ → Set (Space Ω)) (J : ℝ) : Prop where
  probes : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ g, Plates W (v ∘ ρ) ω g →
    ∀ (x : Series (v ∘ ρ) ω) (p : HighIndex (v ∘ ρ) ω) (u : EuclideanRealL2), ‖u‖ = 1 →
    Tendsto (fun n => (windows (v ∘ ρ) ω n).view (p n).test) atTop (𝓝 u) →
    x.Inspected 0 u h g
  tests : ∀ ρ ω h, Along F X bad ρ ω h → Focus hr ρ ω →
    ∀ g, Plates W (v ∘ ρ) ω g →
    ∀ (x : Series (v ∘ ρ) ω) (p : LowIndex (v ∘ ρ) ω) (e : EuclideanRealL2),
      Rays p e → x.InspectedHistory h e J g

theorem Inspected.observed {M : ℝ} {a : Faults v M}
    (b : Inspected hr F X a.bad J) (hl : Tendsto (length v) atTop atTop) :
    ∃ c : Faults v M, Observed hr F X c.bad J := by
  obtain ⟨c,hc⟩ := quiet_faults hr hl a
  refine ⟨c,?_,?_⟩
  · intro ρ ω h h₀ hf x p u hu ht
    obtain ⟨ha,hq⟩ := hc ρ ω h₀.avoid
    have hh : Along F X a.bad ρ ω h := ⟨h₀.mono,h₀.size,h₀.limit,ha⟩
    obtain ⟨ι,g,hι,hg⟩ := (hf.sparse hl h₀.mono).select hq
    have he := b.probes (ρ ∘ ι) (ω ∘ ι) h (sub_along hh hι) (hf.sub hι) g hg
      (x.sub hι) (fun n => p (ι n)) u hu (ht.comp hι.tendsto_atTop)
    exact he.observed hι hg
  · intro ρ ω h h₀ hf x p e he
    obtain ⟨ha,hq⟩ := hc ρ ω h₀.avoid
    have hh : Along F X a.bad ρ ω h := ⟨h₀.mono,h₀.size,h₀.limit,ha⟩
    obtain ⟨ι,g,hι,hg⟩ := (hf.sparse hl h₀.mono).select hq
    have hh' := b.tests (ρ ∘ ι) (ω ∘ ι) h (sub_along hh hι) (hf.sub hι) g hg
      (x.sub hι) (fun n => p (ι n)) e (he.sub hι)
    exact hh'.observed hι hg

end Critical.Shield.Alarm
