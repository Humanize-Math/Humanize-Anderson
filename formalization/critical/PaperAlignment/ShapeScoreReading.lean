import PaperAlignment.ShapeScoreVisit
import PaperAlignment.ShapeMasksScore
import PaperAlignment.ShapeAlarmTests

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance segLightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 1200000
open ProbabilityTheory Method OffBall.Source Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {α : ℝ}

  {T f z₁ c M : ℝ} {a : ∀ n, Scan.Base (v n)}


open Scan
set_option maxRecDepth 3100


variable {χ : ℕ → UnitTorusMollifier} {ψ : UnitTorusMollifier}
open PointCut.Look (OnSegment)
def variableSeries (ho : ∀ n, (v n).p.Origin W (χ n) L B)
    (ρ : ℕ → ℕ) (z : ℕ → Space Ω) : ∀ i, Spot W (χ (ρ i)) q L B :=
  fun i => ⟨m,_,v (ρ i),ho (ρ i),z i⟩

theorem varying_readings (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hχ : OnSegment χ φ ψ) (hor : ∀ n, (v n).p.Origin W (χ n) L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (ha : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Mark.Available v a) (t : Timing v) {u K : ℝ} (hm : Mark.Average v ha u)
    (hu' : 0 ≤ u) (hu'' : u ≤ K) (hy : Faint v) :
    ∃ b : Faults v M, ∀ ρ z, StrictMono ρ → b.Skips ρ z →
      Nonempty (Spot.VaryReadings (χ := χ ∘ ρ) (variableSeries hor ρ z) K) := by
  obtain ⟨_,_,hh⟩ := Mark.vary_centered h hl hb hχ hor hlen hmv hz₁ hu hc hf hp M ha h₁ h₂ a hstart hw
  obtain ⟨_,_,hs⟩ := vary_offset_price ha hχ h hl hb hor hlen hmv hz₁ hu hc hf hp M h₁ h₂ a hstart
  obtain ⟨d⟩ := Direct.exists_list
  let r : Marks v M K := ⟨d,α,ha,u,hu',hu'',fun i => Mark.tests t ha hm hh (d.probe i)⟩
  obtain ⟨p,hp⟩ := vary_marks_faults r
  obtain ⟨q,hq⟩ := vary_light_faults hor hlen hy t ha h₁ d hs
  obtain ⟨b,hb⟩ := Faults.two p q
  refine ⟨b,?_⟩
  intro ρ z hρ hz
  obtain ⟨hx,hy⟩ := hb ρ z hz
  refine ⟨⟨t.delay,t.positive,t.phase.comp hρ.tendsto_atTop,d,α,ha,u,hu',hu'',?_,?_⟩⟩
  · intro i; exact hp ρ z hρ hx i
  · intro i ε hε; exact hq ρ z hρ hy i ε hε

end Critical.Shield.Alarm.Selection
