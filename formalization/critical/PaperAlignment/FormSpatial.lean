import PaperAlignment.FormOutputs
import PaperAlignment.FormExhaustion

/-! Simultaneous weak limits and cell limits at the requested heat
parameter, both for ordinary and conditional selection. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 150000
variable {p : ℝ} {γ : ℕ → ℝ} {A : ℕ → Set (Space Ω)}

variable {θ : ℝ} {hθ : 0 < θ}


namespace PaperChoice
variable (b : PaperChoice W φ v H p E)

structure Spatial (b : PaperChoice W φ v H p E) (hθ : 0 < θ) extends b.Measured hθ where
  localBound : Rows.CompactEnergy (b.records ∘ ξ) hθ (b.selected.ω ∘ ξ)
  cells : ∀ d m : ℕ, Fin (Rows.slots d m) → ℝ
  peaks : ∀ d m i, Tendsto (fun n =>
    Rows.row (b.records (ξ n)) hθ (b.selected.ω (ξ n)) d m i) atTop (𝓝 (cells d m i))
  squares : ∀ d m : ℕ, Tendsto (fun n =>
    Rows.energy (b.records (ξ n)) hθ d (m+1) (b.selected.ω (ξ n))) atTop
      (𝓝 (∑ i, cells d m i ^ 2))
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ d m, ∑ i, cells d m i ^ 2 ≤ Rows.growth K d m

theorem spatial (hs : b.square hθ) : Nonempty (b.Spatial hθ) := by
  obtain ⟨a⟩ := b.measure hθ
  have he := a.energy hs
  obtain ⟨t⟩ := he.exhaustion
  have h := t.mono.tendsto_atTop
  refine ⟨⟨⟨a.ξ ∘ t.ρ,a.mono.comp t.mono,a.T,a.D,fun n => a.event _,
    fun j f g => (a.potential j f g).comp h,fun j f g => (a.marked j f g).comp h,
    a.scalar⟩,?_,t.X,t.vals,t.energy_limit,t.bound⟩⟩
  obtain ⟨K,hK,hh⟩ := he
  exact ⟨K,hK,fun d M hM => h.eventually (hh d M hM)⟩

end PaperChoice

def SpatialSelectionAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B H : ℝ)
    (rates : Contact.Rates) (hθ : 0 < θ) : Prop :=
  ∀ (J : ℝ) (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)),
    Tendsto (length v) atTop atTop → CappedVisits W φ v J rates →
    Tendsto (fun n => (v n).p.i.ε/(v n).radius) atTop (𝓝 0) →
    ∀ p : ℝ, 0 ≤ p → p < H → ∀ E, AtCost v p E →
      (∃ b : PaperChoice W φ v H p E, Nonempty (b.Spatial hθ)) ∧
      ∀ (A : ℕ → Set (Space Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, Shrink W φ (v n) (A n) (κ n) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*length v n)*(supply P).real (A n) ≤ (supply P).real (E n)) →
        ∃ b : PaperChoice W φ v H p E, b.profile = 0 ∧ Nonempty (b.Spatial hθ)


theorem SquareSelectionAt.spatial (hs : SquareSelectionAt W φ m L B H rates hθ) :
    SpatialSelectionAt W φ m L B H rates hθ := by
  intro J v hv ha ht p hp hH E hE
  obtain ⟨⟨b,hb⟩,hc⟩ := hs J v hv ha ht p hp hH E hE
  refine ⟨⟨b,b.spatial hb⟩,?_⟩
  intro A κ γ hk hg hA
  obtain ⟨a,h₀,he⟩ := hc A κ γ hk hg hA
  exact ⟨a,h₀,a.spatial he⟩

end Critical.Shield.Method

namespace Critical.Shield.Alarm.Selection
open Method PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β L : ℝ} {q : Plan β}

theorem spatial_selection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (H T : ℝ) (hH : 0 ≤ H)
    (hL : 0 ≤ L+1) (hβ : β ≤ 1/100000000)
    (hδ : q.δ ≤ β) (hh : 103 < m.H) (hh' : m.H ≤ 104) :
    ∀ᶠ B in atTop, ∃ (a : Method q.setup) (b : Bank) (rates : Contact.Rates), a.H = m.H ∧ a.width.B = m.width.B ∧
      a.C = m.C ∧ a.probes = b.tests ∧ Nonempty (Family a) ∧
      PaperPrefixAt W φ a L B T rates ∧
      ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/16 → SpatialSelectionAt W φ a L B H rates hσ := by
  filter_upwards [joint_selection W φ m H T hH hL hβ hδ hh hh'] with B hB
  obtain ⟨a,b,rates,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hB
  exact ⟨a,b,rates,h₁,h₂,h₃,h₄,h₅,h₆,fun {_} hθ hθ' => (h₇ hθ hθ').spatial⟩

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.spatial_selection