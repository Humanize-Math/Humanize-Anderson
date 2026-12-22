import PaperAlignment.EarlierUniPinnedEvent
import PaperAlignment.EarlierUniRectPairs

/-! One common measurable event for all locations, arbitrary pairs, and all dependency radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectEventUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
open Alarm.OffBall Alarm.Selection
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {σ D γ η Z δ₀ P₀ B₀ δ χ D₅ K₂ H : ℝ} {a b₀ g : EarlierDrift}
variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {rule : BriefRule q hσ} {ρ c : ℕ}
variable {Λ Λ' Δ Δ' Δ'' : Set (ℕ → Ω)} {e} {d} {X : TangentV} {err : (ℕ → Ω) → ℝ}
variable {S : Set (ℕ → Ω)}
def RectPointwise (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n c : ℕ) (Z P₁ B δ₀ δ χ D₅ : ℝ) (S : Set (ℕ → Ω))
    (err : (ℕ → Ω) → ℝ) :=
  ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
  ∀ z ∈ T, ∀ z' ∈ T,
    (∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i ∧ rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z ∧
      ∀ v, v = z ∨ v = z' → d.UniVisible hi e X v uσ p rule a n f c δ₀ P₁ (err v)) ∧
    ∀ (p : PT) {U : ℝ}, (2*D₅)*Real.exp y ≤ U → dist p.1 p.2 ≤ U/1920 →
    rawRead W (testing U p.1) z = rawRead W (testing U p.1) z' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z uσ p rule a n f c δ₀ P₁ (err z) ∧
        d.UniVisible hi e X z' uσ p rule a n f c δ₀ P₁ (err z') ∧
        d.UniRecordPair hi e X z z' hσ uσ p b₀ a g f c B δ₀ δ
          (Real.exp (-(χ/2*(U/Real.exp y)))) err


theorem rect_pointwise {hk : k < endIndex}
    (hu : d.UniSelected hk e X uσ rule a n c Z δ₀ P₀ (d.uniGood Λ Λ' Δ Δ' Δ'') err)
    (h : d.RectClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ Δ Δ' Δ'' err) :
    d.RectPointwise hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ (d.uniGood Λ Λ' Δ Δ' Δ'') err := by
  obtain ⟨S,hS,hs,hcost,hpair⟩ := hu
  let Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop := fun z =>
    (∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i ∧ rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z ∧
      ∀ v, v = z.1 ∨ v = z.2 → d.UniVisible hi e X v uσ p rule a n f c δ₀ P₀ (err v)) ∧
    ∀ (p : PT) {U : ℝ}, (2*D₅)*Real.exp y ≤ U → dist p.1 p.2 ≤ U/1920 →
    rawRead W (testing U p.1) z.1 = rawRead W (testing U p.1) z.2 →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z.1 uσ p rule a n f c δ₀ P₀ (err z.1) ∧
        d.UniVisible hi e X z.2 uσ p rule a n f c δ₀ P₀ (err z.2) ∧
        d.UniRecordPair hi e X z.1 z.2 hσ uσ p b₀ a g f c B₀ δ₀ δ
          (Real.exp (-(χ/2*(U/Real.exp y)))) err



  suffices hh : ∀ᶠ z in (SProd.sprod (ae ν₀) (ae ν₀)), z.1 ∈ S → z.2 ∈ S → Q z by
    obtain ⟨T,hm,ht,hc,h⟩ := rect_event (P:=P) hS hh
    exact ⟨T,hm,ht.trans hs,hc.trans hcost,h⟩
  filter_upwards [h] with z hz h₁ h₂
  refine ⟨hpair z.1 h₁ z.2 h₂,?_⟩
  intro p U hu hd he
  have hx := hs h₁
  have hy := hs h₂
  have he' : rawRead W (testing (2*(U/2)) p.1) z.1 = rawRead W (testing (2*(U/2)) p.1) z.2 := by
    rw [show 2*(U/2) = U by ring]
    exact he
  rw [show χ/2*(U/Real.exp y) = χ*(U/2/Real.exp y) by ring]
  exact hz p (U:=U/2) (by linarith only [hu]) (by linarith only [hd]) he'
    hx.1.1.1.1.1 hy.1.1.1.1.1 hx.1.1.2 hy.1.1.2 hx.1.2 hy.1.2 hx.2 hy.2


end Board
end Gauge
end Critical.Shield.Method.Vary
end