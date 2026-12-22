import PaperAlignment.EarlierBriefLocalAt

/-! A common boundary and polynomially many cells for the full pair of earlier response estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefLocalCommonUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {σ F G C₀ δ₀ J₀ Z : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {g : BriefRule q hσ} {v : ℕ → Ω} {p : PT}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "dep" => largePower θ (chosenPower Z) (2*n)

def BriefLocalCommon (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n : ℕ) (Z P : ℝ) (D D' : Set (ℕ → Ω)) (E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ) :=
  ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧
  ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D → z ∉ D' → z' ∉ D' →
    ∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' → d.BriefLocalAt hi e X uσ g a n f P p v (E₀ v) (E₁ v) (E₂ v) (Y₀ v) (Y₁ v)

variable {D D' : Set (ℕ → Ω)} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
variable {d} {e}

theorem brief_local_common {hk : k < endIndex} {X : TangentV} {uσ : σ ≤ 1/100}
    (hA : 10 ≤ A) (hZ : 30 ≤ Z) (hG : 0 ≤ G)
    (h : d.BriefWarmCommon hk e X uσ g a n Z G D D' E₀ E₁ E₂)
    (h₁ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (dep*2*7+6) *
          ((d.site hi).S * ‖d.current hi hi X z‖) ≤ Y₀ z)
    (h₂ : ∀ᵐ z ∂ν₀, ∀ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (dep*2*9+42) *
          ((d.site hi).S * ‖d.current hi hi X z‖) ≤ Y₁ z) :
    d.BriefLocalCommon hk e X uσ g a n Z G D D' E₀ E₁ E₂ Y₀ Y₁ := by
  obtain ⟨P₀,hp,h⟩ := h
  refine ⟨_,hp.and (h₁.and h₂),?_⟩
  intro z z' hz hz' hgood hgood' hd hd' hw hw' p
  obtain ⟨j,hal,hau,hterms⟩ := h z z' hz.1 hz'.1 hgood hgood' hd hd' hw hw' p
  refine ⟨j,hal,hau,?_⟩
  intro v hor
  apply brief_local_at hA hZ hG hal hau (hterms v hor)
  · rcases hor with rfl | rfl
    · exact hz.2.1 j
    · exact hz'.2.1 j
  · rcases hor with rfl | rfl
    · exact hz.2.2 j
    · exact hz'.2.2 j

#print axioms brief_local_common


end Board
end Gauge
end Critical.Shield.Method.Vary
end