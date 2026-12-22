import PaperAlignment.PowerLensContactPositive
import PaperAlignment.PowerLensContactPanel

/-! A selected restart radius may depend on the complete sample. The positive
    sum on the right is fixed before the sample is drawn. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensContactMajor : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
attribute [local fun_prop] continuous_physicalHeatVector
variable {i : ℕ} {S : Set (ℕ → Ω)}


open Shot.Backheat Room Shot.Thermal
variable {r κ D : ℝ} {a v o : ℕ}


variable [HeatRatio]
variable {Z : ℝ} {f : ℕ}


variable {G : ℝ} {D₀ D₁ : Set (ℕ → Ω)} {n : ℕ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ}
  {b : EarlierDrift} {E₀ E₁ E₂ Y₀ Y₁ : (ℕ → Ω) → ℝ}
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "n₀" => (⌊A⌋₊:ℝ)

def contactFirst (g : BriefRule q hσ) :=
  (stripPulse g.hκ*g.L)^2*(radialCost (show 0 < g.κ/4 by have := g.hκ; positivity))^2

def contactSecond (b : EarlierDrift) :=
  stripWarmFactor b.hκ b.L (Real.exp (2*b.κ)) *
    (radialCost (show 0 < b.κ/4 by have := b.hκ; positivity))^2

def contactCharge (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (b : EarlierDrift)
    (n : ℕ) (G Q D : ℝ) :=
  let c := briefGain q hσ uσ
  (↑(2*(2*n)+1:ℕ)) * (contactFirst hσ g*Q+c*G*(contactSecond b*Q)) +
    ((D+c*(G*D+D))+(D+c*G*D))

def MaskedEarlier (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (hk : k < endIndex) (e : s.Shot y) (uσ : σ ≤ 1/100) (g : BriefRule q hσ)
    (b : EarlierDrift) (Z G : ℝ) (n v o : ℕ) (D₀ D₁ : Set (ℕ → Ω)) :=
  ∀ (p : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    ∃ B₀ : (ℕ → Ω) → ℝ,
      Bound ν₀ 128 B₀ (contactCharge hσ uσ g b n G ((A^v)⁻¹*d.mildFullMajor hσ X H k)
        (Real.exp (-3*A)*H)) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.good → z ∉ D₀ → z ∉ D₁ → z ∈ (⋃ l ∈ I, T l) →
        ∃ j : Fin (2*(2*n)+1),
          let i := candidate θ (chosenPower Z) k j
          let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
          let f := largePower θ (chosenPower Z) (2*n)
          Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
          ‖d.shortPointOld e hσ hi X z p - d.shortJumpEdge e hσ hi X z p‖ ≤ B₀ z

theorem masked_earlier (hk : k < endIndex) (e : s.Shot y)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (endIndex))
    (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hp : d.LensPanel hσ X H g b Z (largePower θ (chosenPower Z) (2*n)) v o)
    (hc : d.BriefLocalCommon hk e X uσ g b n Z G D₀ D₁ E₀ E₁ E₂ Y₀ Y₁)
    (h₀' : Bound ν₀ 128 E₀ (Real.exp (-3*A)*H)) (h₁ : Bound ν₀ 128 E₁ (Real.exp (-3*A)*H))
    (h₂ : Bound ν₀ 128 E₂ (Real.exp (-3*A)*H)) (h₃ : Bound ν₀ 128 Y₀ (Real.exp (-3*A)*H))
    (h₄ : Bound ν₀ 128 Y₁ (Real.exp (-3*A)*H)) :
    d.MaskedEarlier hσ X H hk e uσ g b Z G n v o D₀ D₁ := by
  intro p ι I T hI hT
  let j₀ := 2*(2*n)+1
  let i (j : Fin j₀) := candidate θ (chosenPower Z) k j
  have hi (j : Fin j₀) : i j ≤ endIndex :=
    (candidate_le (p:=chosenPower Z) (θ:=θ) (k:=k) j.val).trans hk.le
  let Valid (j : Fin j₀) := Real.exp y/(n₀)^(dep) ≤ rad (i j) ∧ rad (i j) ≤ Real.exp y/(n₀)^Z
  let S := (⋃ l ∈ I, T l)
  let Q := (A^v)⁻¹*d.mildFullMajor hσ X H k
  let c := briefGain q hσ uσ
  let r := Real.exp y
  let F (j : Fin j₀) := d.briefBoxProbe hσ (hi j) X p r g.κ (briefUnit g A ((dep)*2))
  let D (j : Fin j₀) := stripWarmSize b.hκ (d.site (hi j)).S r b.L (Real.exp (2*b.κ)) A (A^3)
  let U (j : Fin j₀) := d.briefBoxProbe hσ (hi j) X (p.2,p.2) (A^3*r) b.κ (D j)
  have hQ : 0 ≤ Q := by
    have hl := d.fit.pos (Nat.zero_le (endIndex))
    have hk' := d.fit.pos hk.le
    have hh := (add_nonneg hH (mul_nonneg (Real.rpow_nonneg (div_nonneg hk'.le hl.le) _)
      ENNReal.toReal_nonneg)).trans (d.contact_current_height hσ hk.le X H)
    have ha := s.pos
    unfold Q mildFullMajor
    positivity
  have ha : 0 ≤ contactFirst hσ g * Q := by unfold contactFirst; positivity
  have hb : 0 ≤ contactSecond b * Q := by
    have := strip_warm_factor_nn b.hκ b.L (Real.exp_pos (2*b.κ)).le
    unfold contactSecond
    positivity
  have hc' : 0 ≤ c := by unfold c briefGain; positivity
  obtain ⟨B₀,hB,hz⟩ := contact_positive (S:=S) Valid F U E₀ E₁ E₂ Y₀ Y₁ ha hb hc' hG
    (fun j hj => hp (hi j) hk.le e hl hu hj.1 hj.2 p I T hI hT) h₀' h₁ h₂ h₃ h₄
  obtain ⟨P₀,hP,hc⟩ := hc
  refine ⟨B₀,hB,?_⟩
  filter_upwards [hP] with z hzp hgood hD₀ hD₁ hS
  obtain ⟨j,hj,hj',hu'⟩ := hc z z hzp hzp hgood hgood hD₀ hD₀ hD₁ hD₁ p
  refine ⟨j,hj,hj',?_⟩
  exact (hu' z (Or.inl rfl)).2.2.trans (hz z hS j ⟨hj,hj'⟩)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
