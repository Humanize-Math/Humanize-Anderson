import PaperAlignment.ShapeChordSignedFourth
import PaperAlignment.ShapeChordPolarRead
import PaperAlignment.ShapeChordSymbol
import Critical.TangentFourthLines
import Critical.OriginPointReal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSignedSymbolOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
open Gauge.Shot (allowance)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference Tangent.Radii
variable {τ : ℝ} (f : Fit N A τ) (hu : β ≤ 1/100000000)
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "stage" => (F.pinned r₀)


open Tangent.Origin


open Outer
open TwoLoop.Return.Difference.Fourth (Estimate even)

theorem signed_symbol {σ R D : ℝ}
    (hR : Outer.Block.Fourth (Seed.product P) Set.univ σ R
      (fun z k => signedResidual p h σ k z))
    (hs : Estimate (signedMode φ ψ r₀.val h.data.i.ε (c₀).S h.data.G) D) :
    Estimate (paired p h hw σ (1,0,0,0)) (20480*(R*σ^4)+h.data.g^2*D) := by
  let G := signedMode φ ψ r₀.val h.data.i.ε (c₀).S h.data.G
  have hj (k) := signed_integral p h hw σ k
  have he := Fourth.lifted (f := spectrum p h hw σ (1,0,0,0) - h.data.g^2 • G)
    hR (fun k => (hj k).1) (fun k => (hj k).2)
  rw [map_sub,map_smul,show even G = G from even_signed _ _ _ _ _ _] at he
  have hh := he.add (hs.scale (h.data.g^2))
  change Estimate (even (spectrum p h hw σ (1,0,0,0))-h.data.g^2 • G+h.data.g^2 • G)
    (20480*(R*σ^4)+|h.data.g^2| * D) at hh
  rw [sub_add_cancel,abs_of_nonneg (sq_nonneg _)] at hh
  exact hh

theorem physical_signed_fourth (φ ψ : UnitTorusMollifier) (β J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A τ B : ℝ} {q : Plan β} {m : Method q.setup}
    {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (h : (F.pinned r₀).Room w) (f : Fit N A τ) (hu : β ≤ 1/100000000), w ∈ Plate β J A →
    let r := (F.pinned r₀).scheduled f hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A τ 0
    let v := h.contact r.bound r.arc
    Estimate (signedMode φ ψ r₀.val h.data.i.ε v.S h.data.G) (σ^2*(D/root N^2)) := by
  obtain ⟨D,hD,hd⟩ := signed_fourth φ ψ
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with N he
  intro A τ B q m F r₀ w h f hu hp r σ v
  have hn := zero_lt_one.trans f.positive
  obtain ⟨h₀,h₀'⟩ := Plate.limits hp (hn.le.trans f.low)
  have hQ : matrixCube h.data.G (2/Real.sqrt N) := by
    have hG : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
    rw [hG]
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (f.low.trans h₀))).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hb := he f r₀.property h₀ h₀' hQ
  rw [← record_scale h.pos w.2.1] at hb
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log (show 0 < σ from f.pos (Nat.zero_le _))]
  rw [ht]
  exact hb
end ShapeGauges
end Critical.Shield.Method.Vary
end