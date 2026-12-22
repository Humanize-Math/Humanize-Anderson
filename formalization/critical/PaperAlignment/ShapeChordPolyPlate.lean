import PaperAlignment.ShapeChordPolyEstimate
import PaperAlignment.ShapeChordPolyRadius
import PaperAlignment.ShapeChordFirstKinetic

/-! The seven-node expansion at the very first scheduled radius.
No polynomial field or Wick identity is assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyPlateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return.FinitePart.Mixing (finiteSpeed)
local notation "𝒘" => Seed.copy W 0
local notation "S₀" => Tangent.Radii.radius N A τ 0 ^ 2

def startMass (h : (F.pinned r₀).Room w) (hQ : matrixCube h.data.G (1/8)) (S a : ℝ) :=
  Six.mass φ ψ (𝒘) h.data.i hQ S h.data.g (h.data.c-r₀.val*(a/S)) (a/S)

def startVariance (h : (F.pinned r₀).Room w) (hQ : matrixCube h.data.G (1/8)) (S a : ℝ) :=
  Six.variance φ ψ (𝒘) h.data.i hQ S h.data.g (h.data.c-r₀.val*(a/S)) (a/S)

theorem start_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (β J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {A τ B : ℝ} {q : Plan β} {m : Method q.setup}
    {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (h : (F.pinned r₀).Room w) (hQ : matrixCube h.data.G (1/8))
    (f : Fit N A τ), w ∈ Plate β J A → w.2.1.2.1^2 * N ≤ 64 →
    ∀ a : ℝ, |a| ≤ root N^(-79:ℤ) →
    let S := Tangent.Radii.radius N A τ 0 ^ 2
    let ℓ := stretch N A τ (-w.1)
    let g := w.2.1.2.1
    let V := startVariance h hQ S a
    let M := startMass h hQ S a
    let t := r₀.val
    HasDerivWithinAt M (Six.rate M t) (Icc 0 1) t ∧
    HasDerivWithinAt V (Six.rate V t) (Icc 0 1) t ∧
    |Six.rate V t - ((g^2)^2*finiteSpeed φ ψ origin t +
      4*zeroWeight S*g^2*Six.rate M t)| ≤ D*(g^2)^2/ℓ^2 := by
  obtain ⟨D,hD,hh⟩ := Six.physical_rates φ ψ (Seed.copy W 0)
  obtain ⟨L,hL⟩ := eventually_atTop.1 hh
  refine ⟨D,hD,?_⟩
  filter_upwards [grows.eventually (eventually_ge_atTop ((2:ℝ)^26)),
    grows.eventually (eventually_ge_atTop (2*L)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (8*|J|))] with N hx hl he hj
  intro A τ B q m F r₀ w h hQ f hp hq a ha S ℓ g V M t
  have hn := zero_lt_one.trans f.positive
  obtain ⟨h₀,h₁⟩ := Plate.limits hp (hn.le.trans f.low)
  have hc : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := h.data.g_positive.trans_eq hc
  have hg' : g^2*root N^100 ≤ 64 := by rw [hundred hn]; exact hq
  have hs : Small (root N) g ℓ := Tangent.Origin.small f h₀ h₁ (by linarith only [hx]) he hg hq
  have hl' : root N/2 ≤ ℓ := (f.stretch_range h₀ h₁).1
  obtain ⟨hsmall,hprice⟩ := Six.scales_half hx hs.upper hl' hg' (inverse_strength hp f hg)
  obtain ⟨hu,hkin,-⟩ := Six.radii_small (by linarith only [hx] : 100 ≤ root N) hs.upper hs.lower
  rw [hundred hn] at hu
  rw [fifty hn] at hkin
  have hL₀ : ℓ^2 ≤ Real.exp (-w.1) :=
    hu.trans (by linarith only [f.low,h₀,Real.add_one_le_exp (-w.1)])
  have hG : matrixCube h.data.G (1/ℓ^3) := by
    have hh : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
    rw [hh]
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (f.low.trans h₀))).trans
      ((div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)).trans hkin))
  have hi : h.data.i.ε = (Real.exp (-w.1))⁻¹ := by
    rw [← Real.exp_neg]
    exact record_scale h.pos w.2.1
  have hS : S = ((Real.exp (-w.1))⁻¹*ℓ)^2 := by
    unfold ℓ stretch
    rw [← Real.exp_neg,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hm : |S*(h.data.c-1)| ≤ 2*|J| *g^2*ℓ^2 := by
    have he := hp.2.2.bound.le
    have hv : |h.data.c-1| ≤ 2*|J| *g^2/(Real.exp (-(-w.1)))^2 := by
      rw [Room.data,(values h.pos w.2.1 h.inside).1]
      unfold g
      exact he.trans (by gcongr; exact le_abs_self _)
    rw [hS,← Real.exp_neg]
    exact scale_sum (Real.exp_pos _) hv
  have ht : 0 < S := pow_pos (f.pos (Nat.zero_le _)) _
  have hb := Six.price_shift r₀.property ht hs.lower hm
    (by linarith only [hj,hl']) (ha.trans hprice)
  have hf := hL ℓ (by linarith only [hl',hl]) hL₀ (Q:=h.data.G) hQ hG hi hS hb hsmall
  unfold V M startVariance startMass
  rw [hc]
  exact hf r₀.val r₀.property

end ShapeGauges
end Critical.Shield.Method.Vary
end