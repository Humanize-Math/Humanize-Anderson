import Critical.SpatialRestartOrbitFrostMix
import Critical.SpatialRestartOrbitFrostRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frostBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostBandSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostBandBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)



local notation "past" => (t-32*Real.log A)
local notation "head₀" => s.grid.firstFace (past)


def frostBand (A Y ρ R t : ℝ) :=
  A^332 * Y/(radiusTime t)^3 * Real.exp (-(ρ*(R/Real.exp t)))

theorem frost_band_price (a₀ : FrostLensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop, ∀ {H Y S t R ρ : ℝ}, 0 ≤ H → H ≤ Y → 0 < S →
      S ≤ Real.exp t^2 → Real.exp t ≤ 1 → S⁻¹ ≤ Real.exp A^6 →
      Real.exp t^2/S ≤ A^66 → 0 ≤ R → R ≤ D*A*Real.exp t →
      0 ≤ ρ → ρ ≤ a₀.κ/3000 → ρ*D ≤ β/128 →
      frostTransfer a₀ A c H S t Y R ≤ frostBand A Y ρ R t ∧
        Real.exp (β*A/128)*H/(radiusTime t)^3 * Real.exp (-(β*A/32)) ≤
          frostBand A Y ρ R t := by
  let d := feeRate a₀.hκ*a₀.L^2
  have hd : 0 ≤ d := mul_nonneg (feeRate_nn _) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop d,
    frost_error_small a₀ c] with A ha hu hc H Y S t R ρ hh hY hs ht h₀ hi hr hR hR' hρ hκ hb
  have hm := Real.exp_pos t
  have hx : 1 ≤ A := by linarith only [ha]
  have hA := zero_lt_one.trans_le hx
  let Q := Real.exp (-(ρ*(R/Real.exp t)))
  have hQ : 0 < Q := Real.exp_pos _
  have h₁ : ρ*(R/Real.exp t) ≤ β*A/128 := by
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mpr hR') hρ).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb hA.le]
  have h₂ : Cubic.Warm.loss A ρ 0 (radiusTime t) R ≤ 2*Q := by
    unfold Cubic.Warm.loss radiusTime
    rw [Real.rpow_zero,one_mul,Real.sqrt_sq hm.le,two_mul]
    exact add_le_add le_rfl (Real.exp_le_exp.mpr (by
      linarith only [h₁,mul_le_mul_of_nonneg_right q.short hA.le,hA]))
  have h₃ : insertionRate A ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  have hc' := hc (N:=A) (g:=1) (R:=R) (ρ:=ρ) (F:=0) hx le_rfl (by rw [one_mul]; exact hx)
    hh hs ht (pow_le_one₀ hm.le h₀) hi
  simp only [one_pow,mul_one] at hc'
  let X := H/(radiusTime t)^3*Q
  have hX : 0 ≤ X := by unfold X radiusTime; positivity
  have h₄ : liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε S ((Real.exp t)^2) ≤ X := by
    refine hc'.trans ?_
    have he := mul_le_of_le_one_left hh h₃
    have hg : 0 ≤ Cubic.Warm.loss A ρ 0 (radiusTime t) R := by unfold Cubic.Warm.loss; positivity
    refine (mul_le_mul
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
        (by norm_num : (0:ℝ) ≤ 128)) h₂ hg (by positivity)).trans ?_
    change H/(radiusTime t)^3/128*(2*Q) ≤ X
    unfold X at hX ⊢
    linarith only [hX]
  let Z := Y/(radiusTime t)^3*Q
  have hZ := hh.trans hY
  have h₅ : legCost a₀.hκ a₀.L (Real.exp t) S Y R ≤ A^331*Z := by
    have hk : quietRate a₀.κ R (Real.exp t) ≤ Q :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (div_nonneg hR hm.le)))
    unfold Shot.Thermal.legCost
    have he := pow_le_pow_left₀ (by positivity) hr 5
    rw [←pow_mul] at he
    have ht' : 0 ≤ quietRate a₀.κ R (Real.exp t) := (quietRate_pos _ _ _).le
    refine (mul_le_mul
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hu he (by positivity) hA.le)
          (by positivity : 0 ≤ Y))
        (by positivity : 0 ≤ (Real.exp t ^ 2)^3))
      hk ht' (by positivity)).trans_eq ?_
    unfold Z radiusTime
    ring
  have h₆ : X ≤ A^331*Z :=
    (le_mul_of_one_le_left hX (one_le_pow₀ hx)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hY (by unfold radiusTime; positivity)) hQ.le) (by positivity))
  have h₇ : 2*(A^331*Z) ≤ frostBand A Y ρ R t := by
    refine (mul_le_mul_of_nonneg_right ha (hX.trans h₆)).trans_eq ?_
    unfold frostBand Z Q
    ring
  refine ⟨(add_le_add (h₄.trans h₆) h₅).trans (by rwa [← two_mul]),?_⟩
  have he : Real.exp (β*A/128)*Real.exp (-(β*A/32)) ≤ Q := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h₁,mul_pos q.beta hA])
  have hg := mul_le_mul_of_nonneg_left he
    (by unfold radiusTime; positivity : 0 ≤ H/(radiusTime t)^3)
  rw [show Real.exp (β*A/128)*H/(radiusTime t)^3 * Real.exp (-(β*A/32)) =
    H/(radiusTime t)^3*(Real.exp (β*A/128)*Real.exp (-(β*A/32))) by ring]
  exact (show _ ≤ X from hg).trans
    (h₆.trans ((le_mul_of_one_le_left (hX.trans h₆) one_le_two).trans h₇))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

