import Critical.AnnulusFreeGapStripe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapVariationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}

open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}

open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance freeGapVariationSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapVariationBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapVariationVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "R₀" => 2*A^11*rad

private theorem storm_size {γ D r : ℝ} (hA : 1 ≤ A)
    (hr : 0 < r) (ho : r⁻¹ ≤ Real.exp (2*A)) (_hD : 0 ≤ D)
    (hd : D ≤ Real.exp A) (hg : 64 ≤ γ*A^10) :
    (r^2)⁻¹ * (D/r^6 * Real.exp (-(γ*((2*A^11*r)/r)))) ≤ Real.exp (-16*A) := by
  have ha : 0 ≤ A := by linarith
  rw [mul_div_cancel_right₀ _ hr.ne']
  calc
    _ = D*(r⁻¹)^8*Real.exp (-(γ*(2*A^11))) := by field_simp; exact Or.inl (by ring)
    _ ≤ Real.exp A*(Real.exp (2*A))^8*Real.exp (-(γ*(2*A^11))) := by gcongr
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hg ha,ha]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_stripe_variation (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) {γ D : ℝ}
    (hA : 240 ≤ A) (ho : ((b.grid.cells ⟨i,hi⟩):ℝ) ≤ Real.exp (2*A))
    (hD : 0 ≤ D) (hd : D ≤ Real.exp A) (hg : 64 ≤ γ*A^10)
    {z z' : ℕ → Ω}
    (h : ∀ p : Atom, dist p.1 (tile t j) ≤ (R₀)/240 →
      let a := b.front i
      ‖physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z) p -
        physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z') p‖ ≤
        D/(rad)^6 * Real.exp (-(γ*((R₀)/rad)))) :
    let V := fun y => (b.turnView hi hl hu).raw t (b.spinBackground i y) j
    ‖V z - V z'‖ ≤ Real.exp (-16*A) := by
  let v := b.turnView hi hl hu
  letI := b.turn_pos hi
  have hr := (show 0 < rad from Real.exp_pos _)
  have h₁ : 1 ≤ A := by linarith
  let r := 1/((b.grid.cells ⟨i,hi⟩):ℝ)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast NeZero.pos _
  have hr' : 0 < r := one_div_pos.mpr hn
  have he : r⁻¹ ≤ Real.exp (2*A) := by unfold r;rw [one_div,inv_inv]; exact ho
  have hint (y : ℕ → Ω) : Integrable (fun p => (v.kernel (b.spinBackground i y) p).re) (π₀) :=
    (Complex.continuous_re.comp (v.kernel_cont _)).integrable_of_hasCompactSupport
      (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  intro V
  unfold V
  rw [View.raw_stripe,View.raw_stripe,←mul_sub,←integral_sub (hint z).integrableOn (hint z').integrableOn,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((1/((b.grid.cells ⟨i,hi⟩):ℝ))^2)⁻¹)]
  refine le_trans ?_ (storm_size h₁ hr' he hD hd hg)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hscale : D/rad^6 * Real.exp (-(γ*((R₀)/rad))) ≤
      D/r^6 * Real.exp (-(γ*((2*A^11*r)/r))) := by
    rw [mul_div_cancel_right₀ _ hr.ne',mul_div_cancel_right₀ _ hr'.ne']
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_left₀ hr'.le (b.spin_width hi).1 _)
  refine le_trans ?_ hscale
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=D/(rad)^6 * Real.exp (-(γ*((R₀)/rad)))) (measure_lt_top _ _) ?_).trans ?_
  · intro p hu
    have hu' := mem_ball.mp hu.1
    have ht : dist p.1 (tile t j) ≤ (R₀)/240 := by
      have ha := hA.trans (le_self_pow₀ h₁ (by decide : (11:ℕ) ≠ 0))
      linarith only [hu',hr,(b.spin_width hi).1,mul_le_mul_of_nonneg_right ha hr.le]
    rw [Real.norm_eq_abs,←Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hw := h p ht
    dsimp only at hw
    let a := b.front i
    change ‖physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z) p -
      physicalHeatSmoothedKernel (warm_pos a.positive) (-a.field z') p‖ ≤ _
    simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.neg_apply,inner_neg_right,
      neg_sub_neg]
    rw [norm_sub_rev]
    exact hw
  exact mul_le_of_le_one_right (by positivity)
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
