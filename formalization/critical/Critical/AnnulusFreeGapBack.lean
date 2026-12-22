import Critical.AnnulusFreeGapVariation
import Critical.AnnulusFreeRareBackdrop
import Critical.SpatialRestartOrbitTerminalPressure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapBackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGapBackSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapBackBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
local instance freeGapBackVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "R₀" => 2*A^11*rad

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gap_radius (hi : i < endIndex) (ha : 12 ≤ A)
    (t : UnitTorus) (j k : FreeSum.Cell (b.grid.cells ⟨i,hi⟩))
    (hk : A^12 < FreeSum.separation t j k) :
    R₀ < dist (tile t j) (tile t k)/3 := by
  let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hr : 0 < r := one_div_pos.mpr hn
  have h₁ : A^12*r < dist (tile t j) (tile t k) := (lt_div_iff₀ hr).mp hk
  have hp := pow_nonneg s.pos.le 11
  have h₂ : 12*A^11 ≤ A^12 := by
    rw [show (12:ℕ) = 11 + 1 by decide,pow_add,pow_one,mul_comm (12:ℝ)]
    exact mul_le_mul_of_nonneg_left ha hp
  have h₃ : rad ≤ 2*r := (b.spin_width hi).2
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hr.le,mul_le_mul_of_nonneg_left h₃ hp]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gap_height (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) :
    A^8*Real.sqrt (s.grid.t ((level) i+1)) ≤ R₀ := by
  have ht := (terminal_after (b.front_end hi hl).2 (s.flat_shot b.grid i).arc).2
  refine (mul_le_mul (pow_le_pow_right₀ (by linarith only [s.large] : 1 ≤ A)
    (by decide : (8:ℕ) ≤ 11)) ht (by positivity) (by have := s.pos; positivity)).trans_eq ?_
  unfold FlatGrid.scale
  ring

omit [Nonempty Ω] in
theorem gap_background (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ {N θ M J C D₀ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (_d : Board s w N C M) {h : s.Room w} (b : FlatBoard h θ D₀) {i : ℕ}
    (hi : i < b.grid.part.count) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus), w ∈ Plate β J A → 8 ≤ β*A →
      (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (2*A) →
      letI := b.turn_pos hi
      DistantRows (OffBall.regions W) t
        (fun j z => (b.turnView hi hl hu).raw t (b.spinBackground i z) j)
        A (A^2) (Real.exp (-14*A)) := by
  obtain ⟨U,hU⟩ := spin_background_charge q
  obtain ⟨D,γ,hD,hγ,hv⟩ := Room.window_compare q
  filter_upwards [eventually_ge_atTop (16384:ℝ),eventually_ge_atTop U,eventually_ge_atTop D,
    eventually_ge_atTop (64/γ),eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency] with A hn hnU hnD hγN ht hφ hm ha₀
  intro N θ M J C D₀ s w d h b i hi hl hu t hw hs ho
  letI := b.turn_pos hi
  let r := b.grid.scale i
  let Q := 2*A^11*r
  let V j := fun z => (b.turnView hi hl hu).raw t (b.spinBackground i z) j
  have hr : 0 < r := Real.exp_pos _
  have hA : 240 ≤ A := by linarith
  have h₁ : 1 ≤ A := by linarith
  have hb : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2 := ht.trans (le_self_pow₀ h₁ (by decide))
  have hd : D ≤ Real.exp A := by linarith only [hnD,Real.add_one_le_exp A]
  have hg : 64 ≤ γ*A^10 := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp (hγN.trans (le_self_pow₀ h₁ (by decide)))
  have hni : U ≤ A^2 := hnU.trans (le_self_pow₀ h₁ (by decide))
  have hv₁ (j) : Measurable (V j) := b.spin_stripe_meas hi _ _ _
  have hv₂ (j) : Bound (ν₀) 2 (V j) (A^2) := by
    refine Capped.bound ?_ (hv₁ j).aestronglyMeasurable
    have hc : Bound (ν₀) 2 (fun _ => A^2) (A^2) :=
      Bound.constant (by rw [Real.norm_of_nonneg (sq_nonneg A)])
    refine hc.capped.major (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg A),Real.norm_eq_abs]
    exact (hU b hi hs hl hu t j z).trans hni
  refine ⟨hv₂,?_⟩
  intro h' j k hk
  have hq := b.gap_radius hi (by linarith only [hn]) t j k hk
  let μ := twins W (testing Q (tile t j))
  have hk' : Bound μ 2 (fun z => V j z.1 - V j z.2) (Real.exp (-16*A)) := by
    have hk'' : Bound μ 2 (fun _ => Real.exp (-16*A)) (Real.exp (-16*A)) :=
      Bound.constant (by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
    have hm' : Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => V j z.1 - V j z.2) :=
      ((hv₁ j).comp measurable_fst).sub ((hv₁ j).comp measurable_snd)
    refine Capped.bound (hk''.capped.major ?_) hm'.aestronglyMeasurable
    filter_upwards [d.long_twin hw (b.front_end hi hl).2 hb hφ hm ha₀
      (b.gap_height hi hl) (tile t j) 0] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply b.spin_stripe_variation hi hl hu t j hA ho hD.le hd hg
    intro p hp
    let σ := s.flat_shot b.grid i
    have hs' := b.front_slender hi.le hs
    change Alarm.Thermal.Slender (- -b.grid.atTime i) at hs'
    rw [neg_neg] at hs'
    have hx := hv h σ.bound σ.arc hs'
      (x:=tile t j) (R:=Q) (by unfold Q; positivity) (fun u he => hz.1 _ he) p hp
    exact hx
  have hu' := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t j) hq)
  refine (Twin.wider_pair hu' (h' _) ((hv₂ j).integral (by decide)) hk').mono ?_
  rw [←two_mul,show -14*A = (2*A)+(-16*A) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁,Real.add_one_le_exp (2*A)]) (Real.exp_pos _).le

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
