import Critical.TangentDuoSpinLift
import Critical.AnnulusFreePointConditional

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinDifferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinDifferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinDifferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


private theorem spin_forgotten {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {F : Z → ℝ} {a D B T r : ℝ} {S : Set Z}
    (hi : Integrable F μ) (hc : (∫ z, F z ∂μ) = 0)
    (hx : Bound μ 256 (fun z => F z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-T) ≤ r)
    (hu : Bound (μ.restrict S) 128 (fun z => F z + a) B) :
    Bound μ 128 F (2*(B+r)) := by
  let Y := fun z => F z + a
  have hh : Bound μ 128 Y (B+r) := by
    have h₁ := (hx.short _ hp).indicator hs.compl
    have hh' := (hu.indicator hs).add (h₁.mono hcost) (by decide)
    change Bound μ 128 (S.indicator Y + Sᶜ.indicator Y) (B+r) at hh'
    have hsum : S.indicator Y + Sᶜ.indicator Y = Y := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    rwa [hsum] at hh'
  have he : (∫ z, Y z ∂μ) = a := by
    unfold Y
    rw [integral_add hi (integrable_const _),hc,zero_add,integral_const,Measure.real,
      measure_univ,ENNReal.toReal_one,one_smul]
  have hf := (hh.capped.center (by decide))
  rw [he,←two_mul] at hf
  simp only [Y,add_sub_cancel_right] at hf
  exact hf.bound hi.1

def spinChange (hi : i < endIndex) (x : UnitTorus) : Op →L[ℝ] ℝ :=
  let a := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  let hn : 0 < (b.grid.cells ⟨i,hi⟩:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  (a/((b.grid.scale i)))^6 • ((s.flat_shot b.grid i)).cellForm h (h.observation_time ((s.flat_shot b.grid i)).bound ((s.flat_shot b.grid i)).arc)
      (one_div_pos.mpr hn) (ℓ₀) x - b.spinForm i x

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_change_eq (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (t : UnitTorus)
    (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) (T : Op) :
    b.spinChange hi (tile t j) T =
      (b.turnView hi hl hu).cellMean (ℓ₀) t T j - b.spinForm i (tile t j) T := by
  rw [b.spin_cube_formula hi hl hu]
  let a := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have ha := one_div_pos.mpr hn
  let u := ∫ z in Shot.cube a (ℓ₀) (tile t j), (((s.flat_shot b.grid i)).cubeEntry h T z).re
  change (a/((b.grid.scale i)))^6 * ((a^8)⁻¹ * u) - b.spinForm i (tile t j) T =
    (((b.grid.scale i))/a)^2 * (((b.grid.scale i))^8)⁻¹ * u - b.spinForm i (tile t j) T
  have ha' : 0 < a := ha
  congr 1
  have hr : 0 < (b.grid.scale i) := Real.exp_pos _
  field_simp
  ring

theorem spin_form_tail (i : ℕ) {Y : ℝ} (hb : SpinBudget (h:=h)) (hi : i ≤ endIndex)
    (hh : b.SpinSharp i X Y) (L : Op →L[ℝ] ℝ)
    (hl : ∀ T, ‖L T‖ ≤ K * (b.front i).S * ‖T‖) (hK : 0 ≤ K) :
    Bound ν₀ 256 (fun z => L (b.spinDirection i X z) + -L (b.spinShift i X))
      (9*(K*(4/β^2))*Y) := by
  have ha := (b.front i).positive
  have hm : AEStronglyMeasurable (fun z => L (b.spinDirection i X z) + -L (b.spinShift i X)) (ν₀) :=
    (b.spin_direction_zero hi X hb L).1.aestronglyMeasurable.add aestronglyMeasurable_const
  refine (((b.spin_operator_tail hh).weighted (mul_nonneg hK ha.le) ?_).bound hm).mono ?_
  · filter_upwards with z
    rw [←sub_eq_add_neg, ← map_sub]
    exact hl _
  have hβ := q.beta
  exact le_of_eq (by field_simp [ha.ne', hβ.ne']; ring)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_change_cost (hi : i < endIndex) (x : UnitTorus) (T : Op) :
    ‖b.spinChange hi x T‖ ≤ 2*Shot.readingCost (ℓ₀)*(b.front i).S*‖T‖ := by
  let a := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
  have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have ha : 0 < a := one_div_pos.mpr hn
  have hr : 0 < (b.grid.scale i) := Real.exp_pos _
  have hw : (a/((b.grid.scale i)))^6 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr).mpr (b.spin_round hi).1)
  have hh := h.observation_time ((s.flat_shot b.grid i)).bound ((s.flat_shot b.grid i)).arc
  change ‖(a/((b.grid.scale i)))^6 * ((s.flat_shot b.grid i)).cubeIntegral h a (ℓ₀) T x - ((s.flat_shot b.grid i)).cubeIntegral h ((b.grid.scale i)) (ℓ₀) T x‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (a/((b.grid.scale i)))^6)]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
    (((s.flat_shot b.grid i)).cube_cost h hh ha (ℓ₀) T x)) (((s.flat_shot b.grid i)).cube_cost h hh hr (ℓ₀) T x)).trans_eq ?_
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),two_mul]
  rfl

theorem spin_change_bound (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (hs : ∀ x : Atom, Bound (((ν₀).restrict (h.safe ((level) i)))) 128 (fun z => ((s.flat_shot b.grid i)).cubeEntry h (b.spinCentered i X z) x) K)
    (hd : 0 ≤ ℓ₀) (ht : (ℓ₀)*((b.grid.scale i)) ≤ 1/2)
    (hb : SpinBudget (h:=h)) {Y T δ : ℝ} (hh : b.SpinSharp i X Y)
    (hp : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ δ)
    (t : UnitTorus) (j : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))) :
    Bound ν₀ 128 (fun z => b.spinChange hi (tile t j) (b.spinDirection i X z))
      (2*(11*((b.grid.scale i))*(2*(ℓ₀))^4*K+δ)) := by
  let L := b.spinChange hi (tile t j)
  obtain ⟨h₁,h₂⟩ := b.spin_direction_zero hi.le X hb L
  have hx := b.spin_form_tail i hb hi.le hh L (b.spin_change_cost hi (tile t j))
    (mul_nonneg (by norm_num) (Shot.readingCost_pos _))
  refine spin_forgotten h₁ h₂ hx (h.safe_meas ((s.flat_shot b.grid i)).bound) hp hcost ?_
  have hD := b.spin_loss hi hl hu hs hd ht t j
  refine (hD.capped.major ?_).bound (hx.measured.mono_measure Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem (h.safe_meas ((s.flat_shot b.grid i)).bound)] with z hz
  rw [←sub_eq_add_neg,←map_sub,b.spin_center_eq i X z hz]
  rw [b.spin_change_eq hi hl hu]
  have ha := b.spin_read_eq i X (tile t j) z hz
  rw [spinFull,←map_sub,b.spin_center_eq i X z hz] at ha
  exact le_of_eq (by rw [ha])

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
