import PaperAlignment.ShapeJumpRetained
import Critical.TangentDuoCrudeBoth
import PaperAlignment.ShapeSweepBroad

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSlicesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpSlicesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSlicesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "ind₀" => level (F₀.pinned rₛ) N θ i

open FreeSum
variable {δ : ℝ}
local notation "k₀" => level (F₀.pinned rₛ) N θ i

theorem shapeCrudeSlices (hb : CrudeBudget N θ M δ) (hi : i ≤ endIndex) (X : TangentV)
    (hg : 0 < w.2.1.2.1) (hh : 0 ≤ H)
    (hd : ∀ j < i, ∀ h : j ≤ endIndex,
      w.2.1.2.1 / 4 ≤ |((F₀.pinned rₛ).scheduled d.fit d.small h).denominator (h₀)|)
    (hr : ∀ j < i, ∀ t, Bound ν₀ 128 ((motionRows d X i j).read t)
      (cellPrice N M * (2*(charge₀).D j X + reserve N H) /
        Shot.factor A (rad 0) w.2.1.2.1 X)) :
    (∀ᵐ z ∂ν₀, (shapeMotion d hi X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (shapeMotion d hi X).perturb j z) ∧
    (∀ j < i, ∀ b : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l
        (Shot.factor A (rad 0) w.2.1.2.1 X • crudeSlice (shapeMotion d hi X).perturb j z))
        (N^δ/w.2.1.2.1 * (rad i/rad j)^2 * ((charge₀).D j X + H))) := by
  constructor
  · exact crude_disassemble W (shapeMotion d hi X).measures (d.pairs hi) (i:=i)
      (fun p _ => p.1.1.1.isLt)
  intro j hj b l
  let u : Fin i := ⟨j,hj⟩
  let v := scan (motionRows d X i) N θ i
  let ξ := ((F₀.pinned rₛ).scheduled d.fit d.small (hj.le.trans hi)).denominator (h₀)
  have hc : CrudeLevel (d.pairs hi) u (Tangent.Radii.window N M) ξ :=
    ⟨crude_filtered u,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have hm := d.grids hi
  obtain ⟨h₁,h₂⟩ := hb.board d.fit hm.width hi hj
  have hσ := Shot.factor_pos A (rad 0) w.2.1.2.1 X
  have hY : 0 ≤ (charge₀).D j X := ENNReal.toReal_nonneg
  exact crude_scaled W hc hb (hm.positive u) hm.width h₁ h₂ hg (hd _ hj (hj.le.trans hi)) hσ hh hY hm.annulus
    v ((h₀).channels (((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)))) (fun s i t =>
      hr j hj (place (crudePair (m:=lattice N A θ _) u s i).1 t)) b l


theorem shapeCrudeSteps (hi : i ≤ endIndex) (X : TangentV) (hg : 0 < w.2.1.2.1)
    (hk : 0 < κ) (hc : packing κ ≤ N^(δ/3)) (hE : MeasurableSet E)
    (hh : ∀ n : ℕ, (k₀) < n → ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (k₀)), z ∉ E →
      (h₀).LocalJump n (k₀) z (d.site hi) κ (rad i) (w.2.1.2.1*N^(δ/3)))
    (hu : ∀ᵐ z ∂ν₀, (shapeMotion d hi X).perturb.average volume z =
      ∑ j ∈ Finset.range i, crudeSlice (shapeMotion d hi X).perturb j z)
    (hb : ∀ j < i, ∀ b : Seed.Cover (rad i), ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l
        (Shot.factor A (rad 0) w.2.1.2.1 X • crudeSlice (shapeMotion d hi X).perturb j z))
        (N^(δ/3)/w.2.1.2.1 * (rad i/rad j)^2 * ((charge₀).D j X + H)))
    (p : PT) :
    Capped ((ν₀).restrict ((h₀).safe (k₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (d.site hi) z (fedValue d hi X (k₀) z) p)
      (N^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 * ((charge₀).D j X + H)) := by
  have he : (k₀) ≤ ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)) := (F₀.pinned rₛ).grid.first_le ((d.radius_upper hi).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact ((F₀.pinned rₛ).endShot d.fit d.small).arc.2))
  have hr : rad i ≤ 1 := by
    rw [← Real.exp_log (d.fit.pos hi)]
    exact Real.exp_le_one_iff.mpr ((d.radius_upper hi).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have ht := LocalJump.capped_history (zero_lt_one.trans d.fit.positive) hg
    (d.fit.pos hi) hr hk hc hE (hh _ (Nat.lt_succ.mpr he))
    ((shapeMotion d hi X).perturb.average volume) (crudeSlice (shapeMotion d hi X).perturb)
    hu (rad) (fun j => (charge₀).D j X) hb p
  unfold fedValue responseValue
  rw [d.shapeFactor_eq X]
  exact ht


theorem shapeCrudeHistory (hi : i ≤ endIndex)
    (hret : d.ShapeRetention) (hsc : d.SafeCost) (hcal : d.Certified)
    (hg : 0 < w.2.1.2.1) (hx : forward (r₀) w.2.1.2.1 X ≠ 0)
    (hA : 32 ≤ A) (hn : N = A)
    {δ : ℝ} (hb : CrudeBudget N θ M (δ/3)) (hk : 0 < κ)
    (hc : packing κ ≤ N^(δ/3)) (hE : MeasurableSet E)
    (hh : ∀ n : ℕ, (ind₀) < n → ∀ᵐ z ∂(ν₀).restrict ((h₀).safe (ind₀)), z ∉ E →
      (h₀).LocalJump n (ind₀) z (d.site hi) κ (rad i) (w.2.1.2.1*N^(δ/3)))
    (p : PT) :
    Capped ((ν₀).restrict ((h₀).safe (ind₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (d.site hi) z (fedValue d hi X (ind₀) z) p)
      (N^δ * ∑ j ∈ Finset.range i, (rad i/rad j)^2 *
        ((charge₀).D j X + ‖forward (r₀) w.2.1.2.1 X‖)) := by
  let U := ‖forward (r₀) w.2.1.2.1 X‖
  have hh' : 0 ≤ U := norm_nonneg _
  have ha := F₀.pos
  have hv : U ≤ Real.exp (13*A)*U := le_mul_of_one_le_left hh'
    (Real.one_le_exp_iff.mpr (by positivity))
  have hd : ∀ j < i, ∀ h : j ≤ endIndex,
      w.2.1.2.1 / 4 ≤ |((F₀.pinned rₛ).scheduled d.fit d.small h).denominator (h₀)| := by
    intro j _ hj
    have hh := hcal j hj
    rw [hh.1]
    exact hh.2.1.trans (neg_le_abs _)
  have he : Real.exp (-A)*U ≤ Board.reserve N U := by
    rw [hn,Board.reserve,←Real.rpow_add ha]
    have h₁ : 8*A ≤ Real.exp A := by
      have ht : A/2 ≤ Real.exp (A/2) := by linarith only [Real.add_one_le_exp (A/2)]
      refine le_trans (b:=(A/2)^2) (by nlinarith only [hA]) ?_
      rw [←show A/2 + A/2 = A by ring]
      rw [Real.exp_add,show (A/2+A/2)/2=A/2 by ring,sq]
      exact mul_self_le_mul_self (by positivity) ht
    have h₂ : Real.exp (-A)*8 ≤ A^((1/5000:ℝ)+ -1/8) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA] : 1 ≤ A)
        (by norm_num : (-1:ℝ) ≤ (1/5000:ℝ)+ -1/8))
      rw [Real.rpow_neg_one,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),
        inv_mul_eq_div,le_div_iff₀ ha]
      exact h₁
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
      ((le_of_eq (mul_right_comm _ _ _)).trans (mul_le_mul_of_nonneg_right h₂ hh'))
  have hu : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  have hr : ∀ j < i, ∀ t, Bound ν₀ 128 ((motionRows d X i j).read t)
      (cellPrice N M * (2*(charge₀).D j X + Board.reserve N U) / scaling w A (r₀) X) := by
    intro j hj t
    exact (d.shapeRetainedRow hret hsc hi hj hh' hv ((balancing_norm ha.le hx).trans hv) t).mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
        (by positivity)) hu.le)
  obtain ⟨h₁,h₂⟩ := d.shapeCrudeSlices hb hi X hg hh' hd hr
  exact d.shapeCrudeSteps hi X hg hk hc hE hh h₁ h₂ p

end Board
end Gauge
end Critical.Shield.Method.Vary
end
