import PaperAlignment.ShapeMovedTrack
import PaperAlignment.ShapeMovedShelter
import PaperAlignment.ShapeDriftCare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedCareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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

open Tangent Gauge.Shot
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



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedCareSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedCareBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem adjacent_prices {j : ℕ} (hj : j+1 ≤ endIndex)
    (h : Regime C N τ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * N ≤ 64)
    {Y : ℝ} (hy : 0 ≤ Y) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    p.W (j+1)*Y ≤ p.W j*Y ∧ p.W j*Y ≤ N^(1/200:ℝ)*(p.W (j+1)*Y) := by
  intro z p
  have hb : 0 < p.W (j+1) := p.weight _ hj
  have hc : 0 < p.W j := p.weight _ (Nat.le_of_succ_le hj)
  have he : p.A ≤ N^(1/200:ℝ) :=
    (le_self_pow₀ p.large (by decide : (10:ℕ) ≠ 0)).trans z.small
  have hp := (le_mul_of_one_le_left hc.le z.factor).trans
    ((p.force j hj).trans (mul_le_mul_of_nonneg_right he hb.le))
  rw [←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [p.shrink j hj,hb]) hy,
    mul_le_mul_of_nonneg_right hp hy⟩

theorem readings_size_nonneg (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2 * N ≤ 64) (x X : Bloc) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    0 ≤ Readings.size z.size x + peak p ((d₀).rows.series X) := by
  intro z p
  have he := Blocks.le_peak (p := p) (s := (d₀).rows.series X) 0 (Nat.zero_le _)
  rw [p.origin,mul_one] at he
  have hp := ((d₀).nonnegative X 0 (Nat.zero_le _)).1.trans he
  have hz : 0 ≤ z.size := by
    change 0 ≤ w.2.1.2.1 * N^(-1/50:ℝ)
    have hn := zero_lt_one.trans_le h.ready.large
    positivity
  exact add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hz)
    (expense_nonneg _ _ _)) hp

theorem care_prior (h : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2 * N ≤ 64) {D : ℕ} (hwork : DriftWork board K D c h hg hq)
    (a b : ℝ) (Y : MatrixData)
    (hc : Centered (d₀).rows (Real.exp A) (K*(w.2.1.2.1^2)^2) (K/200*w.2.1.2.1^2) a b Y)
    (hi : (d₀).Initial ((h.geometry board.fit hg hq).budget h.ready)
      (h.geometry board.fit hg hq).size a b Y)
    (x : Bloc) (hj : j < endIndex) :
    let z := h.geometry board.fit hg hq
    let p := z.budget h.ready
    let X := Match.ShapeSolve.test p a b Y x
    let H := p.W j*(Readings.size z.size x + peak p ((d₀).rows.series X))
    ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H → X ≠ 0 →
    (∀ {k : ℕ}, ∀ hk : k+1=j, ∀ h : k < endIndex, PriorHeat board h X H) ∧
    ShelterBound board hj X H D c := by
  intro z p X H hf hx
  cases j with
  | zero =>
    exact ⟨fun h => False.elim (Nat.succ_ne_zero _ h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k =>
    have hn := h.ready.large
    have hN := zero_lt_one.trans_le hn
    let U := Readings.size z.size x + peak p ((d₀).rows.series X)
    have hu : 0 ≤ U := readings_size_nonneg board h hg hq x X
    have hh : 0 ≤ H := mul_nonneg (p.weight _ hj.le).le hu
    have htr := adjacent_prices board hj.le h hg hq hu
    have hvel : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*(p.W k*U) :=
      hf.trans (mul_le_mul_of_nonneg_left htr.1 (Real.exp_pos _).le)
    obtain ⟨_,hold,hshelter⟩ := hwork a b Y hc hi x k hj.le hvel hx
    constructor
    · intro l hl h'
      obtain rfl : l = k := Nat.succ.inj hl
      intro u
      apply (hold u).mono
      refine (mul_le_mul_of_nonneg_left htr.2 (by positivity : 0 ≤ N^(1/100:ℝ))).trans ?_
      rw [←mul_assoc, ← Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hn (by norm_num)) hh
    · intro hj' i hi hi' hr y μ hμ hη ρ S hm u
      apply (hshelter hj hj' i hi hi' hr y μ hμ hη hm u).mono
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left htr.2 (by positivity : 0 ≤ N⁻¹)).trans ?_
      rw [←mul_assoc,← Real.rpow_neg_one,←Real.rpow_add hN]
      exact mul_le_of_le_one_left hh (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
