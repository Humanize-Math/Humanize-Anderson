import Critical.AnnulusFreeTwinDirection

noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance outsideCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
open Shield.Alarm.OffBall Cylindrical Cylindrical.Local Cylindrical.Channel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n k : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "γ" => gaussianReal 0 1

theorem outside_cost {A N H g d₀ : ℝ} (hn : 64 ≤ N) (ha : N ≤ A)
    (hh : 0 ≤ H) (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |d₀|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) (ho : (n:ℝ) ≤ Real.exp A) :
    |d₀⁻¹| *((Fintype.card (Cell n):ℝ)*
        (Turn.stop*(2*Real.exp (10*A)*(Real.exp (8*A)*H))*normal256 +
          2*Real.exp (10*A)*(Real.exp (8*A)*H))) ≤ Real.exp (26*A)*H := by
  have hp : 0 < A := by linarith
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have h₀ : 0 ≤ normal256 := ENNReal.toReal_nonneg
  have hu := Turn.stop_nonneg
  have h₃ : |d₀⁻¹| ≤ 4*A := by
    rw [abs_inv,← one_div,div_le_iff₀ (by linarith)]
    nlinarith only [hx,mul_le_mul_of_nonneg_left hd hp.le]
  have hc : (Fintype.card (Cell n):ℝ) = (n:ℝ)^4 := by
    simp only [Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have h₁' := h₁.trans (ha.trans he)
  have h₂' := h₂.trans (ha.trans he)
  rw [hc]
  calc
    _ ≤ 4*Real.exp A*((Real.exp A)^4*
        (Real.exp A*(2*Real.exp (10*A)*(Real.exp (8*A)*H))*Real.exp A +
          2*Real.exp (10*A)*(Real.exp (8*A)*H))) := by
      have h₄ := h₃.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
      gcongr
    _ = (8*Real.exp (25*A) + 8*Real.exp (23*A))*H := by
      rw [show 25*A = 4*A + (A + A + A + 10*A + 8*A) by ring,
        show 23*A = 4*A + (A + 10*A + 8*A) by ring]
      simp only [Real.exp_add]
      rw [show Real.exp (4*A) = (Real.exp A)^4 by rw [←Real.exp_nat_mul];norm_num]
      ring
    _ ≤ 16*Real.exp (25*A)*H := by
      apply mul_le_mul_of_nonneg_right _ hh
      linarith only [Real.exp_le_exp.mpr (show 23*A ≤ 25*A by linarith)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      rw [show 26*A = A + 25*A by ring,Real.exp_add]
      apply mul_le_mul (by linarith only [hn,ha,he]) _ (Real.exp_pos _).le (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by linarith)

end Critical.Tangent.FreeSum
end



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance outsideDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance outsideDirectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance outsideDirectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


theorem outside_row (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hh : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X ≠ 0 →
      Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H) :
    ∀ᵐ z ∂ν₀, |(Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z| ≤ 2*Real.exp (10*A)*(Real.exp (8*A)*H) ∧
      ‖(Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)*(Real.exp (8*A)*H)) := by
  have ht := Turn.stop_nonneg
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hy := d.row_extreme hj X t i (d.idle_row_charge hj hx _)
    rw [zero_add] at hy
    have hp := d.row_primitive hj X t i hy
    rw [mul_zero] at hp
    filter_upwards [hy.vanish,hp.vanish] with z hz hu
    change (Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z = 0 at hz
    change ‖(Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z‖ = 0 at hu
    rw [hu,hz,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hf : (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H := hv hx
  have hp := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [d.row_cap hj X t i] with z hz
  rw [abs_mul,abs_of_pos hp,norm_smul,Real.norm_of_nonneg hp.le]
  constructor
  · rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X)]
    exact mul_le_mul hz.1 hf hp.le (by positivity)
  rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X),←mul_assoc]
  exact mul_le_mul hz.2 hf hp.le (by positivity)

theorem outside_step [NeZero (ord)] (hj : j < endIndex)
    (t : UnitTorus) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X ≠ 0 →
      Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |d.rowDen hj|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) :
    Even.Bound (ν₀) 256 (fun z => d.stepDirection hj X z t) (Real.exp (26*A)*H) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he : (fun z => d.stepDirection hj X z t) = whirl (d.slice_order hj)
      (fun i z => c*d.rowValue hj X t i z) (d.rowNoise hj t) (d.rowBasis hj t)
      (fun i z => c • d.rowGradient hj X t i z) (d.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have hp : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have ht := Turn.stop_nonneg
  have hnorm (i : C₁) : ‖d.rowBasis hj t i‖ = 1 :=
    test_one (endLevel) (FreeSum.tile t i) (inv_pos.mpr hp)
  rw [he]
  refine Even.Bound.mono ?_ (outside_cost hn d.fit.low hh hg hx hd h₁ h₂ (d.fit.order_high hl hj))
  refine whirl_large (d.slice_order hj) _ _ _ _ (d.grids (k:=j+1) hj).annulus
    (fun i => (hnorm i).le) (by positivity) (by positivity) ?_
    (fun i => (d.projected_mem hj X t i).1) (fun i => d.outside_row hj t i hh hv)
    (fun i => scalar_256 W _ (hnorm i))
  intro i
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  exact measurable_const.mul (((a.realize W S).tested (d.rowTag hj i)).comp
    (measurable_const.prodMk measurable_id))

end Board
end Gauge
end Critical.Shield.Method.Vary
