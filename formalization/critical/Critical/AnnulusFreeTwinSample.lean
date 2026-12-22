import Critical.AnnulusFreeApertureSums
import Critical.AnnulusFreeProbe
import Critical.AnnulusFreeReceipt
import Critical.AnnulusFreeCurrent



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularTwinSampleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinSampleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "Q₀" => allowance N θ


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem beams_basis [NeZero (ord)] (hj : j < endIndex)
    (t : UnitTorus) (hl : 1 ≤ Real.log N) (k : C₁) :
    ∀ a, Supported (d.rowBasis hj t k a) (closedBall (tile t k) ((σ₁)/16)) := by
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hi : (ord:ℝ)⁻¹/2 ≤ (σ₁)/16 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log N)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg M) hx.le]
  intro l
  change Supported (Tangent.Cylindrical.Local.test (endLevel) (tile t k) (ord:ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem beams_radius [NeZero (ord)] (hl : 1 ≤ Real.log N) :
    16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/16 := by
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ hn.le
  linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self M) hx.le]

theorem beams_primitive [NeZero (ord)] (hj : j < endIndex)
    (X : TangentV) (t : UnitTorus) (hl : 1 ≤ Real.log N) :
    ∀ᵐ z ∂ν₀, ∀ k a, Supported (((Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t k z) a)
      (closedBall (tile t k) ((σ₁)/16)) := by
  have hw := beams_radius (A:=A) (θ:=θ) (j:=j) (M:=M) hl
  apply ae_all_iff.2
  intro k
  filter_upwards [d.primitive_support hj X t k hw] with z hz
  intro l
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  change Supported (c • d.rowGradient hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (d.rowGradient hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

theorem beams_budget [NeZero (ord)] (hj : j < endIndex)
    (t : UnitTorus) (hl : 1 ≤ Real.log N) (h : d.Genuine hj X H t)
    (hc : Clearance N θ (c₁) (ord) (L₁)) (hg : 0 < g) (hr : 0 ≤ ((load₀).D j X + reserve N H/2))
    (hd : g/4 ≤ |d.rowDen hj|) (I : Finset (C₁)) (hi : (I.card:ℝ) ≤ Q₀) :
    FreeSum.Bill (ν₀) (localEnvelope (d.slice_order hj)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) * d.rowValue hj X t i z) (d.rowNoise hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z) I (d.rowDen hj))
      ((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g)) := by
  refine Response.envelope_price (d.slice_order hj) hc hr ?_
    hd hi h.positive h.cost hg h.signal h.noise h.primitive ?_
  · intro i k
    exact hc.separation.trans
      (move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k (tile t i))
  intro i _
  have hw := beams_radius (A:=A) (θ:=θ) (j:=j) (M:=M) hl
  exact ((d.primitive_inside hj X t i (hw.trans
    (by linarith only [hc.width] : (σ₁)/16 ≤ σ₁))).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)).norm.measurable

end Board
end Gauge
end Critical.Shield.Method.Vary
