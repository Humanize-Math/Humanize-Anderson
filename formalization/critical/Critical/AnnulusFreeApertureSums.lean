import Critical.AnnulusFreeApertureRates
import Critical.AnnulusFreeApertureBounds
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleCostRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleCostRowsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleCostRowsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


variable {D' η G' κ Q J₀ : ℝ}

def fullRate (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) : D₀ →L[ℝ] ℝ :=
  (v.rawForm t i).comp (d.rowTest hj.le z)

omit [Nonempty Ω] in
theorem measured_basis [NeZero (ord)] (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hH : MeasurableSet H₁) (hl : 1 ≤ Real.log N)
    (h : ApertureBounds (ν₀) t (σ₁) η G' κ Q D' (d.cellRate hj t) (d.fullRate hj v t))
    (hunit : ∀ i, ‖d.rowBasis hj t i‖ ≤ 1) {ε : ℝ}
    (he : (2*Q*1) * decayPrice h.decay + (ord:ℝ)^4 * (3*(Real.sqrt (D'*G'/(η/2))*(G'*1))) ≤ ε) :
    Rectangle (ν₀) t (fun i j' z => d.cellScreen hj t H₁ (σ₁) η j' z (d.rowBasis hj t i) -
      v.raw t (d.rowTest hj.le z (d.rowBasis hj t i)) j') ε := by
  simp_rw [←v.rawForm_apply]
  refine h.rectangle (Y:=fun i (_ : ℕ → Ω) => d.rowBasis hj t i) (r:=OffBall.regions W)
    (fun V => (OffBall.rawInfo W V).le) (d.cellRate_integrable hj t) hh hH
    (fun i => Even.Bound.constant (hunit i)) (fun _ => stronglyMeasurable_const) ?_ zero_le_one he
  intro k
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hi : (ord:ℝ)⁻¹/2 ≤ (σ₁)/16 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log N)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg M) hx.le]
  refine .of_forall fun _ l => ?_
  change Supported (Tangent.Cylindrical.Local.test (endLevel) (tile t k) (ord:ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

theorem measured_primitive [NeZero (ord)] (hj : j < endIndex) (v : View (ord) N θ)
    (X : TangentV) (t : UnitTorus) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hH : MeasurableSet H₁) (hl : 1 ≤ Real.log N)
    (h : ApertureBounds (ν₀) t (σ₁) η G' κ Q D' (d.cellRate hj t) (d.fullRate hj v t))
    (hp : ∀ i, Bill (ν₀) (fun z =>
      ‖Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z‖) J₀)
    (hj₀ : 0 ≤ J₀) {ε : ℝ}
    (he : (2*Q*J₀) * decayPrice h.decay + (ord:ℝ)^4 * (3*(Real.sqrt (D'*G'/(η/2))*(G'*J₀))) ≤ ε) :
    let Y := fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z
    Rectangle (ν₀) t (fun i j' z => d.cellScreen hj t H₁ (σ₁) η j' z (Y i z) -
      v.raw t (d.rowTest hj.le z (Y i z)) j') ε := by
  intro Y
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/16 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self M) hx.le]
  simp_rw [←v.rawForm_apply]
  refine h.rectangle (Y:=Y) (r:=OffBall.regions W)
    (fun V => (OffBall.rawInfo W V).le) (d.cellRate_integrable hj t) hh hH ?_
    (fun i => (d.primitive_inside hj X t i hw).const_smul (Shot.factor A (r₀) w.2.1.2.1 X))
    ?_ hj₀ he
  · intro i
    refine ⟨hj₀,(d.projected_mem hj X t i).1,?_⟩
    rw [←eLpNorm_norm]
    exact (hp i).bound
  intro k
  filter_upwards [d.primitive_support hj X t k hw] with z hz
  intro l
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  change Supported (c • d.rowGradient hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul c (d.rowGradient hj X t k z l)] with y hy hy'
  intro h'
  rw [hy',Pi.smul_apply,hy h',smul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
