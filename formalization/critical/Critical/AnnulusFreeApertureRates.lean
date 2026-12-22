import Critical.AnnulusFreeAperturePrice
import Critical.AnnulusFreeMaterialBill
import Critical.AnnulusFreeCollar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRatePricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRatePricesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRatePricesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem finite_cellCost (hj : j < endIndex) (t : UnitTorus) (i : C₁) :
    ∃ B : ℝ, ∀ᵐ z ∂ν₀, ‖d.cellRate hj t i z‖ ≤ B := by
  obtain ⟨L,hL⟩ := (d.rowTest_regular hj.le).2.2
  exact ⟨‖d.cellProbe hj t i‖*L,.of_forall fun z =>
    ((d.cellProbe hj t i).opNorm_comp_le (d.rowTest hj.le z)).trans
      (mul_le_mul_of_nonneg_left (hL z) (norm_nonneg _))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cellCost_mean (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    {c : ℝ} (hc : 0 ≤ c) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    {Y : (ℕ → Ω) → D₀}
    (hm : StronglyMeasurable[(OffBall.regions W).completed.info
      (closedBall (tile t i) ((σ₁)/4))] Y)
    (hy : Integrable Y (ν₀))
    (hs : ∀ᵐ z ∂ν₀, ∀ l, Supported (Y z l) (closedBall (tile t i) ((σ₁)/4))) :
    (∫ z, d.cellScreen hj t H₁ (σ₁) c i z (Y z) - d.cellRate hj t i z (Y z) ∂ν₀) =
      -(∫ z in blocked (ν₀) (OffBall.regions W) (tile t i) ((σ₁)/4) c
        (d.cellRate hj t i), d.cellRate hj t i z (Y z) ∂ν₀) := by
  obtain ⟨B,hB⟩ := d.finite_cellCost hj t i
  exact aperture_pair (r:=OffBall.regions W) (x:=tile t i) (R:=(σ₁)/4)
    (OffBall.rawInfo W _).le (d.cellRate_integrable hj t i) hB hc hh hm hy hs

theorem primitive_cost (hj : j < endIndex) (X : TangentV) (t : UnitTorus)
    (i k : C₁) {c : ℝ} (hc : 0 ≤ c) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hl : 1 ≤ Real.log N) (hd : dist (tile t k) (tile t i) ≤ (σ₁)/8) :
    let Y := fun z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t k z
    (∫ z, d.cellScreen hj t H₁ (σ₁) c i z (Y z) - d.cellRate hj t i z (Y z) ∂ν₀) =
      -(∫ z in blocked (ν₀) (OffBall.regions W) (tile t i) ((σ₁)/4) c
        (d.cellRate hj t i), d.cellRate hj t i z (Y z) ∂ν₀) := by
  intro Y
  letI := d.slice_pos hj
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hsub : closedBall (tile t k) ((σ₁)/8) ⊆ closedBall (tile t i) ((σ₁)/4) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z (tile t k) (tile t i)).trans
      (by linarith only [mem_closedBall.mp hz,hd]))
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/8 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg M) hx.le,mul_le_mul_of_nonneg_right (le_abs_self M) hx.le]
  refine d.cellCost_mean hj t i hc hh ?_ (d.projected_mem hj X t k) ?_
  · exact ((d.primitive_inside hj X t k hw).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)).mono
      ((OffBall.regions W).completed.mono hsub)
  filter_upwards [d.primitive_support hj X t k hw] with z hz
  intro l
  change Supported (Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t k z l) _
  filter_upwards [hz l,Lp.coeFn_smul (Shot.factor A (r₀) w.2.1.2.1 X) (d.rowGradient hj X t k z l)] with y hy hy'
  intro he
  rw [hy',Pi.smul_apply,hy (fun hd' => he (hsub hd')),smul_zero]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem basis_cost (hj : j < endIndex) (t : UnitTorus)
    (i k : C₁) {c : ℝ} (hc : 0 ≤ c) {H₁ : Set (ℕ → Ω)} (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hl : 1 ≤ Real.log N) (hd : dist (tile t k) (tile t i) ≤ (σ₁)/8) :
    let Y := fun (_ : ℕ → Ω) => d.rowBasis hj t k
    (∫ z, d.cellScreen hj t H₁ (σ₁) c i z (Y z) - d.cellRate hj t i z (Y z) ∂ν₀) =
      -(∫ z in blocked (ν₀) (OffBall.regions W) (tile t i) ((σ₁)/4) c
        (d.cellRate hj t i), d.cellRate hj t i z (Y z) ∂ν₀) := by
  intro Y
  letI := d.slice_pos hj
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hl
  have hsub : closedBall (tile t k) ((σ₁)/8) ⊆ closedBall (tile t i) ((σ₁)/4) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z (tile t k) (tile t i)).trans
      (by linarith only [mem_closedBall.mp hz,hd]))
  have hi : (ord:ℝ)⁻¹/2 ≤ (σ₁)/8 := by
    rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log N)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hl,mul_nonneg (abs_nonneg M) hx.le]
  refine d.cellCost_mean hj t i hc hh stronglyMeasurable_const (integrable_const _) ?_
  refine .of_forall fun _ l => ?_
  change Supported (Tangent.Cylindrical.Local.test (endLevel) (tile t k) (ord:ℝ)⁻¹ l) _
  rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
  split
  · exact cell_support _ _ (ball_subset_closedBall.trans ((closedBall_subset_closedBall hi).trans hsub))
  filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
    Lp.coeFn_zero ℝ 2 _] with z hz
  exact fun _ => hz

end Board
end Gauge
end Critical.Shield.Method.Vary
