import Critical.AnnulusFreeConcrete
import Critical.AnnulusFreeFrame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlTubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlTubeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlTubeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric


theorem primitive_support (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    ∀ᵐ z ∂ν₀, ∀ l, Supported (d.rowGradient hj X t i z l)
      (closedBall (FreeSum.tile t i) r) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  filter_upwards [a.primitive_projection W S (d.rowTag hj i) t] with z hz
  change d.rowGradient hj X t i z ∈ Set.range (S.region (d.rowTag hj i) t) at hz
  obtain ⟨u,hu⟩ := hz
  rw [← hu]
  intro l
  let P' := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem primitive_inside (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    StronglyMeasurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t i) r)]
      (d.rowGradient hj X t i) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  apply a.primitive_inside W S (d.rowTag hj i) t
  intro u l
  let P' := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem primitive_strong (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :
    StronglyMeasurable (d.rowGradient hj X t i) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  exact ((a.realize W S).moved (d.rowTag hj i)).comp_measurable
    (measurable_const.prodMk measurable_id)

open FreeSum
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

theorem row_collar (hj : j < endIndex) (X : TangentV) (t : UnitTorus)
    (hu : 1 ≤ Real.log N) :
    ∃ H : Set (ℕ → Ω), MeasurableSet H ∧ (∀ᵐ z ∂ν₀, z ∈ H) ∧
      ∀ z ∈ H, ∀ i : C₁, ∀ l, Supported (d.rowGradient hj X t i z l)
        (closedBall (tile t i) ((σ₁)/4)) := by
  letI := d.slice_pos hj
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/4 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hu,
      mul_le_mul_of_nonneg_right (le_abs_self M) (zero_le_one.trans hu),
      mul_nonneg (abs_nonneg M) (zero_le_one.trans hu)]
  let U := {z | ∀ i : C₁, ∀ l, Supported (d.rowGradient hj X t i z l)
    (closedBall (tile t i) ((σ₁)/4))}
  have h : ∀ᵐ z ∂ν₀, z ∈ U :=
    ae_all_iff.mpr fun i => d.primitive_support hj X t i hw
  have h' : (ν₀) Uᶜ = 0 := ae_iff.mp h
  refine ⟨(toMeasurable (ν₀) Uᶜ)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [ae_iff]
    simpa only [Set.mem_compl_iff,not_not,Set.setOf_mem_eq,measure_toMeasurable] using h'
  exact fun z hz => Classical.byContradiction fun he => hz (subset_toMeasurable _ _ he)

theorem row_screened [NeZero (ord)] (hj : j < endIndex) (X : TangentV) (t : UnitTorus)
    (hu : 1 ≤ Real.log N)
    (b : Response (ν₀) (ord) (D₀))
    (hB : b.basis = d.rowBasis hj t)
    (hT : b.primitive = (fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z))
    {H : Set (ℕ → Ω)} (hm : MeasurableSet H) (hh : ∀ᵐ z ∂ν₀, z ∈ H)
    (hr : ∀ z ∈ H, ∀ i : C₁, ∀ l, Supported (d.rowGradient hj X t i z l)
      (closedBall (tile t i) ((σ₁)/4))) :
    b.Screened (OffBall.regions W) H t (σ₁) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hx : 0 < Real.log N := zero_lt_one.trans_le hu
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ σ₁ := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hu,
      mul_le_mul_of_nonneg_right (le_abs_self M) hx.le,
      mul_nonneg (abs_nonneg M) hx.le]
  refine ⟨hm,hh,fun V => (OffBall.rawInfo W V).le,by positivity,?_,?_,?_,?_⟩
  · intro i l
    rw [hB]
    have hi : (ord:ℝ)⁻¹/2 ≤ (σ₁)/4 := by
      rw [←one_div,div_right_comm,div_right_comm (c₁*Real.log N)]
      refine div_le_div_of_nonneg_right ?_ hn.le
      linarith only [hu,mul_nonneg (abs_nonneg M) hx.le]
    change Supported (Tangent.Cylindrical.Local.test (endLevel) (tile t i) (ord:ℝ)⁻¹ l) _
    rw [Tangent.Cylindrical.Local.test,oneSlot_apply]
    split
    · exact cell_support _ _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hi))
    filter_upwards [show ⇑(0:RealTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 from
      Lp.coeFn_zero ℝ 2 _] with z hz
    exact fun _ => hz
  · intro z hz i l
    rw [hT]
    change Supported (c • d.rowGradient hj X t i z l) _
    filter_upwards [hr z hz i l,Lp.coeFn_smul c (d.rowGradient hj X t i z l)] with y hy hy'
    intro he
    rw [hy',Pi.smul_apply,hy he,smul_zero]
  · intro i
    rw [hT]
    exact (d.primitive_strong hj X t i).const_smul c
  intro i
  rw [hT]
  exact (d.primitive_inside hj X t i hw).const_smul c

end Board
end Gauge
end Critical.Shield.Method.Vary
