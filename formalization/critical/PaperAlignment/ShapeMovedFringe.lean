import PaperAlignment.ShapeMovedBinding
import Critical.AnnulusFreeCollar
import PaperAlignment.ShapeJumpFork
import Critical.AnnulusFreeConcrete

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedFringeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 105000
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
local notation "e" => torusOperatorMode 1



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
local instance movedFringeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedFringeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric


theorem primitive_support (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    ∀ᵐ z ∂ν₀, ∀ l, Supported (rowGradient board hj X t i z l)
      (closedBall (FreeSum.tile t i) r) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  filter_upwards [a.primitive_projection W S (board.rowTag hj i) t] with z hz
  change rowGradient board hj X t i z ∈ Set.range (S.region (board.rowTag hj i) t) at hz
  obtain ⟨u,hu⟩ := hz
  rw [← hu]
  intro l
  let P' := board.pairs (k:=j+1) hj
  let p := board.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem primitive_inside (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    StronglyMeasurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t i) r)]
      (rowGradient board hj X t i) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  apply a.primitive_inside W S (board.rowTag hj i) t
  intro u l
  let P' := board.pairs (k:=j+1) hj
  let p := board.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem primitive_strong (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :
    StronglyMeasurable (rowGradient board hj X t i) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  exact ((a.realize W S).moved (board.rowTag hj i)).comp_measurable
    (measurable_const.prodMk measurable_id)

open FreeSum
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

theorem row_collar (hj : j < endIndex) (X : Bloc) (t : UnitTorus)
    (hu : 1 ≤ Real.log N) :
    ∃ H : Set (ℕ → Ω), MeasurableSet H ∧ (∀ᵐ z ∂ν₀, z ∈ H) ∧
      ∀ z ∈ H, ∀ i : C₁, ∀ l, Supported (rowGradient board hj X t i z l)
        (closedBall (tile t i) ((σ₁)/4)) := by
  letI := board.slice_pos hj
  have hn : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  have hw : 16*(M*Real.log N)/(ord:ℝ) ≤ (σ₁)/4 := by
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hn.le
    linarith only [hu,
      mul_le_mul_of_nonneg_right (le_abs_self M) (zero_le_one.trans hu),
      mul_nonneg (abs_nonneg M) (zero_le_one.trans hu)]
  let U := {z | ∀ i : C₁, ∀ l, Supported (rowGradient board hj X t i z l)
    (closedBall (tile t i) ((σ₁)/4))}
  have h : ∀ᵐ z ∂ν₀, z ∈ U :=
    ae_all_iff.mpr fun i => primitive_support board hj X t i hw
  have h' : (ν₀) Uᶜ = 0 := ae_iff.mp h
  refine ⟨(toMeasurable (ν₀) Uᶜ)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [ae_iff]
    simpa only [Set.mem_compl_iff,not_not,Set.setOf_mem_eq,measure_toMeasurable] using h'
  exact fun z hz => Classical.byContradiction fun he => hz (subset_toMeasurable _ _ he)

theorem row_screened [NeZero (ord)] (hj : j < endIndex) (X : Bloc) (t : UnitTorus)
    (hu : 1 ≤ Real.log N)
    (b : Response (ν₀) (ord) (D₀))
    (hB : b.basis = board.rowBasis hj t)
    (hT : b.primitive = (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z))
    {H : Set (ℕ → Ω)} (hm : MeasurableSet H) (hh : ∀ᵐ z ∂ν₀, z ∈ H)
    (hr : ∀ z ∈ H, ∀ i : C₁, ∀ l, Supported (rowGradient board hj X t i z l)
      (closedBall (tile t i) ((σ₁)/4))) :
    b.Screened (OffBall.regions W) H t (σ₁) := by
  let c := (-normalization A (rₓ) w.2.1.2.1 X)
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
    change Supported (c • rowGradient board hj X t i z l) _
    filter_upwards [hr z hz i l,Lp.coeFn_smul c (rowGradient board hj X t i z l)] with y hy hy'
    intro he
    rw [hy',Pi.smul_apply,hy he,smul_zero]
  · intro i
    rw [hT]
    exact (primitive_strong board hj X t i).const_smul c
  intro i
  rw [hT]
  exact (primitive_inside board hj X t i hw).const_smul c






open Metric



theorem row_window (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    Measurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t i) r)]
      (rowValue board hj X t i) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  apply a.inside W S (board.rowTag hj i) t
  intro u l
  let P' := board.pairs (k:=j+1) hj
  let p := board.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem row_extreme (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {π : ℝ} (h : Even.Bound ν₀ 128 ((motionRows board X (j+1) j).read (FreeSum.tile t i)) (π/Shot.factor A (rₓ) w.2.1.2.1 X)) :
    FreeSum.Bill ν₀ (fun z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) (π+π) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  let b := scan (motionRows board X (j+1)) N τ (j+1)
  have he := b.conditional_even W ((stageRoom).channels (endLevel)) S (board.rowTag hj i) t
    (by decide : (128:ℕ) ≠ 0) h
  have hm : Measurable (rowValue board hj X t i) :=
    ((a.realize W S).tested (board.rowTag hj i)).comp (measurable_const.prodMk measurable_id)
  have hh : FreeSum.Bill ν₀ (rowValue board hj X t i) (π/Shot.factor A (rₓ) w.2.1.2.1 X + π/Shot.factor A (rₓ) w.2.1.2.1 X) :=
    ⟨he.pos,hm,by simpa only [Nat.cast_ofNat] using he.upper⟩
  have hc : 0 < Shot.factor A (rₓ) w.2.1.2.1 X := Shot.factor_pos A (rₓ) w.2.1.2.1 X
  refine (hh.scale ((-normalization A (rₓ) w.2.1.2.1 X))).mono ?_
  rw [abs_neg,board.shapeFactor_eq X,abs_of_pos hc,← add_div,mul_div_cancel₀ _ hc.ne']

theorem row_primitive (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {π : ℝ} (hy : FreeSum.Bill ν₀ (fun z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) π) :
    FreeSum.Bill ν₀ (fun z => ‖(-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z‖) (Turn.stop*π) := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  let u : Lattice.Step (L₁) := fun _ => (false,⟨0,(board.grids (k:=j+1) hj).annulus⟩)
  let p := FreeSum.finalLink (lag) i u
  have hp : p ∈ S.active := by
    change p ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  exact a.primitive_bound W S p hp t (c:=(-normalization A (rₓ) w.2.1.2.1 X)) (B:=π) hy

theorem row_zero (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁) :
    (∫ z, (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z ∂ν₀) = 0 := by
  let S := (board.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (shapeMotion board (k:=j+1) hj X).measures
  rw [integral_const_mul,show (∫ z, rowValue board hj X t i z ∂ν₀) = 0 from
    a.centered W S (board.rowTag hj i) t, mul_zero]



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end