import PaperAlignment.ShapeMovedReal
import PaperAlignment.ShapeMovedCenter
import PaperAlignment.ShapeMovedShift
import Critical.AnnulusFreeMeanSymm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedOrthogonalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedOrthogonalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedOrthogonalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open scoped ComplexConjugate
open Outer Outer.Start

include hw in
theorem jet_symmetric (σ : ℝ) (X : Bloc) (hj : j ≤ F.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), ∀ f g : UnitTorusDomain,
      ⟪inputJet h σ X j z f,(g:UnitTorusL2)⟫_ℂ = ⟪(f:UnitTorusL2),inputJet h σ X j z g⟫_ℂ := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  let l := X.1
  obtain ⟨t,r,ht,ht',hr,ha⟩ := angular_ray hw v l
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (r k).val) (fun _ => r₀.val) r₀.val l := by
    rw [show (fun k => (r k).val) = (fun k => r₀.val + t k • l) from funext hr]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have hb : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,show v.1 = 0 from rfl]
  let d := fun k z => (t k)⁻¹ • ((F.pinned (r k)).potentialAt j (a k) z -
    (F.pinned r₀).potentialAt j w z)
  have hy : ∀ᵐ z ∂(ν₀).restrict (h.safe j), Tendsto (fun k => d k z) atTop
      (𝓝 (h.velocity v z (h.shapeJet φ ψ v l z) j)) := by
    filter_upwards [ae_restrict_of_ae (shape_velocity (rᵦ := fun _ => r₀)
      h ha (fun _ => h) he (fun _ => rfl) hc hb hj),ae_restrict_mem (h.safe_meas hj)] with z hz hs
    exact (hz hs).vel
  filter_upwards [hy] with z hz
  intro f g
  have hl (u : UnitTorusL2) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).continuous.continuousAt.tendsto.comp hz
  have h₁ := (hl f).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=(g:UnitTorusL2)))
  have h₂ := (tendsto_const_nhds (x:=(f:UnitTorusL2))).inner (𝕜:=ℂ) (hl g)
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [d,Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    inner_sub_left,inner_sub_right,h.symmetric_velocity,(ha n).symmetric_velocity]


private theorem moved_eval (ν : Measure ((ℕ → Ω) × (ℕ → Ω))) {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω}
    (ha : MeasurePreserving a ν (ν₀)) {F : (ℕ → Ω) → UnitTorusOperator}
    (hi : Integrable F (ν₀)) (f : UnitTorusL2) :
    (∫ z, F z ∂ν₀) f = ∫ z, F (a z) f ∂ν := by
  have hb : Integrable (fun z => F (a z)) ν := (ha.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← ContinuousLinearMap.integral_apply hb f,
    ← integral_map ha.measurable.aemeasurable
      (show AEStronglyMeasurable F (ν.map a) by rw [ha.map_eq];exact hi.aestronglyMeasurable),
    ha.map_eq]


theorem entrance_shift (hm : MovingProbes m)
    (hj : j ≤ endIndex) (X : Bloc) (x : UnitTorus) (f : UnitTorusL2) :
    seedEntry board hj X (torusTranslationIsometry x f) =
      torusTranslationIsometry x (seedEntry board hj X f) := by
  let p := (stage).scheduled board.fit board.small hj
  let v := arcDirectionAt (rₓ) w.2.1.2.1 X
  let k := (indices j)
  let Y := ((stageRoom).safe k).indicator (fun z => physicalMap p (stageRoom) (rₓ) z X)
  let T := (torusTranslationIsometry x).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : Integrable Y (ν₀) := (integrable_indicator_iff ((stageRoom).safe_meas p.bound)).mpr
    (finite_physical p (stageRoom) board.room (rₓ) X)
  obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
  have hv : Integrable (fun z => Y z.1 f) π.law :=
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 f).integrable_comp ((π.left.integrable_comp hi.aestronglyMeasurable).mpr hi))
  have he : seedEntry board hj X = ∫ z, Y z ∂ν₀ :=
    (integral_indicator ((stageRoom).safe_meas p.bound)).symm
  rw [he,moved_eval π.law π.right hi (torusTranslationIsometry x f),moved_eval π.law π.left hi f]
  change _ = T (∫ z, Y z.1 f ∂π.law)
  rw [← T.integral_comp_comm hv]
  apply integral_congr_ae
  filter_upwards [(stageRoom).moved_data π,coupled_input board π hm p.bound (rₓ) X] with z hz hν
  have hs := hz.safe hm k
  by_cases hu : z.1 ∈ (stageRoom).safe k
  · unfold Y
    rw [indicator_of_mem hu,indicator_of_mem (hs.mpr hu)]
    exact sandwich_move ((stageRoom).contact p.bound p.arc) z.1 z.2 v.2.1 x
      (hz.inverse hm p.bound p.arc) hν f
  simp only [Y,indicator_of_not_mem hu,indicator_of_not_mem (mt hs.mp hu),
    ContinuousLinearMap.zero_apply,map_zero]

theorem physical_symmetric (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (σ : ℝ) (X : Bloc)
    (f g : UnitTorusL2) :
    ⟪expected p h σ X f,g⟫_ℂ = ⟪f,expected p h σ X g⟫_ℂ := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have hi := finite_physical p h hw σ X
  have he (u : UnitTorusL2) :
      Integrable (fun z => physicalMap p h σ z X u) ((ν₀).restrict (h.safe (k₀))) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).integrable_comp hi
  rw [← inner_conj_symm,ShapeGauges.expected,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply hi,← integral_inner (he f),← integral_inner (he g),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [jet_symmetric h hw σ X p.bound] with z hz
  rw [inner_conj_symm]
  exact sandwich_symmetric (h.contact p.bound p.arc) z v.2.1 hz f g

local notation "e" => torusOperatorMode 1

theorem physical_even (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (σ : ℝ) (X : Bloc) (k : Grid 4) :
    ⟪e (-k),expected p h σ X (e (-k))⟫_ℂ = ⟪e k,expected p h σ X (e k)⟫_ℂ := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have hi := finite_physical p h hw σ X
  have he (u : UnitTorusL2) :
      Integrable (fun z => physicalMap p h σ z X u) ((ν₀).restrict (h.safe (k₀))) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).integrable_comp hi
  rw [ShapeGauges.expected,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply hi,← integral_inner (he (e (-k))),← integral_inner (he (e k))]
  apply integral_congr_ae
  filter_upwards [jet_symmetric h hw σ X p.bound] with z hz
  have hr : PreservesReal (physicalMap p h σ z X) := by
    refine sandwich_real (h.contact p.bound p.arc) z v.2.1 (h.real_inverse p.bound p.arc z)
      (D := inputJet h σ X (k₀) z) (input_real h σ X z (k₀))
  rw [← unitTorusL2Conjugation_mode,← hr,inner_unitTorusL2Conjugation,inner_conj_symm]
  exact sandwich_symmetric (h.contact p.bound p.arc) z v.2.1 hz _ _


theorem projectedShift_eq (hm : MovingProbes m) (hj : j ≤ endIndex) (X : Bloc) :
    projectedShift board hj X = 0 := by
  let p := (stage).scheduled board.fit board.small hj
  exact sub_eq_zero.mpr (Reading.diagonalize_real (entrance_shift board hm hj X)
    (physical_symmetric p (stageRoom) board.room (rₓ) X) (physical_even p (stageRoom) board.room (rₓ) X))

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end