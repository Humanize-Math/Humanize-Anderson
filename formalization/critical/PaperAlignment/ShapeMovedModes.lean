import PaperAlignment.ShapeMovedBinding
import Critical.AnnulusFreeCovariance
import Critical.AnnulusFreeCompensation
import Critical.AnnulusFreeDirections

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedModesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedModesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedModesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical



open FreeSum LinearFlow TwoLoop.Physical

theorem row_identity (hj : j < endIndex) (X : Bloc) (ha : 1 ≤ A) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : C₁,
    Integrable (fun z => board.rowFunctional hj.le z (rowGradient board hj X t i z)) ν₀ ∧
    Integrable (fun z => rowValue board hj X t i z * board.rowPotential hj.le z) ν₀ ∧
    (∫ z, board.rowFunctional hj.le z (rowGradient board hj X t i z) ∂ν₀) =
      ∫ z, rowValue board hj X t i z * board.rowPotential hj.le z ∂ν₀ := by
  let p := (stage).scheduled board.fit board.small hj.le
  let a := shapeMotion board (k:=j+1) hj X
  obtain ⟨e⟩ := a.swirls ha
  have he : level (stage) N τ j ≤ endLevel := (stage).grid.first_le ((board.radius_upper hj.le).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact ((stage).endShot board.fit board.small).arc.2))
  have hr := e.at_mode p he
  filter_upwards [hr] with t ht
  intro i
  let u : Lattice.Step (L₁) := fun _ => (false,⟨0,(board.grids (k:=j+1) hj).annulus⟩)
  let k := FreeSum.finalLink (lag) i u
  have hk : k ∈ a.perturb.active t := by
    change k ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht k hk
  unfold rowFunctional rowPotential
  simp only [ContinuousLinearMap.neg_apply,mul_neg,integral_neg]
  exact ⟨h₁.neg,h₂.neg,congrArg Neg.neg h₃⟩


theorem row_identities (hj : j < endIndex) (X : Bloc) (ha : 1 ≤ A) [NeZero (ord)] :
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ b : Response (ν₀) (ord) (D₀),
        b.Y = (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) * rowValue board hj X t i z) →
        b.primitive = (fun i z => (-normalization A (rₓ) w.2.1.2.1 X) • rowGradient board hj X t i z) →
        b.Identities (board.rowPotential hj.le) (board.rowFunctional hj.le) := by
  filter_upwards [row_identity board hj X ha] with t ht
  intro b hY hP
  constructor
  · intro i
    simp only [hP,map_smul,smul_eq_mul]
    exact (ht i).1.const_mul _
  · intro i
    simp only [hY,mul_assoc]
    exact (ht i).2.1.const_mul _
  intro i
  simp only [hY,hP,map_smul,smul_eq_mul,mul_assoc,integral_const_mul,(ht i).2.2]






open FreeSum LinearFlow TwoLoop.Physical

def rowVelocity (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :=
  obs 0 (physicalMap ((stage).scheduled board.fit board.small hj) (stageRoom) (rₓ) z X)

def centeredForward (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :=
  ((stageRoom).safe (level (stage) N τ j)).indicator (rowVelocity board hj X) z -
    ∫ u in (stageRoom).safe (level (stage) N τ j), rowVelocity board hj X u ∂ν₀

theorem centeredForward_integral (hj : j ≤ endIndex) (X : Bloc) :
    Integrable (fun z => centeredForward board hj X z * board.rowPotential hj z) ν₀ ∧
    -(d₀).rows.b j X = 2*∫ z, centeredForward board hj X z * board.rowPotential hj z ∂ν₀ := by
  let a := board.site hj
  let p := (stage).scheduled board.fit board.small hj
  let E := (stageRoom).safe (level (stage) N τ j)
  let V := Tangent.Match.constantMode a
  let S := rowVelocity board hj X
  have he : MeasurableSet E := (stageRoom).safe_meas p.bound
  have hS : IntegrableOn S E (ν₀) :=
    (obs 0).integrable_comp (finite_physical p (stageRoom) board.room (rₓ) X)
  have hW : IntegrableOn (fun z => V z * S z) E (ν₀) :=
    Tangent.Match.mixed (T:=physicalMap p (stageRoom) (rₓ)) (μ:=(ν₀).restrict E)
      a (div_nonneg q.setup.bound (stage).startTime_pos.le)
      (fun z => (stageRoom).bounded p.bound (restore W z)) (finite_physical p (stageRoom) board.room (rₓ)) X
  obtain ⟨hm,K,hK⟩ := Tangent.Match.constant_bound a
    (div_nonneg q.setup.bound (stage).startTime_pos.le)
    (fun z => (stageRoom).bounded p.bound (restore W z))
  have hV : Integrable V ν₀ :=
    (integrable_const K).mono' hm.aestronglyMeasurable (.of_forall hK)
  let M := ∫ z in E, S z ∂ν₀
  have hx : (fun z => centeredForward board hj X z * board.rowPotential hj z) =
      fun z => -(E.indicator (fun t => V t * S t) z - M * V z) := by
    funext z
    have hz : board.rowPotential hj z = -V z := congrArg Neg.neg (p.mode_eq 0 (stageRoom) z)
    rw [hz]
    change (E.indicator S z-M)* -V z = _
    by_cases h : z ∈ E <;> simp [h]
    ring
  rw [hx]
  have hi := (integrable_indicator_iff he).mpr hW
  refine ⟨(hi.sub (hV.const_mul _)).neg,?_⟩
  have hb : (d₀).rows.b j X = varianceRow p (stageRoom) board.room (rₓ) X := by
    change varianceRow ((stage).scheduled board.fit board.small (min_le_right j (endIndex)))
      (stageRoom) board.room (rₓ) X = _
    simp only [min_eq_left hj]
  rw [hb,varianceRow_eq]
  change -(2*∫ z in E, (V z - ∫ u, V u ∂ν₀) * S z ∂ν₀) = _
  simp only [sub_mul]
  rw [integral_neg,integral_sub hi (hV.const_mul M),integral_indicator he,
    integral_sub hW (hS.const_mul _),integral_const_mul,integral_const_mul]
  unfold M
  ring






open FreeSum LinearFlow TwoLoop.Physical
def centeredCurrent (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :=
  centeredForward board hj X z - ((stage).scheduled board.fit board.small hj).modeFunctional (stageRoom) 0 z
    ((-fedValue board hj X (level (stage) N τ j) z))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem centered_cancellation {μ : Measure (ℕ → Ω)} {V Q : (ℕ → Ω) → ℝ}
    (h₁ : Integrable Q μ ∧ ∫ z, Q z ∂μ = 0)
    (h₂ : Integrable (fun z => (V z - ∫ u, V u ∂μ) * Q z) μ ∧
      (∫ z, (V z - ∫ u, V u ∂μ) * Q z ∂μ) = 0) (c : ℝ) :
    Integrable (fun z => c * Q z * -V z) μ ∧ (∫ z, c * Q z * -V z ∂μ) = 0 := by
  let m₀ := ∫ u, V u ∂μ
  have e : (fun z => c * Q z * -V z) =
      fun z => -c * ((V z - m₀)*Q z + m₀*Q z) := by funext z;ring
  rw [e]
  refine ⟨(h₂.1.add (h₁.1.const_mul m₀)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h₂.1 (h₁.1.const_mul m₀),
    integral_const_mul,h₁.2,h₂.2]
  ring

theorem centeredCurrent_integral (hj : j ≤ endIndex) (X : Bloc)
    (hb : board.RowBudget) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ N) :
    Integrable (fun z => centeredCurrent board hj X z * board.rowPotential hj z) ν₀ ∧
    -(d₀).rows.b j X = 2*∫ z, centeredCurrent board hj X z * board.rowPotential hj z ∂ν₀ := by
  let p := (stage).scheduled board.fit board.small hj
  let a := shapeMotion board hj X
  have he : level (stage) N τ j ≤ endLevel := (stage).grid.first_le ((board.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact ((stage).endShot board.fit board.small).arc.2))
  obtain ⟨e⟩ := a.swirls (board.fit.positive.le.trans board.fit.low)
  have hr : p.Transport (stageRoom) (a.response (level (stage) N τ j)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨b,hk,hc⟩ := hr.thermal hT (board.fit.price_bottom hn hj)
  have h₁ := (hk 0 (Or.inl rfl)).cancel
  have h₂ := hc.cancel
  simp only [Shot.centeredProbe,ContinuousLinearMap.smul_apply,smul_eq_mul] at h₂
  let c := (-normalization A (rₓ) w.2.1.2.1 X)
  have h₃ := centered_cancellation (V:=p.observedMode 0 w) h₁ h₂ c
  obtain ⟨h₄,h₅⟩ := centeredForward_integral board hj X
  have hU (z : ℕ → Ω) :
      (-fedValue board hj X (level (stage) N τ j) z) = c • a.response (level (stage) N τ j) z := by
    unfold c
    rw [neg_smul]; rfl
  have h₆ : (fun z => centeredCurrent board hj X z * board.rowPotential hj z) =
      fun z => centeredForward board hj X z * board.rowPotential hj z -
        c * p.modeFunctional (stageRoom) 0 z (a.response (level (stage) N τ j) z) *
          -(p.observedMode 0 w z) := by
    funext z
    rw [centeredCurrent,hU,map_smul,smul_eq_mul,sub_mul]
    rfl
  rw [h₆]
  refine ⟨h₄.sub h₃.1,?_⟩
  rw [integral_sub h₄ h₃.1,h₃.2,sub_zero,h₅]






open FreeSum LinearFlow TwoLoop.Physical
theorem centeredCurrent_zero (hj : j ≤ endIndex) (X : Bloc)
    (hb : board.RowBudget) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ N) :
    Integrable (centeredCurrent board hj X) ν₀ ∧
      (∫ z, centeredCurrent board hj X z ∂ν₀) = 0 := by
  let p := (stage).scheduled board.fit board.small hj
  let a := shapeMotion board hj X
  have he : level (stage) N τ j ≤ endLevel := (stage).grid.first_le ((board.radius_upper hj).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact ((stage).endShot board.fit board.small).arc.2))
  obtain ⟨e⟩ := a.swirls (board.fit.positive.le.trans board.fit.low)
  have hr : p.Transport (stageRoom) (a.response (level (stage) N τ j)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨b,hk,_⟩ := hr.thermal hT (board.fit.price_bottom hn hj)
  have h₁ := (hk 0 (Or.inl rfl)).cancel

  let c := (-normalization A (rₓ) w.2.1.2.1 X)
  have hU (z : ℕ → Ω) :
      (-fedValue board hj X (level (stage) N τ j) z) = c • a.response (level (stage) N τ j) z := by
    unfold c
    rw [neg_smul]; rfl
  let V := fun z => p.modeFunctional (stageRoom) 0 z (a.response (level (stage) N τ j) z)
  have heq : centeredCurrent board hj X = fun z => centeredForward board hj X z - c * V z := by
    funext z
    rw [centeredCurrent,hU,map_smul,smul_eq_mul]
  let E := (stageRoom).safe (level (stage) N τ j)
  let Y := rowVelocity board hj X
  have hm : MeasurableSet E := (stageRoom).safe_meas p.bound
  have hy : IntegrableOn Y E (ν₀) :=
    (obs 0).integrable_comp (finite_physical p (stageRoom) board.room (rₓ) X)
  have hi := (integrable_indicator_iff hm).mpr hy
  have hx : Integrable (centeredForward board hj X) ν₀ := hi.sub (integrable_const _)
  have hz : (∫ z, centeredForward board hj X z ∂ν₀) = 0 := by
    change (∫ z, E.indicator Y z - (∫ t in E, Y t ∂ν₀) ∂ν₀) = 0
    rw [integral_sub hi (integrable_const _),integral_indicator hm,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self]
  have hv : Integrable V ν₀ ∧ (∫ z, V z ∂ν₀) = 0 := h₁
  rw [heq]
  refine ⟨hx.sub (hv.1.const_mul _),?_⟩
  rw [integral_sub hx (hv.1.const_mul c),integral_const_mul,hv.2,hz,mul_zero,sub_zero]






open FreeSum LinearFlow TwoLoop.Physical
def rowDirection (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) : Op :=
  let p := (stage).scheduled board.fit board.small hj
  let Z := fun t => physicalMap p (stageRoom) (rₓ) t X
  let E := (stageRoom).safe (level (stage) N τ j)
  E.indicator Z z - (∫ t in E, Z t ∂ν₀) +
    rowArm (board.site hj) z ((-fedValue board hj X (level (stage) N τ j) z))

theorem rowDirection_entry (hj : j ≤ endIndex) (X : Bloc) (z : ℕ → Ω) :
    centeredCurrent board hj X z = View.constantEntry (rowDirection board hj X z) := by
  let p := (stage).scheduled board.fit board.small hj
  let Z := fun t => physicalMap p (stageRoom) (rₓ) t X
  let E := (stageRoom).safe (level (stage) N τ j)
  let Y := (-fedValue board hj X (level (stage) N τ j) z)
  have hi : IntegrableOn Z E (ν₀) := finite_physical p (stageRoom) board.room (rₓ) X
  have he : obs 0 (E.indicator Z z) = E.indicator (rowVelocity board hj X) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem hz]; rfl
    · rw [indicator_of_not_mem hz,indicator_of_not_mem hz,map_zero]
  change centeredForward board hj X z - p.modeFunctional (stageRoom) 0 z Y =
    obs 0 (E.indicator Z z - (∫ t in E, Z t ∂ν₀) + rowArm (board.site hj) z Y)
  rw [sub_eq_add_neg, board.negative_mode hj z Y, map_add,map_sub,he,
    ← (obs 0).integral_comp_comm hi]
  rfl



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end