import PaperAlignment.ShapeMovedBinding
import Critical.AnnulusFreeRowReal
import PaperAlignment.ShapeMovedRoot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedRealOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical



open scoped ComplexConjugate
open Outer Outer.Start

private theorem multiply_preserves (f : Field) (hf : ∀ x, conj (f x) = f x) :
    PreservesReal (multiplication f) := by
  intro u
  change unitTorusL2Conjugation (torusMultiplication f u) =
    torusMultiplication f (unitTorusL2Conjugation u)
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe (torusMultiplication f u),
    unitTorusL2Conjugation_coe u,torusMultiplication_coe f u,
    torusMultiplication_coe f (unitTorusL2Conjugation u)] with x hx hy hz ht
  rw [hx,hz,ht,hy,map_mul,hf]

private theorem bare_preserves (χ : UnitTorusMollifier)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (l : Cutoff) (b : ℝ) (z : Ω) : PreservesReal (freeNoise χ V l b z) := by
  have hh : PreservesReal (torusMultiplication (χ.sample V l.ε z)) :=
    multiply_preserves _ (fun x => Complex.conj_eq_iff_im.mpr (χ.sample_real V l.ε z x))
  intro u
  simp only [freeNoise,ContinuousLinearMap.smul_apply,unitTorusL2Conjugation_smul,
    Complex.conj_ofReal,hh u]

theorem input_real (σ : ℝ) (X : Bloc) (z : ℕ → Ω) (i : ℕ) :
    PreservesReal (inputJet h σ X i z) := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  induction i with
  | zero =>
    have hh : ∀ x, conj (h.noise z x) = h.noise z x := fun x =>
      Complex.conj_eq_iff_im.mpr ((segment φ ψ r₀.val r₀.property).sample_real
        (Seed.copy W 0) h.data.i.ε z x)
    have h₁ : PreservesReal (multiplication (v.2.1.1 • (1:Field) - v.2.1.2.1 • h.noise z)) := by
      refine multiply_preserves _ fun x => ?_
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
        Complex.real_smul,map_sub,map_mul,Complex.conj_ofReal,map_one,hh]
    have h₂ := bare_preserves ψ (Seed.copy W 0) h.data.i w.2.1.2.1 z
    have h₃ := bare_preserves φ (Seed.copy W 0) h.data.i w.2.1.2.1 z
    change PreservesReal (h.shapeJet φ ψ v X.1 z)
    intro f
    rw [Room.shapeJet,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,h₁ f]
    simp only [shapeSource,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,map_sub,map_smul,h₂ f,h₃ f]
  | succ i ih =>
    exact ih.add (Room.real_increment (stage) i (h.maskRate i z v (inputJet h σ X i z)))





open FreeSum
local notation "π₀" => coord (endLevel+1)

theorem row_real (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc) :
    ∀ᵐ z ∂(ν₀).restrict ((stageRoom).safe (level (stage) N τ (j+1))),
      ∀ V : D₀, PreservesReal (rowRoot board j X z + board.rowTest hj.le z V) := by
  let p := (stage).scheduled board.fit board.small hj.le
  let a := board.site hj.le
  let i := level (stage) N τ j
  let v := directionAt (rₓ) w.2.1.2.1 X
  have hi : i ≤ (stage).grid.k := p.bound
  filter_upwards [ae_restrict_of_ae ((stageRoom).joint_real (π₀) hi),
    ae_restrict_mem ((stageRoom).safe_meas ((stage).scheduled board.fit board.small (show j+1 ≤ endIndex from hj)).bound)] with z hz hs
  intro V
  have hjoint := hz ((stageRoom).safe_good (Shot.later_safe (stageRoom)
    (board.level_le hj (Nat.le_succ j) hr) hs))
  have hG : PreservesReal (a.G z) := (stageRoom).real_inverse p.bound p.arc z
  have hU : PreservesReal (fedValue board hj.le X i z) := by
    intro f
    let x := (shapeMotion board hj.le X).perturb.average volume z
    let c := normalization A (rₓ) w.2.1.2.1 X
    change unitTorusL2Conjugation ((c • ((stageRoom).jointRate (π₀) i z x)) f) =
      (c • ((stageRoom).jointRate (π₀) i z x)) (unitTorusL2Conjugation f)
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,hjoint x]
  have hD := (input_real (stageRoom) (rₓ) X z i).add hU
  have hcur : PreservesReal (physicalRow board (upperValue board) j X z) := by
    simp only [physicalRow,min_eq_left hj.le,upperValue_eq board hj.le X]
    exact Shot.sandwich_real _ _ v.2.1 hG hD
  have hroot : PreservesReal (rowRoot board j X z) := by
    intro f
    simp only [rowRoot,ContinuousLinearMap.sub_apply,map_sub,hcur _,diagonal_real _ _]
  apply hroot.add
  intro f
  change unitTorusL2Conjugation ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z ((stageRoom).jointRate (π₀) i z V (a.G z f)))) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z ((stageRoom).jointRate (π₀) i z V (a.G z (unitTorusL2Conjugation f))))
  rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hG,hjoint V,hG]



end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end