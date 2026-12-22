import PaperAlignment.ShapeMovedShelter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedAlarmOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedAlarmSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedAlarmBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Shot.Thermal Shot.Backheat Room
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Shot Alarm.OffBall
local notation "ind" => level (stage) N τ
local notation "ℓ₀" => M*Real.log N
def RemoteAlarm (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  pdepth τ 32 < j →
  ∀ i < (j-1), j-(pdepth τ 32+1) ≤ i → rad (j-1) ≤ A^17*rad i →
  ∀ p : PT, (ℓ₀)*rad j < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*rad j →
    Capped ((ν₀).restrict (((stageRoom).safe (level (F.pinned r₀) N τ j)) \ board.shelter i j p.1)) 128
      (fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p)
      (N^(-15:ℝ)*H)

def ShelterAlarm (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
  pdepth τ 32 < j →
  ∀ i < (j-1), j-(pdepth τ 32+1) ≤ i → rad (j-1) ≤ A^17*rad i →
  ∀ x : UnitTorus, ∀ p : PT,
    Capped ((ν₀).restrict (((stageRoom).safe (level (F.pinned r₀) N τ j)) \ board.shelter i j x)) 128
      (fun z => Reading.report (board.site hj.le).positive (current board hj.le hj.le X z) p)
      (N^(-15:ℝ)*H)

theorem coupled_reports {i D : ℕ} (hj : j < endIndex) (t : UnitTorus)
    (u : Local.Lattice.Site (Tangent.Radii.order N A τ j)) (p : PT)
    (hl : pdepth τ 32 < j) (hi : i < j-1) (hlo : j-(pdepth τ 32+1) ≤ i)
    (hr : rad (j-1) ≤ A^17*rad i) (hf : ShelterBound board hj X H D c)
    (hn : 1 ≤ N) (hh : 0 ≤ H) :
    let S := (stageRoom).safe (ind j)
    let Q := board.shelter i j (t+Local.Lattice.center u)
    let F := reportDelta board hj.le hj.le X p
    2*(ν₀).real (S \ Q) ≤ Real.exp (-A/80) →
    Capped ((board.savedLaw hj t u).restrict (Q ×ˢ Q)) 128 F (N^(-80:ℝ)*H) →
    Capped ((board.savedLaw hj t u).restrict (S ×ˢ S)) 128 F
      (N^(-80:ℝ)*H + 2*(2*(N^(-1/5:ℝ)*H))) := by
  intro S Q F hbad hq
  have hs := board.room.self_of_nhds.safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hq' := board.shelter_meas i hj.le (t+Local.Lattice.center u)
  have he : N^(-80:ℝ)*H + 4*(N^(-15:ℝ)*H) ≤ N^(-80:ℝ)*H + 2*(2*(N^(-1/5:ℝ)*H)) := by
    linarith only [mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (-15:ℝ) ≤ -1/5)) hh]
  refine Capped.mono (coupled_alarm (F:=fun z => Reading.report (board.site hj.le).positive
    (current board hj.le hj.le X z) p) (board.localRead_le hj t u) hs hq' hbad hq ?_) he
  intro ν hν hτ hp
  exact hf hl i hi hlo hr _ ν hν hτ (board.shelter_cross hj t u (hs.diff hq') hp) p

theorem shelter_single (q : Plan β) (B τ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ ψ : UnitTorusMollifier} {m : Method q.setup} {N M C : ℝ}
      {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input} (board : Board (F.pinned r₀) w N τ M),
      Regime C N τ → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A τ),
      board.room.self_of_nhds.Activation (level (F.pinned r₀) N τ j) (Real.exp (-A/50)) →
      ∀ {X : Bloc} {H c : ℝ} {D : ℕ}, ShelterBound board hj X H D c →
      ShelterAlarm board hj X H := by
  filter_upwards [relay_outage q B τ Ω] with A ho
  intro P W φ ψ m N M C F r₀ w board h j hj ha X H c D hμ hj' i hi hi' hr x p
  let S := board.room.self_of_nhds.safe (level (F.pinned r₀) N τ j) \ board.shelter i j x
  have he := ho board h hj ha x
  have hm := board.shelter_failure hj.le h hj' (by omega : i ≤ j) hi' x
  refine hμ hj' i hi hi' hr x ((Seed.product P : Measure (ℕ → Ω)).restrict S)
    (Measure.restrict_mono Set.diff_subset le_rfl) ?_ (fun h => h) p
  rw [Measure.real,Measure.restrict_apply_univ]
  refine (measureReal_mono hm).trans ?_
  linarith only [he,Real.exp_pos (-A/80)]


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end