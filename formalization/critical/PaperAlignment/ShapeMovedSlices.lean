import PaperAlignment.ShapeMovedOrthogonal
import PaperAlignment.ShapeMovedSaved
import PaperAlignment.ShapeMovedProjected
import PaperAlignment.ShapeMovedTight
import Critical.AnnulusFreeClippedSlices

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSlicesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedSlicesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSlicesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

open Metric
theorem point_residue (hj : j < endIndex) (hr : Regime C N τ)
    (X : Bloc) (hshift : Move.projectedShift board hj.le X = 0)
    (L : Op →L[ℝ] ℝ) (G : (ℕ → Ω) → ℝ) (hg : Measurable G)
    {r : ℝ} (hh : Bound ν₀ 128 (fun z => L (Move.rowDirection board hj.le X z) - G z) r) :
    Bill (board.pointLaw (j+1)) (fun z => L (Move.readRoot board hj.le X z) - G z) r := by
  have ha := hh.mono_measure (Measure.restrict_le_self (s:=(stageRoom).safe (level (stage) N τ (j+1))))
  have he := ha.upper
  simp only [Nat.cast_ofNat] at he
  refine ⟨hh.pos,(L.continuous.measurable.comp (readRoot_strong board hj.le X).measurable).sub hg,
    le_trans ?_ he⟩
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ((stageRoom).safe_meas
    ((stage).scheduled board.fit board.small (show j+1 ≤ endIndex from hj)).bound),read_next board hj hr X] with z hz hy
  have hz' := Shot.later_safe (stageRoom) (board.level_le hj (Nat.le_succ j) hr) hz
  have heq : seedEntry board hj.le X = Reading.projected (seedEntry board hj.le X) := sub_eq_zero.mp hshift
  have hz₀ := row_state board hj.le X z
  rw [hy,hz₀,row_direction_at board hj.le X z hz',← heq]

open scoped ProbabilityTheory

theorem uncut_cells [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (hr : Regime C N τ) (hmv : MovingProbes m)
    (hn : 64 ≤ N) (hh : 0 ≤ H)
    (ht : τ ≤ 1/100000000) (hq : Shortage N τ M) (hQ : 4096 ≤ FreeSum.allowance N τ)
    (hb : board.RowBudget) (hm : Payment board) (ha : board.SafeCost)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hu : (board.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) (t : UnitTorus)
    (hs : ∀ i : C₁, SavedPair board hj X t i (N^(-1/7:ℝ)*H))
    (hw : ∀ i : C₁, clip_test board hj X t i) :
    let v := board.exactView hj hp
    let R := (d₀).rows.D j X + Sensor.reserve N H/2
    let G := uncutRead board hj X t
    Row (OffBall.regions W).completed t (256*(1+|M|)*Real.log N/(ord:ℝ))
      (FreeSum.allowance N τ*R/8) G ∧
    (∀ i, eLpNorm (fun z => G i z -
        (-normalization A (rₓ) w.2.1.2.1 X) * Move.rowValue board hj X t i z) 2 (ν₀) ≤
          ENNReal.ofReal ((N^τ)⁻¹*R)) ∧
    (∀ i, Bill (board.pointLaw (j+1)) (fun z =>
      v.cellMean (ℓ₀) t (Move.readRoot board hj.le X z) i - G i z)
      (((Sensor.reserve N H/2)/(2+4*v.envelope))/8)) := by
  intro v R G
  have hi (i : C₁) :=
    clipped_price board hj t i hb hm ha hhi hf hn hq ht hQ he (hs i) (hw i)
  have hG (i) : Measurable[board.localRead hj t i] (G i) := stronglyMeasurable_condExp.measurable
  have hG' (i) : Measurable (G i) := (hG i).mono (board.localRead_le hj t i) le_rfl
  refine ⟨⟨(hi 0).1.pos,⟨hG',?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro i
    exact (integral_condExp (board.localRead_le hj t i)).trans
      (row_direction_zero board hj.le X hb (board.cellProbe hj t i)).2
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).1.mem
  · intro i
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal (hi i).1.pos (hi i).1.upper
  · intro i
    refine (hG i).mono (board.localRead_inside hj t i ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := zero_le_one.trans hq.scale
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg M,le_abs_self M]) hlog
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).2.2.upper
  · intro i
    have hc := point_residue board hj hr X (projectedShift_eq board hmv hj.le X)
      (board.cellProbe hj t i) (G i) (hG' i) (hi i).2.1
    simp_rw [board.cellProbe_apply hj hp t i] at hc
    exact hc.mono ((point_receiver hn hh ht hQ v.envelope_nn hu).trans
      (by have he' := v.envelope_nn; have hn' := zero_lt_one.trans_le hq.large
          have hr' : 0 ≤ (Sensor.reserve N H/2)/(2+4*v.envelope) := by unfold Sensor.reserve; positivity
          change (Sensor.reserve N H/2)/(2+4*v.envelope)/2/8 ≤
            (Sensor.reserve N H/2)/(2+4*v.envelope)/8
          linarith only [hr']))


theorem cells (hj : j < endIndex) (X : Bloc)
    (ht : τ ≤ 1/100000000) (hshort : Shortage N τ M) (hM : 1 ≤ M) (hh : 0 ≤ H)
    (hs : SavedWindows board X j H)
    (hy : ∀ t : UnitTorus, ∀ i : C₁, tight_test board hj X t i)
    (hmv : MovingProbes m)
    (hr : Regime C N τ) (hb : board.RowBudget) (hn : 64 ≤ N)
    (hq : 4096 ≤ FreeSum.allowance N τ) (hm : Payment board) (ha : board.SafeCost)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hu : ∀ hp : GreenSum.Room N τ (GreenSum.roomCost β),
      (board.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) :
    CellProjection board X j H := by
  intro hp hj'
  letI := board.slice_pos hj'
  refine .of_forall fun t => ?_
  dsimp only
  intro _
  have hclip (i : C₁) : clip_test board hj' X t i := by
    obtain ⟨U,hU,hV,hZ⟩ := hy t i
    refine ⟨U,hU,hV.trans ?_,hZ⟩
    exact inv_anti₀ (zero_lt_one.trans_le hshort.large)
      (le_self_pow₀ hshort.large (by decide : (256:ℕ) ≠ 0))
  obtain ⟨h₂,h₃,h₄⟩ := uncut_cells board hj' hp hr hmv hn hh ht hshort hq hb hm ha hhi hf he (hu hp)
    t (hs hj' t) hclip
  exact ⟨uncutRead board hj' X t,h₂,h₃,fun i _ => h₄ i⟩

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end