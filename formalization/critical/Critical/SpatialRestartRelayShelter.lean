import Critical.SpatialRestartReadFinish
import Critical.TangentSlotNearMix
import Critical.TangentSlotReturn
import Critical.SpatialRestartRelayQuiet
import Critical.TransitHeatQuietPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance relayShelterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance relayShelterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance relayShelterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot

open Metric
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem relay_rare (hj : j ≤ endIndex)
    (x : UnitTorus) {τ : ℝ} (ha : (h₀).Activation (indices j) τ) (hp : 0 ≤ τ)
    (o : ℕ) (hu : rad j ^2 ≤ A^o*s.grid.t i) :
    ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
      (ν₀).real E ≤ (indices j:ℝ)*((2*(A^(o+3)+2)+1)^4*τ) ∧
      ∀ z ∉ E, Rest (h₀) i (indices j) x (A^3*rad j) z := by
  let g := (h₀)
  have he := d.level_open hj
  let M₀ := A^(o+3)+2
  have ha₀ := s.pos
  have hM : 0 < M₀ := by unfold M₀; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun a : Fin (p l).n => x ∈ ball ((p l).center a) (M₀*r l))
  let U (l : ℕ) := ⋃ a ∈ I₀ l, g.alarmCell l a
  have hm (l) : MeasurableSet (U l) := by
    refine MeasurableSet.biUnion (I₀ l).countable_toSet (fun a _ => ?_)
    exact m.readMask_meas W φ g.data.i s.grid B g.data.c g.data.kinetic
      g.symbol s.rolling_good.2.1.1 l a
  refine ⟨⋃ l ∈ Finset.range (indices j), U l,MeasurableSet.biUnion
    (Finset.range (indices j)).countable_toSet (fun l _ => hm l),?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [show (indices j:ℝ)*((2*M₀+1)^4*τ) =
        ∑ _ ∈ Finset.range (indices j), (2*M₀+1)^4*τ by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
    refine Finset.sum_le_sum fun l hl => ?_
    have ht := (Finset.mem_range.mp hl).trans_le he.le
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M₀+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun a _ => show (ν₀).real (g.alarmCell l a) ≤ τ from ?_)).trans ?_)
    · rw [Room.alarmCell,m.readMask_real]
      exact ha l (Finset.mem_range.mp hl) a
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  · intro z hz l hl u hy
    obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
    by_contra ht'
    apply hz
    refine Set.mem_biUnion (Finset.mem_range.mpr hl')
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ?_)
    · have h₀' : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₁ : 1 ≤ A := by linarith only [s.large]
      have h₂ : rad j ≤ A^o*r l := by
        have h₅ : s.grid.t i ≤ (r l)^2 := by
          unfold r
          rw [Real.sq_sqrt (s.grid.pos _).le]
          exact s.grid.increasing (hi.trans (Nat.le_succ l)) (Nat.le_trans hl' he.le)
        have h₇ := mul_le_mul_of_nonneg_left h₅ (pow_nonneg ha₀.le o)
        have h₈ := mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ h₁ (n:=o))
          (by decide : (2:ℕ) ≠ 0)) (sq_nonneg (r l))
        rw [←mul_pow] at h₈
        exact le_of_sq_le_sq (hu.trans (h₇.trans h₈)) (by positivity)
      have h₃ : A^3*rad j ≤ A^(o+3)*r l := by
        rw [pow_add,mul_comm (A^o),mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg ha₀.le _)
      have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
      rw [mem_ball,dist_comm]
      rw [dist_comm u] at hn
      change dist u x ≤ A^3*rad j+r l/10 at hy
      exact (dist_triangle _ u _).trans_lt (by unfold M₀; linarith only [hy,h₀',h₃,hn])
    · have he' := m.active_eq W φ g.data.i s.grid B g.data.c g.data.kinetic g.symbol
        s.rolling_good.2.1.1 l ((p l).label u)
      apply he'.subset
      rw [active,Paint.active_iff]
      refine ⟨u,rfl,?_⟩
      rw [Rule.equation]
      exact ht'

end Board
end Gauge
end Critical.Shield.Method.Vary
