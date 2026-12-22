import Critical.SpatialRestartRelayShelter
import Critical.TransitHeatQuiet
import Critical.AnnulusBallRadius
import Critical.AnnulusFrozenDiscount
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}

open Metric
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shelter_conditional {i : ℕ} (hj : j ≤ endIndex)
    (hc : (h₀).RawCells (ind j) χ c)
    (x y : UnitTorus) {D₀ : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (closedBall y ρ)).space] D₀)
    (hr : ∀ l < ind j, ind i ≤ l → max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1)))
    (hu : ∀ l < ind j, ind i ≤ l → rad j ≤ A^18*Real.sqrt (s.grid.t (l+1))) :
    (ν₀).real ((((h₀).safe (ind j)) \ d.shelter i j x) ∩ D₀) ≤
      (ind j:ℝ)*((2*(A^(18+3:ℕ)+2)+1)^4*(Real.exp (-χ*A)*(ν₀).real D₀ + Real.exp (-c*A))) := by
  let g := (h₀)
  have hk := (d.level_open hj).le
  let τ := Real.exp (-χ*A)*(ν₀).real D₀ + Real.exp (-c*A)
  have hp : 0 ≤ τ := add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (Real.exp_pos _).le
  let M₀ := A^(18+3:ℕ)+2
  have ha₀ := s.pos
  have hM : 0 < M₀ := by unfold M₀; positivity
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun a : Fin (p l).n => x ∈ ball ((p l).center a) (M₀*r l))
  let U (l : ℕ) := if ind i ≤ l then ⋃ a ∈ I₀ l, (g.alarmCell l a ∩ D₀) else ∅
  refine le_trans (b := (ν₀).real (⋃ l ∈ Finset.range (ind j), U l)) (measureReal_mono ?_) ?_
  · rintro z ⟨⟨hs,hz⟩,hD⟩
    by_contra hn
    apply hz
    refine ⟨hs,?_⟩
    intro l hl u hy
    obtain ⟨hi,hl'⟩ := Finset.mem_Ico.mp hl
    by_contra ht'
    apply hn
    apply Set.mem_biUnion (Finset.mem_range.mpr hl')
    unfold U
    rw [if_pos (show ind i ≤ l from hi)]
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((p l).label u),?_⟩) ⟨?_,hD⟩
    · have h₀' : 0 < r l := Real.sqrt_pos.mpr (s.grid.pos _)
      have h₂ : rad j ≤ A^18*r l := hu l hl' hi
      have h₃ : A^3*rad j ≤ A^(18+3:ℕ)*r l := by
        rw [pow_add,mul_comm (A^18),mul_assoc]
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
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  change _ ≤ (ind j:ℝ)*((2*M₀+1)^4*τ)
  rw [show (ind j:ℝ)*((2*M₀+1)^4*τ) = ∑ _ ∈ Finset.range (ind j), (2*M₀+1)^4*τ by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
  refine Finset.sum_le_sum fun l hl => ?_
  unfold U
  split
  next htc =>
    have ht := (Finset.mem_range.mp hl).trans_le hk
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M₀+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (g.alarmCell l i ∩ D₀) ≤ τ from ?_)).trans ?_)
    · obtain ⟨hb,hρ⟩ := max_le_iff.mp (hr l (Finset.mem_range.mp hl) htc)
      exact hc.charge (Finset.mem_range.mp hl) hb i y
        (rawInfo_mono (closedBall_subset_closedBall hρ) D₀ he)
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  rw [measureReal_empty]
  exact mul_nonneg (by positivity) hp

end Board
end Gauge
end Critical.Shield.Method.Vary
