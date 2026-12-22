import PaperAlignment.EarlierOn
import PaperAlignment.EarlierInitialId
import PaperAlignment.EarlierCharge
import Critical.AnnulusFrozenClipped
import Critical.OriginTapes

/-! Local prices use only the two actual fields on each heat support. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

def earlierPeak (x : UnitTorus) (R : ℝ) (Q : Q₀) :=
  sSup (Insert.insert 0 ((fun u => |Q u|) '' testing R x))

theorem earlierPeak_above (x : UnitTorus) (R : ℝ) (Q : Q₀) :
    0 ≤ earlierPeak x R Q ∧
    ∀ u, dist u x ≤ R → |Q u| ≤ earlierPeak x R Q := by
  have hb : BddAbove (Insert.insert (0:ℝ) ((fun u => |Q u|) '' testing R x)) := by
    refine ⟨‖Q‖,?_⟩
    rintro a (rfl|⟨v,hv,rfl⟩)
    · exact norm_nonneg _
    · exact (Real.norm_eq_abs _).symm.trans_le (Q.norm_coe_le_norm v)
  exact ⟨le_csSup hb (Set.mem_insert _ _),fun u hu =>
    le_csSup hb (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩)⟩

theorem earlierPeak_le {U : Q₀} (hL : 0 ≤ L) (h : ∀ u, dist u x ≤ R → |U u| ≤ L) :
    earlierPeak x R U ≤ L := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro a (rfl|⟨u,hu,rfl⟩)
  · exact hL
  · exact h u hu

def innerCharge (s : Gauge W φ m B A) (x : UnitTorus) (R : ℝ) (D : Finset ℕ)
    (Q U : ℕ → Q₀) :=
  ∑ j ∈ D, priceAt s j * earlierPeak x (R/5+Real.sqrt (s.grid.t (j+1))) (U j-Q j)

variable {D : Finset ℕ} {Q U : ℕ → Q₀}

theorem innerCharge_nonneg : 0 ≤ innerCharge s x R D Q U :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) (earlierPeak_above _ _ _).1

theorem innerCharge_test :
    EarlierOn x R ((∑ j ∈ D, s.update j (U j)) - (∑ j ∈ D, s.update j (Q j)))
      (innerCharge s x R D Q U) := by
  intro v hv
  rw [← Finset.sum_sub_distrib,ContinuousLinearMap.sum_apply,innerCharge,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [← map_sub]
  exact Room.update_near s j _ hv (earlierPeak_above _ _ _).1 (earlierPeak_above _ _ _).2

theorem innerCharge_restrict {D' : Finset ℕ}
    (h : ∀ j ∈ D, j ∉ D' → ∀ u, dist u x ≤ R/5+Real.sqrt (s.grid.t (j+1)) →
      U j u = Q j u) :
    innerCharge s x R D Q U = innerCharge s x R (D ∩ D') Q U := by
  symm
  apply Finset.sum_subset (Finset.inter_subset_left)
  intro j hj hj'
  have hn : j ∉ D' := fun hj'' => hj' (Finset.mem_inter.mpr ⟨hj,hj''⟩)
  have he : earlierPeak x (R/5+Real.sqrt (s.grid.t (j+1))) (U j-Q j) = 0 := by
    refine le_antisymm (earlierPeak_le le_rfl ?_) (earlierPeak_above _ _ _).1
    intro u hu
    rw [ContinuousMap.sub_apply,h j hj hn u hu,sub_self,abs_zero]
  rw [he,mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary