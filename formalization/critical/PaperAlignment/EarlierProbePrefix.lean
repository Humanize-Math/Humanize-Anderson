import PaperAlignment.EarlierProbeIteration
import PaperAlignment.EarlierSample

/-! One fixed active set controls every shorter prefix of the same chain. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbePrefixUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {Q U : ℕ → C(UnitTorus,ℝ)} {V : Input}

theorem simultaneousCharges.prefix {l j k : ℕ}
    (h : simultaneousCharges s x y (Finset.Ico l k) H Q U)
    (hj : j ≤ k) (hR : R ≤ A^3*Real.exp y) :
    innerCharge s x R (Finset.Ico l j) Q U =
      innerCharge s x R ((Finset.Ico l k ∩ H) ∩ Finset.range j) Q U := by
  let a := fun i => priceAt s i * earlierPeak x (R/5+Real.sqrt (s.grid.t (i+1))) (U i-Q i)
  have hn (i) : 0 ≤ a i :=
    mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) (earlierPeak_above _ _ _).1
  let J := Finset.Ico l k ∩ H
  have he : ∑ i ∈ Finset.Ico l k, a i = ∑ i ∈ J, a i := h R hR
  have hs : J ⊆ Finset.Ico l k := Finset.inter_subset_left
  have hz : ∑ i ∈ Finset.Ico l k \ J, a i = 0 := by
    have hh := Finset.sum_sdiff hs (f:=a)
    rw [he] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  unfold innerCharge
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    have h₁ := Finset.mem_inter.mp hi
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hs h₁.1)).1,Finset.mem_range.mp h₁.2⟩
  intro i hi hni
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  have hi' : i ∈ Finset.Ico l k \ J :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨h₁,h₂.trans_le hj⟩,fun h => hni
      (Finset.mem_inter.mpr ⟨h,Finset.mem_range.mpr h₂⟩)⟩
  exact le_antisymm ((Finset.single_le_sum (f:=a) (fun i _ => hn i) hi').trans_eq hz) (hn i)

theorem earlier_jet_prefix
    (h : simultaneousCharges s x y (Finset.Ico 0 (obs)) H (d.firstInsert V z) (d.firstInsert V z'))
    (hj : j ≤ s.grid.firstFace y) (hR : R ≤ A^3*Real.exp y)
    (hT : EarlierOn x R ((h₀).initialJet V s.surface z' - (h₀).initialJet V s.surface z) 0) :
    EarlierOn x R ((h₀).jet V s.surface j z' - (h₀).jet V s.surface j z)
      (innerCharge s x R ((Finset.Ico 0 (obs) ∩ H) ∩ Finset.range j) (d.firstInsert V z) (d.firstInsert V z')) := by
  have ha (u : ℕ → Ω) : (h₀).jet V s.surface j u = (h₀).initialJet V s.surface u +
      ∑ i ∈ Finset.Ico 0 j, s.update i (d.firstInsert V u i) := by
    let T := fun i => (h₀).jet V s.surface i u
    have hh : (h₀).Follows u V T 0 j := fun _ _ => rfl
    exact sub_eq_iff_eq_add'.mp ((h₀).charges u V T hh (Nat.zero_le j) le_rfl)
  rw [ha z',ha z,add_sub_add_comm,← h.prefix hj hR]
  have hh := hT.plus (innerCharge_test (s:=s)
    (Q:=d.firstInsert V z) (U:=d.firstInsert V z') (D:=Finset.Ico 0 j))
  rw [zero_add] at hh
  exact hh

end Board
end Gauge
end Critical.Shield.Method.Vary