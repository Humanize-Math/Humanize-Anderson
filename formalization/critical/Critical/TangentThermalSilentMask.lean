import Critical.TangentThermalEnergyCell
import Critical.OriginVelocityInsert
import Critical.AnnulusFrozenInfluence
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSilentMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

open scoped ComplexConjugate
local notation "ν" => (volume : Measure UnitTorus)
variable {x x' : UnitTorus}
local notation "Dᵣ" => UnitTorusDomain

private theorem muted_cross {T : Op} {f g : Dᵣ}
    (hm : Muted T x R)
    (hf : Screen.Supported f (testing R x)) (hg : Screen.Supported g (testing R x)) :
    ⟪T (f:H₀),(g:H₀)⟫_ℂ + ⟪T (g:H₀),(f:H₀)⟫_ℂ = 0 := by
  have he := hm _ (Critical.Shield.Local.supported_add hf hg)
  rw [Submodule.coe_add,map_add,inner_add_left,inner_add_right,inner_add_right,
    hm f hf,hm g hg,zero_add,add_zero] at he
  exact he

theorem muted_pair {T : Op} {f g : Dᵣ}
    (hm : Muted T x R)
    (hf : Screen.Supported f (testing R x)) (hg : Screen.Supported g (testing R x)) :
    ⟪(f:H₀),T (g:H₀)⟫_ℂ = 0 := by
  have h₁ := muted_cross hm hf hg
  have h₂ := muted_cross hm hf (Critical.Shield.Local.supported_smul hg Complex.I)
  rw [Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_I] at h₂
  have he : (2:ℂ)*⟪T (g:H₀),(f:H₀)⟫_ℂ = 0 := by
    linear_combination h₁ + Complex.I * h₂ +
      (⟪T (g:H₀),(f:H₀)⟫_ℂ - ⟪T (f:H₀),(g:H₀)⟫_ℂ)*Complex.I_mul_I
  rw [← inner_conj_symm,(mul_eq_zero.mp he).resolve_left (by norm_num),map_zero]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem muted_distant (hl : l ≤ s.grid.k) (hr : Real.sqrt (s.grid.t l) ≤ R)
    (Q : C(UnitTorus,ℝ)) (F : ℕ → C(UnitTorus,ℝ))
    {f g : Dᵣ} (hf : Screen.Supported f (testing R x))
    (hg : Screen.Supported g (testing R x')) (hh : 4*R < dist x x') :
    ⟪(f:H₀),(perturbing Q + ∑ i ∈ Finset.range l, s.update i (F i)) (g:H₀)⟫_ℂ = 0 := by
  have hNN : 0 ≤ R := (Real.sqrt_nonneg _).trans hr
  have h₁ : Inside (f:H₀) x R := hf
  have h₂ : Inside (g:H₀) x' R := hg
  have he : Inside (perturbing Q (g:H₀)) x' R := by
    filter_upwards [h₂, torusMultiplication_coe (extendField Q) (g:H₀)] with z hz ht hy
    change torusMultiplication (extendField Q) (g:H₀) z = _
    rw [ht,hz hy,mul_zero]
  rw [ContinuousLinearMap.add_apply,inner_add_right,h₁.disjoint he (by linarith),
    zero_add,ContinuousLinearMap.sum_apply,inner_sum]
  refine Finset.sum_eq_zero fun i hi => h₁.disjoint (insert_support s i (F i) h₂).1 ?_
  have h := (Real.sqrt_le_sqrt (s.grid.increasing (Finset.mem_range.mp hi) hl)).trans hr
  linarith only [h,hh,hNN]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem silent_cross (hl : l ≤ s.grid.k) (hr : Real.sqrt (s.grid.t l) ≤ R)
    {T : Op} (hm : Muted T x' (5*R))
    (Q : C(UnitTorus,ℝ)) (F : ℕ → C(UnitTorus,ℝ))
    (ht : T = perturbing Q + ∑ i ∈ Finset.range l, s.update i (F i))
    {f g : Dᵣ} (hf : Screen.Supported f (testing R x))
    (hg : Screen.Supported g (testing R x')) :
    ⟪(f:H₀),T (g:H₀)⟫_ℂ = 0 := by
  by_cases hh : 4*R < dist x x'
  · rw [ht]
    exact muted_distant hl hr Q F hf hg hh
  have hNN : 0 ≤ R := (Real.sqrt_nonneg _).trans hr
  refine muted_pair hm ?_ ((show Inside (g:H₀) x' R from hg).mono (by linarith only [hNN]))
  filter_upwards [hf] with z hz ha
  apply hz
  intro hb
  apply ha
  change dist z x' ≤ 5*R
  exact (dist_triangle z x x').trans (by linarith only [show dist z x ≤ R from hb,hh])


end Board
end Gauge
end Critical.Shield.Method.Vary
