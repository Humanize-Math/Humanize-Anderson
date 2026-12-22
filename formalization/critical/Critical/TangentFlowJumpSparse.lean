import Critical.TangentFlowJumpRead
import Critical.TangentFlowJumpSlice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpSparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpSparseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open scoped ContinuousMap
open Outer.Block Outer.Start Metric
local notation "ν₁" => Seed.product P

namespace Room
variable (h : s.Room w)
local notation "r" => Real.sqrt (s.grid.t (j+1))

theorem sparse_jump (hj : j < s.grid.k) (ha : h.Activation (j+1) τ) (hp : 0 ≤ τ)
    (x : UnitTorus) :
    ∃ U : Set (ℕ → Ω), MeasurableSet U ∧ (ν₀).real U ≤ 9^4*τ ∧
      ∀ z ∉ U, ∀ y ∈ testing ((r)+(r)) x, h.mask j z y = 0 := by
  classical
  let p := s.grid.tiles j
  let F := Finset.univ.filter (fun i : Fin p.n => x ∈ ball (p.center i) (4*(r)))
  refine ⟨⋃ i ∈ F, h.alarmCell j i,
    MeasurableSet.biUnion F.countable_toSet (fun i _ =>
      m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic
        h.symbol s.rolling_good.2.1.1 j i),?_,?_⟩
  · have hu : (r) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hj).trans_eq (one_pow _).symm⟩
    have hd : (F.card:ℝ) ≤ 9^4 := by
      have hh := p.overlap (Real.sqrt_pos.mpr (s.grid.pos (j+1))) hu
        (by norm_num : (0:ℝ) < 4) x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh.trans_eq (by norm_num)
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell j i) ≤ τ from ?_)).trans ?_)
    · rw [alarmCell,m.readMask_real]
      exact ha j (Nat.lt_succ_self j) i
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  intro z hz y hy
  refine h.unmarked j z (p.label y) ?_ y rfl
  intro he
  apply hz
  refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩) he
  have hx : dist y x ≤ (r)+(r) := hy
  have hn : dist y (p.center (p.label y)) ≤ (r) := p.near y
  rw [mem_ball]
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  exact (dist_triangle x y _).trans_lt (by linarith only [hx,hn,dist_comm x y,hr])

theorem mark_jump (hj : j < s.grid.k) (ha : h.Activation (j+1) τ)
    (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^2)
    (Q : (ℕ → Ω) → C(UnitTorus,ℝ))
    (hQ : ∀ z x, h.mask j z x = 0 → Q z x = 0)
    (hh : Major (ν₁) E 2 (fun z => ‖Q z‖) C) :
    Mark (ν₁) E (r) ρ (Shot.priceAt s j*C) (fun z => s.update j (Q z)) := by
  refine ⟨hr,?_,fun z _ _ _ hf => (insert_support s j (Q z) hf).1,?_⟩
  · intro x
    obtain ⟨U,hu,hc,hv⟩ := h.sparse_jump hj ha hp x
    refine ⟨U,hu,hc.trans hr',fun z hz _ hf => (insert_support s j (Q z) hf).2 ?_⟩
    exact fun y hy => hQ z y (hv z hz y hy)
  have he : 0 ≤ Shot.priceAt s j := div_nonneg q.setup.nonneg (s.grid.pos _).le
  refine (hh.scale he).mono le_rfl (.of_forall fun z => ?_)
  exact Shot.update_norm s j _ (norm_nonneg _) (fun x => (Q z).norm_coe_le_norm x)

theorem jump_mask_norm (j : ℕ) (z : ℕ → Ω) : ‖h.mask j z‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
  rw [Real.norm_eq_abs,h.mask_eq]
  exact (abs_of_nonneg (ψ_range _).1).le.trans (ψ_range _).2

theorem mark_value (hj : j < s.grid.k) (ha : h.Activation (j+1) τ)
    (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^2) :
    Mark (ν₁) E (r) ρ (Shot.priceAt s j) (fun z => s.update j (h.mask j z)) := by
  simpa only [mul_one] using h.mark_jump (E:=E) hj ha hp hr hr' (h.mask j)
    (fun _ _ h => h) ((Major.fixed (by decide : 0 < 2) zero_le_one).mono le_rfl
      (.of_forall (h.jump_mask_norm j)))

end Room
end Gauge
end Critical.Shield.Method.Vary
