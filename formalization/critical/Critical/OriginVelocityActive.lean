import Critical.OriginVelocityInsert

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovActiveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovActiveTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ} {r : Rules}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Metric

variable (h : s.Room w)

theorem sparse_velocity (v : Input) (hj : j ≤ s.grid.k) (ha : h.Activation j τ) (hp : 0 ≤ τ)
    (hM : 0 < M) (hc : R + 2*σ < M * Real.sqrt s.startTime)
    (hs : Real.sqrt (s.grid.t j) ≤ σ) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ j*((2*M+1)^4*τ) ∧
      ∀ z ∉ S, ∀ f, Inside f x R → h.earlierJet j v z f = 0 := by
  classical
  let r l := Real.sqrt (s.grid.t (l+1))
  let p l := s.grid.tiles l
  let I₀ (l : ℕ) := Finset.univ.filter (fun i : Fin (p l).n => x ∈ ball ((p l).center i) (M*r l))
  let U (l : ℕ) := ⋃ i ∈ I₀ l, h.alarmCell l i
  have hm (l) : MeasurableSet (U l) := by
    refine MeasurableSet.biUnion (I₀ l).countable_toSet (fun i _ => ?_)
    exact m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 l i
  refine ⟨⋃ l ∈ Finset.range j, U l,MeasurableSet.biUnion (Finset.range j).countable_toSet
    (fun l _ => hm l),?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [show (j:ℝ)*((2*M+1)^4*τ) = ∑ _ ∈ Finset.range j, (2*M+1)^4*τ by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]]
    refine Finset.sum_le_sum fun l hl => ?_
    have ht := (Finset.mem_range.mp hl).trans_le hj
    have hu : Real.sqrt (s.grid.t (l+1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ ht).trans_eq (one_pow _).symm⟩
    have hd : ((I₀ l).card:ℝ) ≤ (2*M+1)^4 := by
      have hh := (p l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1))) hu hM x
      simp only [Set.indicator,Finset.sum_boole] at hh
      exact hh
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show (ν₀).real (h.alarmCell l i) ≤ τ from ?_)).trans ?_)
    · rw [alarmCell,m.readMask_real]
      exact ha l (Finset.mem_range.mp hl) i
    · rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd hp
  · intro z hz f hf
    rw [earlierJet,ContinuousLinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l hl => (insert_support s l _ hf).2 ?_
    intro u hu
    refine h.silent l z v _ ((p l).label u) ?_ u rfl
    intro he
    apply hz
    refine Set.mem_biUnion hl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩) he)
    have h₀ := Finset.mem_range.mp hl
    have hr : r l ≤ σ := (Real.sqrt_le_sqrt (s.grid.increasing h₀ hj)).trans hs
    have hr' : Real.sqrt s.startTime ≤ r l := Real.sqrt_le_sqrt (s.grid.first _ (h₀.trans_le hj))
    have hx : dist u x ≤ R + r l := hu
    have hn : dist u ((p l).center ((p l).label u)) ≤ r l := (p l).near u
    rw [mem_ball]
    exact (dist_triangle x u _).trans_lt ((show dist x u + dist u ((p l).center ((p l).label u))
      ≤ R + 2*σ by linarith only [hx,hn,hr,dist_comm x u]).trans_lt
      (hc.trans_le (mul_le_mul_of_nonneg_left hr' hM.le)))

end Room
end Gauge
end Critical.Shield.Method.Vary

