import Critical.TangentStartRegion
import Critical.OriginTouchSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovStartTapeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovStartTapeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Outer.Start Outer.Modulation Shot

theorem unmarked (j : ℕ) (z : ℕ → Ω) (i : Fin (s.grid.tiles j).n)
    (hz : z ∉ h.alarmCell j i) (x : UnitTorus) (hx : (s.grid.tiles j).label x = i) :
    h.mask j z x = 0 := by
  by_contra ht
  apply hz
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j i
  have hr : restore W z ∈ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
      h.symbol s.rolling_good.2.1.1 j i := by
    rw [active,Paint.active_iff]
    refine ⟨x,hx,?_⟩
    rw [Rule.equation]
    exact ht
  exact he.subset hr

theorem sparse_sheet (hj : j ≤ s.grid.k) (ha : h.Activation j τ) (hp : 0 ≤ τ)
    (hM : 0 < M) (hc : R + 2*σ < M * Real.sqrt s.startTime)
    (hs : Real.sqrt (s.grid.t j) ≤ σ) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ j*((2*M+1)^4*τ) ∧
      ∀ z ∉ S, ∀ f, Inside f x R → h.earlier j z f = 0 := by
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
    rw [earlier,ContinuousLinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l hl => (insert_support s l _ hf).2 ?_
    intro u hu
    refine h.unmarked l z ((p l).label u) ?_ u rfl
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

theorem prior_expansion (j : ℕ) (z : ℕ → Ω) :
    s.potentialAt j w z = s.potentialAt 0 w z + h.earlier j z := by
  induction j with
  | zero => simp [earlier]
  | succ j ih =>
    rw [h.evolve,ih]
    unfold earlier
    rw [Finset.sum_range_succ,add_assoc]

theorem restored_read (j : ℕ) (z : ℕ → Ω) :
    (h.play j j).V (h.deck j (restore W z)) = s.potentialAt j w z := by
  rw [h.potential]
  cases j with
  | zero => rfl
  | succ k =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (k+1) (restore W z) k (Nat.le_succ k) (fun _ => true)

theorem prior_size (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (z : ℕ → Ω) :
    ‖h.earlier j z‖ ≤ (q.setup.potential+1)/s.startTime := by
  have hu := (h.replay_face hj hy (h.deck j (restore W z))).1
  rw [h.restored_read] at hu
  have he : s.startTime*‖s.potentialAt 0 w z‖ ≤ 1/8 := by
    rw [← h.restored_read]
    exact h.read_clip 0 (h.deck 0 (restore W z))
  rw [show h.earlier j z = s.potentialAt j w z-s.potentialAt 0 w z by
    rw [h.prior_expansion,add_sub_cancel_left],add_div]
  refine (norm_sub_le _ _).trans (add_le_add hu ?_)
  rw [le_div_iff₀ s.startTime_pos,mul_comm]
  exact he.trans (by norm_num)

theorem prior_prepared (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (ht : (h.contact hj hy).S = σ^2) (z : ℕ → Ω) :
    Decay.Prepared ((h.contact hj hy).b.V z) σ heatCost := by
  have hu : s.grid.t j ≤ σ^2 := (s.grid.onArc hj hy).before.trans_eq ht
  have he : (h.play j j).V (h.deck j (restore W z)) = (h.contact hj hy).b.V z :=
    (h.restored_read j z).trans (h.potential j z)
  rw [← he]
  intro ψ k g hg
  exact tape_cost_closed h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j s.width s.rolling_good j hj hs hu (h.deck j (restore W z)) g hg

end Room
end Gauge
end Critical.Shield.Method.Vary
