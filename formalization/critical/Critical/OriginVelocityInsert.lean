import Critical.OriginVelocityMeasure
import Critical.OriginPointMask
import Critical.SeedPacking

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovInsertTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Shot
open scoped ContinuousMap

private theorem dual_spread {Φ : UnitTorusOperator} {y : UnitTorus} {R D : ℝ}
    (h : Screen.Spread Φ (testing D y)ᶜ (testing R y)ᶜ)
    {u : UnitTorusL2} (hu : Inside u y R) : Inside (Φ.adjoint u) y D := by
  let S := (testing D y)ᶜ
  let v := Φ.adjoint u
  let f := restrictedTorusL2 S measurableSet_closedBall.compl v
  have hf : ⇑f =ᵐ[(volume : Measure UnitTorus)] S.indicator v :=
    by unfold f; exact MemLp.coeFn_toLp _
  have hh : ⟪f,f⟫_ℂ = ⟪f,v⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf] with z hz
    by_cases h : z ∈ S <;> simp [hz,h]
  have hi := h.vanish f (by
    filter_upwards [hf] with z hz h'
    rw [hz,indicator_of_not_mem h'])
  have ht : f = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ),hh,ContinuousLinearMap.adjoint_inner_right,
      MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,hi] with z hz hz'
    by_cases h : z ∈ testing R y
    · rw [Pi.zero_apply,hz' (not_not.mpr h),inner_zero_left]
    · rw [Pi.zero_apply,hz h,inner_zero_right]
  rw [ht] at hf
  filter_upwards [hf,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz hz' h'
  rw [indicator_of_mem (show z ∈ S from h')] at hz
  exact hz.symm.trans hz'



theorem insert_support (s : Gauge W φ m B A) (l : ℕ) (Q : C(UnitTorus,ℝ))
    (hf : Inside f x R) :
    let r := Real.sqrt (s.grid.t (l+1))
    Inside (s.update l Q f) x (R+r) ∧
      ((∀ z ∈ testing (R+r) x, Q z = 0) → s.update l Q f = 0) := by
  intro r
  let t := s.grid.t (l+1)
  have ht := s.grid.pos (l+1)
  have hn := s.rolling_good.2.1.1
  let T := cutHeat ht hn
  let B₀ : Screen.Change t := ⟨_,div_pos ht (sq_pos_of_pos hn),T,_,
    Screen.multiplication_mask 0 (fun _ => ⟨le_rfl,zero_le_one⟩),24,le_rfl⟩
  let h : Screen.Truncated B₀ (⌊A⌋₊:ℝ) := ⟨rfl,_,Seed.χ_measurable _,Seed.χ_range _,
    Seed.χ_inner ht,Seed.χ_outer ht,rfl⟩
  have hw : 0 < r := Real.sqrt_pos.mpr ht
  have hs : MeasurableSet (testing R x) := measurableSet_closedBall
  have he : MeasurableSet (testing (R+r/2) x) := measurableSet_closedBall
  have hh : MeasurableSet (testing (R+r) x) := measurableSet_closedBall
  have hg : Inside (T f) x (R+r/2) := (h.spread hs he (by
    intro z hz y hy
    have hz' : R+r/2 < dist z x := lt_of_not_ge hz
    have hy' : dist y x ≤ R := hy
    change r/10 ≤ dist z y
    linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
  let V : C(UnitTorus,ℂ) := ⟨fun z => (Q z:ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  let b := torusMultiplication V (T f)
  have hb : Inside b x (R+r/2) := by
    filter_upwards [hg,torusMultiplication_coe V (T f)] with z hz hu h'
    exact hu.trans (by rw [hz h',mul_zero])
  have hv : Inside (T.adjoint b) x (R+r) := dual_spread
    (h.spread hh.compl he.compl (by
      intro z hz y hy
      have hz' : dist z x ≤ R+r/2 := not_not.mp hz
      have hy' : R+r < dist y x := lt_of_not_ge hy
      change r/10 ≤ dist z y
      linarith only [dist_triangle y z x,dist_comm z y,hz',hy',hw])) hb
  have hu : s.update l Q f = ((q.setup.M/t:ℝ):ℂ) • T.adjoint b := rfl
  rw [hu]
  refine ⟨hv.smul _,fun hh' => ?_⟩
  have h₀ : b = 0 := by
    apply Lp.ext
    filter_upwards [hg,torusMultiplication_coe V (T f),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with z hz hu' h'
    unfold b
    rw [hu',h',Pi.zero_apply]
    by_cases h₁ : z ∈ testing (R+r) x
    · change (Q z:ℂ)*_ = _
      rw [hh' z h₁,Complex.ofReal_zero,zero_mul]
    · rw [hz (fun h₂ => h₁ (Metric.closedBall_subset_closedBall
        (by linarith only [hw] : R+r/2 ≤ R+r) h₂)),mul_zero]
  rw [h₀,map_zero,smul_zero]

namespace Room
variable (h : s.Room w)

theorem travel_velocity (v : Input) (z : ℕ → Ω) (hj : j ≤ s.grid.k)
    (hs : Real.sqrt (s.grid.t j) ≤ σ) :
    Travels (h.earlierJet j v z) σ := by
  intro u r f hf
  rw [earlierJet,ContinuousLinearMap.sum_apply]
  refine Finset.sum_induction _ (fun g => Inside g u (r+σ))
    (fun _ _ hg hg' => hg.add hg') ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx _
    exact hx
  · intro l hl
    have hu := (Real.sqrt_le_sqrt (s.grid.increasing (Finset.mem_range.mp hl) hj)).trans hs
    exact (insert_support s l _ hf).1.mono (add_le_add_left hu r)

end Room
end Gauge
end Critical.Shield.Method.Vary

