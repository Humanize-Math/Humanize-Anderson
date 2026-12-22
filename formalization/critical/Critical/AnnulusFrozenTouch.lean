import Critical.AnnulusBallUniform
import Critical.AnnulusBallFee
import Critical.AnnulusBallDiscount
import Critical.AnnulusFrozenLayer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTouchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
open Tangent Even Metric
variable (h : s.Room w) (l : ℕ)
local notation "r" => Real.sqrt (s.grid.t (l+1))


local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

def frozenCell (i : Fin (s.grid.tiles l).n) :=
  m.readMask W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix) s.rolling_good.2.1.1 l i

theorem frozenCell_meas (i : Fin (s.grid.tiles l).n) : MeasurableSet (h.frozenCell l i) :=
  m.readMask_meas W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix) s.rolling_good.2.1.1 l i

theorem frozenCell_eq (i : Fin (s.grid.tiles l).n) :
    h.frozenCell l i = activatedAt (s.grid.pos (l+1)) (h.frozenMask l) i := by
  ext z
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic (decisionMatrix)
    s.rolling_good.2.1.1 l i
  change restore W z ∈ m.data W φ h.data.i s.grid l ⁻¹' _ ↔ _
  rw [←he,active,Paint.active_iff,Rule.equation]
  rfl

def frozen_touch (y : UnitTorus) :=
  {z | ∃ i : Fin (s.grid.tiles l).n, y ∈ ball ((s.grid.tiles l).center i) (3*r) ∧
                                               z ∈ h.frozenCell l i}

theorem frozen_touch_measurable : MeasurableSet {z : (ℕ → Ω) × UnitTorus | z.1 ∈ h.frozen_touch l z.2} := by
  simp only [frozen_touch,mem_setOf_eq]
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun i =>
    ((show MeasurableSet (ball ((s.grid.tiles l).center i) (3*r)) from measurableSet_ball).preimage
      (measurable_snd (α:=(ℕ → Ω)))).inter
      ((h.frozenCell_meas l i).preimage measurable_fst)

theorem frozen_touch_section (y : UnitTorus) : MeasurableSet (h.frozen_touch l y) :=
  by
  rw [frozen_touch,setOf_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hy : y ∈ ball ((s.grid.tiles l).center i) (3*r)
  · simpa only [hy,true_and,setOf_mem_eq] using h.frozenCell_meas l i
  simp [hy]

theorem frozen_touched (z : ℕ → Ω) (x y : UnitTorus) (hx : h.frozenMask l z x ≠ 0)
    (hy : dist y x ≤ r) : z ∈ h.frozen_touch l y := by
  let i := (s.grid.tiles l).label x
  refine ⟨i,mem_ball.mpr ((dist_triangle y x _).trans_lt ?_),?_⟩
  · have hh : dist x ((s.grid.tiles l).center i) ≤ r := (s.grid.tiles l).near x
    linarith only [hy,hh,Real.sqrt_pos.mpr (s.grid.pos (l+1))]
  rw [h.frozenCell_eq]
  exact ⟨x,rfl,hx⟩

theorem frozen_touch_sum {p : ℕ} (hp : p ≠ 0) (hl : l < s.grid.k) (y : UnitTorus)
    {F : (ℕ → Ω) → ℝ} (hf : Measurable F) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ i, Bound ν₀ p ((h.frozenCell l i).indicator F) D) :
    Bound ν₀ p ((h.frozen_touch l y).indicator F) (7^4*D) := by
  classical
  let t := (Finset.univ : Finset (Fin (s.grid.tiles l).n)).filter
    (fun i => y ∈ ball ((s.grid.tiles l).center i) (3*r))
  have ht : (t.card:ℝ) ≤ 7^4 := by
    have hu := (s.grid.tiles l).overlap (Real.sqrt_pos.mpr (s.grid.pos (l+1)))
      (Real.sqrt_le_one.mpr (s.grid.unit _ hl)) (by norm_num : (0:ℝ) < 3) y
    simpa only [indicator,t,Finset.sum_boole,show (2:ℝ)*3+1=7 by norm_num] using hu
  let G (i : Fin (s.grid.tiles l).n) z := ‖(h.frozenCell l i).indicator F z‖
  have hh := Bound.uniform_sum (T:=G) hp t (fun i _ => (hb i).norm)
  refine (hh.mono (mul_le_mul_of_nonneg_right ht hd)).major
    (hf.indicator (h.frozen_touch_section l y)).aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : z ∈ h.frozen_touch l y
  · rw [indicator_of_mem hz,Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    obtain ⟨i,hi,hi'⟩ := hz
    refine le_trans (b:=G i z) ?_ (Finset.single_le_sum (f:=fun i => G i z)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    rw [show G i z = ‖(h.frozenCell l i).indicator F z‖ from rfl,indicator_of_mem hi']
  rw [indicator_of_not_mem hz,norm_zero]
  exact norm_nonneg _

end Room

end Gauge
end Critical.Shield.Method.Vary
