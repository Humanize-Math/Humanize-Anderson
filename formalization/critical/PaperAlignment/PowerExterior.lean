import Critical.AnnulusFreeCrudeJump
import Critical.AnnulusFreeCrudeCells

/-! Exterior Cameron–Martin directions. A measurable cell partition
allows the support to be the entire exterior of the prescribed ball. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance powerExteriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance powerExteriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}
variable {h}

theorem LocalJump.exterior (hh : h.LocalJump n k z a κ r G) (hr : 0 < r)
    (hu : r ≤ 1) (hk : 0 < κ) (hg : 0 ≤ G)
    (p : Atom) (M : ℝ) (u : Directions n) (hs : ∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) :
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖)) := by
  obtain ⟨b⟩ := Seed.cover hr
  have hb (j : Fin b.n) (_ : j ∈ Finset.univ) (i : Fin n) :
      Supported (crudeCell b j u i) (closedBall (b.center j) (2*r)) := by
    filter_upwards [crudeCell_supported b j u i] with y hy hn
    exact hy fun hy' => hn (Metric.closedBall_subset_closedBall (by linarith only [hr]) hy')
  refine (hh.parts p Finset.univ b.center (fun j => crudeCell b j u) u
    (crudeCell_sum b u) hb).trans (mul_le_mul_of_nonneg_left ?_ hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (crudeCell_weight b hr hu (half_pos hk) p.1)
    (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hn : dist (b.center j) p.1 < M*r-r
  · have hz : crudeCell b j u = 0 := by
      apply crudeCell_zero
      intro i
      filter_upwards [hs i] with y hy hmem
      apply hy
      intro hy'
      apply hy'
      exact mem_ball.mpr ((dist_triangle y (b.center j) p.1).trans_lt
        (by linarith only [hn,mem_closedBall.mp hmem]))
    rw [hz,norm_zero,mul_zero]
    positivity
  have hdist : M-1 ≤ dist (b.center j) p.1/r :=
    (le_div_iff₀ hr).mpr (by linarith only [le_of_not_gt hn])
  rw [← Real.exp_add,← mul_assoc,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hdist hk.le]))
    (crudeCell_norm b j u) (norm_nonneg _) (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary

