import Critical.ResidualLayer
import Critical.ModulationTape
import Critical.BornScale

/-! A fourth root of an exponentially small alarm remains
exponentially small in the logarithmic cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance rsPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsPriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

open Outer.Residual

def fourthCost (t : ℝ) :=
  (t*(2*(q.setup.potential/micro (L+1) B p.i)))^2*9*Real.sqrt (Real.sqrt (Real.exp (-β*N)))

namespace Charge
variable {q p} {S : ℝ}

theorem fourth_price (hl : 0 ≤ L+1) (hb : 0 < B) (ht : 0 < S) :
    fourthCost (B := B) q p S ≤ (S^2/p.i.ε^4)*historyFactor q (L+1) B *
      Real.exp (-(β/2/2)*N) := by
  have he : Real.sqrt (Real.sqrt (Real.exp (-β*N))) = Real.exp (-(β/2/2)*N) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_mul]
    congr 1
    ring
  have ha := q.setup.bound
  have hc := micro_pos hl hb p.i
  have hg : S*(2*(q.setup.potential/micro (L+1) B p.i)) ≤
      S/p.i.ε^2*(2*q.setup.potential*(8*(L+1+B+1)*Real.exp 2)) := by
    refine le_trans (b := S*(2*(q.setup.potential*
      (1/p.i.ε^2*(8*(L+1+B+1)*Real.exp 2))))) ?_ (le_of_eq (by ring))
    rw [← mul_one_div q.setup.potential (micro (L+1) B p.i)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (micro_compare hl hb _) ha) (by norm_num)) ht.le
  rw [fourthCost,he]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
    (by norm_num : (0:ℝ) ≤ 9)) ?_
  exact (mul_le_mul_of_nonneg_left (by norm_num : (9:ℝ) ≤ 81) (sq_nonneg _)).trans_eq (by unfold historyFactor;ring)

end Charge

include ht hp in
theorem layer_covered {j : ℕ} (hj : j < u.k)
    (he : ∀ l, (supply P).real (m.active W φ p.i r B p.c p.kinetic
      (Readout.reference p) h.good.2.1.1 j l) ≤ Real.exp (-β*N)) :
    let t := RealAxis.HeatSymbol.time u.s
    Covered (Seed.product P) (m.layerAt W φ q p r h t j)
      (fourthCost (B := B) q p t) := by
  intro t
  have hj' := hj.trans_le u.stop
  have hb (z) : ‖m.increase W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j z‖ ≤
      2*(q.setup.potential/micro (L+1) B p.i) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (m.reached_uniform W φ q p r h ht hp hj' z)
      (m.reached_uniform W φ q p r h ht hp hj'.le z))
  exact m.increase_covered W φ p.i r B p.c p.kinetic (Readout.reference p)
    h.good.2.1.1 j hj' (Real.exp_pos _).le (RealAxis.HeatSymbol.time_pos _)
    he hb

end Critical.Shield.Method
