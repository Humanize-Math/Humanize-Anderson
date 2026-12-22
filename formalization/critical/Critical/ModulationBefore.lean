import Critical.ModulationLayer
import Critical.BornPoint

/-! A microscopic observation in the admissible window comes
strictly before the final layer. Thus the finite propagation
bound on the reconstructed tape applies at this index. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance modBeforeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modBeforeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

include hd in
theorem before_last (hn : 1 ≤ N)
    (hx : (RealAxis.HeatSymbol.time u.s)^2/p.i.ε^4 ≤ N^(1/8:ℝ)) :
    u.k < r.k := by
  by_contra he
  have he' : u.k = r.k := le_antisymm u.stop (le_of_not_gt he)
  have hl := u.before
  rw [he',r.stop] at hl
  have h₀ : Real.exp N = 1/p.i.ε := by
    exact (congrArg Real.exp p.size.length.symm).trans (Real.exp_log (one_div_pos.mpr p.i.positive))
  have hp := zero_lt_one.trans_le hn
  have hb : β ≤ 1/8 := hd.trans q.small
  have hh : N < (Real.exp (-2*β*N))^2/p.i.ε^4 := by
    calc
      _ < Real.exp N := by linarith only [Real.add_one_le_exp N]
      _ ≤ Real.exp (2*(-2*β*N)+4*N) := Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul_of_nonneg_right hb hp.le,hp])
      _ = _ := by
        rw [Real.exp_add,show 2*(-2*β*N) = (2:ℕ)*(-2*β*N) by norm_num,
          show (4:ℝ)*N = (4:ℕ)*N by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,h₀,
          div_pow,one_pow,mul_one_div]
  have hu : N^(1/8:ℝ) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/8:ℝ) ≤ 1)
  exact (not_lt_of_ge (hx.trans hu)) (hh.trans_le
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hl 2) (by positivity)))

theorem reached_inside (hj : u.k < r.k) (z : ℕ → Ω) (x : UnitTorus) (f : H)
    (hf : Inside f x (Real.sqrt (RealAxis.HeatSymbol.time u.s))) :
    Inside ((m.reached W φ q p r h u.k).start.V z f) x
      (2*Real.sqrt (RealAxis.HeatSymbol.time u.s)) := by
  let a := Readout.reference p
  let v := restore W z
  let t := m.data W φ p.i r u.k v
  have hh : (m.startAt p.i r B p.c p.kinetic a h.good.2.1.1 u.k u.k).V t =
      (m.reached W φ q p r h u.k).start.V z := by
    unfold t
    generalize u.k = j
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c p.kinetic a h.good.2.1.1 (k+1)
        v k (Nat.le_succ k) (fun _ => true)
  rw [← hh,two_mul]
  exact Alarm.propagate p.i m r B p.c p.kinetic a h.good.2.1.1 u.k
    (Real.sqrt_nonneg _) hj (Real.sqrt_le_sqrt u.before) t hf

end Critical.Shield.Method
