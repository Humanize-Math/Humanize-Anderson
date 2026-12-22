import Critical.SeedPaint
import Critical.SeedTests
import Critical.ReadoutLocal

/-! Uniform cost of the number of cells. Use the actual microscopic
radius, including the integer part in its definition. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {β N L₀ B : ℝ} {i : Cutoff} {s : Setup β}

theorem cell_count (r : Mesh s N (micro L₀ B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L₀) (hb : 0 < B) (hn : N ≤ i.length) (hN : 0 ≤ N)
    (ht : 1 + Real.log (8*(L₀+B+1))/2 ≤ β*N/20) (hu : β ≤ 1) :
    ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) := by
  let t := r.t (j+1)
  have he : Real.exp (-5*i.length) ≤ t^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (micro_pos hl hb i).le (r.first _ hj) 2)
    apply (Real.log_le_log_iff (Real.exp_pos _) (sq_pos_of_pos (micro_pos hl hb i))).mp
    rw [Real.log_exp,Real.log_pow,micro,Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_exp]
    push_cast
    linarith only [Nat.floor_le i.length_pos.le,hn,ht,hN,mul_le_mul_of_nonneg_right hu hN]
  have h := r.pos (j+1)
  have h' := (r.tiles j).number (Real.sqrt_pos.mpr h)
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using r.unit (j+1) hj⟩)
  have ha := count_small h h'
  rw [show -5*i.length = -(5*i.length) by ring,Real.exp_neg] at he
  rw [← div_le_one (Real.exp_pos _),div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ha

theorem active_length (r : Mesh s N (micro L₀ B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L₀) (hb : 0 < B) (hn : N ≤ i.length) (hi : i.length ≤ 2*N)
    (ht : 1 + Real.log (8*(L₀+B+1))/2 ≤ β*N/20) {x p : ℝ}
    (hx : |x| ≤ 2*β/1000) (hp : 0 ≤ p ∧ p ≤ 1)
    (ha : p ≤ Real.exp (-(8/3)*(49/50)*i.length*
      (1+x-elapsed i (micro L₀ B i) (r.t (j+1))))) :
    ∃ q : ActiveRadius β N, q.w^2 = r.t (j+1) ∧ q.p = p ∧ q.n = i.length := by
  have tw := r.pos (j+1)
  have hw : Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  let q : ActiveRadius β N :=
    { n := i.length
      L := i.length
      x := x
      t := elapsed i (micro L₀ B i) (r.t (j+1))
      w := Real.sqrt (r.t (j+1))
      p := p
      block := ⟨hn, by linarith only [hi]⟩
      length := ⟨i.length_pos.le, by linarith⟩
      defect := hx
      radius := ⟨Real.sqrt_pos.mpr tw, hw⟩
      location := location tw hl hb ht
      probability := hp
      activation := ha }
  exact ⟨q, Real.sq_sqrt tw.le, rfl, rfl⟩

end Critical.Seed

namespace Critical.Readout.LocalPlan
variable {c : ℝ} (d : LocalPlan c)

theorem charge_ceiling : d.activity.K ≤ 6 := by
  change 4*d.s.β + d.s.β/40 + 1 ≤ 6
  linarith only [d.s.intermediate,d.upper]

theorem charge_floor : 704 ≤ d.activity.C :=
  (le_trans (by norm_num : (704:ℝ) ≤ 160000) d.large).trans (le_max_right _ _)

end Critical.Readout.LocalPlan
