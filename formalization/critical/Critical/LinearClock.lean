import Critical.LinearUniform
import Critical.LinearIntegral
import Critical.LinearJump
import Critical.LinearSize

/-!
§8, linode. Use the bootstrap on velocities first. Then integrate
the variation of the reciprocal, adding the instantaneous changes
with exactly the same weight as the two continuous remainders.
-/
noncomputable section
namespace Critical.LinearFlow
open Set
set_option maxHeartbeats 550000

def loss (C : ℝ) := 4*(amplify C)^6*C^2

namespace Path
def Y (p : Path) (j : ℕ) := variation p.d p.e (p.X j) (p.V j)

/-- Here a is the relative error, and N is the length used for
normalizing all the coordinates on the comparison segment. -/
structure Bounds (p : Path) (C N a : ℝ) : Prop where
  large : 1 ≤ C
  drift : p.d ≤ C
  inverse : 1/p.d ≤ C
  derivative : |p.e| ≤ C
  upper : p.B ≤ C*p.q
  lower : ∀ j < p.n, ∀ t ∈ Icc (p.time j) (p.time (j+1)), 1/p.b j t ≤ C/p.q
  last : 1/p.X p.n ≤ C/p.q
  duration : p.q*p.elapsed p.n ≤ C
  initial : |p.V 0| ≤ C*p.q
  remainder : p.error p.n ≤ C*p.q*a
  scale : 1/p.q ≤ C*N

namespace Bounds
variable {p : Path} {C N a : ℝ}

theorem left (h : p.Bounds C N a) {j : ℕ} (hj : j ≤ p.n) : 1/p.X j ≤ C/p.q := by
  rcases hj.eq_or_lt with rfl | hj
  · exact h.last
  · exact h.lower _ hj _ (left_mem_Icc.mpr (p.order j hj))

theorem uniform (h : p.Bounds C N a) (ha : a ≤ 1) : p.cap p.n ≤ amplify C*p.q := by
  have hc := zero_lt_one.trans_le h.large
  have hq := p.positive
  exact budget h.large h.drift h.derivative h.upper h.duration h.initial
    (h.remainder.trans (mul_le_of_le_one_right (by positivity) ha))

theorem change (h : p.Bounds C N a) (ha : a ≤ 1) {j : ℕ} (hj : j < p.n) :
    |p.Y (j+1) - p.Y j| ≤ 4*(amplify C)^6*p.cost j/p.q^2 := by
  have hK := amplify_ge h.large
  have h₀ := h.large.trans hK
  have hi := h.inverse.trans hK
  have he := h.derivative.trans hK
  have hq := p.positive
  have hv := h.uniform ha
  have hx := div_le_div_of_nonneg_right hK hq.le
  have hm := arc hj h₀ hi he
    (fun t ht => (h.lower j hj t ht).trans hx) (fun _ ht => (p.inside hj ht).trans hv)
  have ht := right_mem_Icc.mpr (p.order j hj)
  have hh := jump_bound h₀ p.drift hi he hq (p.variance j hj _ ht).1
    ((h.lower j hj _ ht).trans hx) ((p.inside hj ht).trans hv)
    (p.positive_X (j := j+1) hj) ((h.left hj).trans hx)
    ((p.at_switch hj).trans ((p.cap_mono hj le_rfl).trans hv))
  let z := variation p.d p.e (p.b j (p.time (j+1))) (p.v j (p.time (j+1)))
  change |p.Y (j+1) - z| ≤ 4*(amplify C)^6*p.jump j/p.q^2 at hh
  refine (abs_sub_le _ z _).trans ((add_le_add hh hm).trans_eq ?_)
  unfold cost
  ring

theorem integrated (h : p.Bounds C N a) (ha : a ≤ 1) :
    |p.Y p.n - p.Y 0| ≤ 4*(amplify C)^6*p.error p.n/p.q^2 := by
  rw [← Finset.sum_range_sub p.Y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j hj => h.change ha (Finset.mem_range.mp hj))).trans_eq ?_)
  rw [← Finset.sum_div,← Finset.mul_sum,error]

theorem normalized (h : p.Bounds C N a) (ha : a ≤ 1) (ha' : 0 ≤ a) :
    |p.Y p.n - p.Y 0| ≤ loss C * N * a := by
  have hq := p.positive
  have hc := zero_lt_one.trans_le h.large
  calc
    _ ≤ 4*(amplify C)^6 * (C*p.q*a) / p.q^2 :=
      (h.integrated ha).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.remainder (by positivity)) (sq_nonneg _))
    _ = (4*(amplify C)^6*C*a)*(1/p.q) := by field_simp; ring
    _ ≤ (4*(amplify C)^6*C*a)*(C*N) := mul_le_mul_of_nonneg_left h.scale (by positivity)
    _ = _ := by unfold loss; ring

end Bounds
end Path
end Critical.LinearFlow
