import Critical.LoopFactor
import Critical.LoopAsymptotic

/-! Propagation of entrywise errors to the determinant coordinates.
The variance comparison uses a smaller constant than the full
clock comparison so that no lower bound on D is tacit. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open Modes
variable {G Z V H : KineticMatrix} {q D K E c b₀ τ : ℝ}

structure Margin (q D b₀ E η R : ℝ) : Prop where
  coupling : 0 < q
  radius : 1 ≤ R
  cap : E ≤ 1
  nonneg : 0 ≤ η
  small : η ≤ 1/32
  mixed : η*R ≤ E/65536
  square : q*R^2 ≤ E/16777216
  variance : D*|b₀-q| ≤ q*E/768
  leading : |d₀-D| ≤ 9*η

namespace Margin
variable (h : Margin q D b₀ E η R)
include h

theorem size : η ≤ E/65536 :=
  (le_mul_of_one_le_right h.nonneg h.radius).trans h.mixed

theorem error : 0 ≤ E := by linarith only [h.nonneg,h.size]

theorem lower : 1/64 ≤ D := by
  have hd : 1/32 ≤ d₀ := by
    unfold d₀
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith only [Real.pi_le_four,Real.pi_pos])
  linarith only [hd,h.size,h.cap,(abs_le.mp h.leading).2]

theorem mass : q/128 ≤ D*b₀ := by
  have hp := h.coupling
  have hd := h.lower
  have he := mul_le_mul_of_nonneg_left (neg_le_abs (b₀-q))
    (show 0 ≤ D by linarith only [hd])
  linarith only [he,h.variance,mul_le_mul_of_nonneg_left h.cap hp.le,
    mul_le_mul_of_nonneg_right hd hp.le,hp]

theorem quadratic :
    0 ≤ 4*q*R ∧ 4*q*R ≤ 1/32 ∧ (4*q*R)^2 ≤ E*(D*b₀)/512 := by
  have hp := h.coupling
  have hr := zero_lt_one.trans_le h.radius
  have he := h.error
  have hh : q*R ≤ q*R^2 := mul_le_mul_of_nonneg_left
    (by nlinarith only [h.radius]) hp.le
  refine ⟨by positivity,by linarith only [hh,h.square,h.cap],?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.square hp.le,
    mul_le_mul_of_nonneg_left h.mass he,mul_nonneg hp.le he]

theorem relative (hG : matrixCube G η) (hV : G*V = Z)
    (ht : ∀ i j, |H i j| ≤ R)
    (hz : ∀ i j, |Z i j-q*H i j| ≤ q*E/4096) :
    (∀ i j, |V i j| ≤ 4*q*R) ∧ |V.trace-Z.trace| ≤ 64*η*q*R := by
  have hp := h.coupling
  have hm (i j) : |Z i j| ≤ 2*q*R := by
    have hh := abs_sub_le (Z i j) (q*H i j) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos hp] at hh
    linarith only [hh,hz i j,mul_le_mul_of_nonneg_left (ht i j) hp.le,
      mul_le_mul_of_nonneg_left h.cap hp.le,mul_le_mul_of_nonneg_left h.radius hp.le,hp]
  have hv (i j) : |V i j| ≤ 4*q*R :=
    (relative_size (by linarith only [h.small]) hG hV hm i j).trans_eq (by ring)
  refine ⟨hv,?_⟩
  rw [← hV,abs_sub_comm,show 64*η*q*R = 4*(4*η*(4*q*R)) by ring]
  exact trace_cost_entry (perturb_entry hG hv)

end Margin
end Critical.TwoLoop.Return.Difference
