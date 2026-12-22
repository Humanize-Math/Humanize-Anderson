import Critical.ClockDet
import Critical.TensorMatrix

/-! Replacing the leading reciprocal determinant by the
identity value costs a single matrix perturbation. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}

theorem det_control (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η) :
    |Real.sqrt G.det - 1| ≤ 9*η := by
  let V := G-1
  have hv : ∀ i j, |V i j| ≤ η := hG
  have hh := Endpoint.sqrt_det_remainder he hu hv
  rw [show 1+V=G by unfold V;abel] at hh
  have hl : |V.trace| ≤ 4*η := by
    refine (Finset.abs_sum_le_sum_abs (fun i => V i i) Finset.univ).trans ?_
    exact (Finset.sum_le_sum (fun i _ => hv i i)).trans_eq (by simp)
  have he' := mul_le_mul_of_nonneg_left hu he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hl,abs_le.mp hh,he',he]

theorem det_coefficient (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (hd : 0 < D) (hb : D ≤ 1) (ha : D*Real.sqrt G.det = a) :
    |a-D| ≤ 9*η := by
  rw [← ha,← mul_sub_one,abs_mul,abs_of_pos hd]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (det_control he hu hG)

theorem combine {u z v : ℝ} (he : 0 ≤ η) (hu : η ≤ 1/8)
    (ha : a ≤ 1) (hp : 0 ≤ a) (hc : |a-D| ≤ 9*η)
    (hv : |v-a*u| ≤ K) (hz : |z-v| ≤ 24*η*v) :
    |z-D*u| ≤ 4*K+33*η*|u| := by
  have hw : v ≤ K + |u| := by
    have hl := le_abs_self (a*u)
    rw [abs_mul,abs_of_nonneg hp] at hl
    linarith only [(abs_le.mp hv).2,hl,mul_le_of_le_one_left (abs_nonneg u) ha]
  have hk := (abs_nonneg _).trans hv
  have h₀ : |z-v| ≤ 3*K+24*η*|u| := by
    linarith only [hz,mul_le_mul_of_nonneg_left hw he,mul_le_mul_of_nonneg_right hu hk]
  have h₁ : |a*u-D*u| ≤ 9*η*|u| := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  refine (abs_sub_le _ v _).trans ?_
  linarith only [h₀,h₁,hv,abs_sub_le v (a*u) (D*u)]

end Critical.TwoLoop.Return
