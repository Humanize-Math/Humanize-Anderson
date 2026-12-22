import PaperAlignment.WaveProbe

/-! A deterministic bound on a two-vector interpolation test. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000


structure Priced (f : Fourier → ℝ) (M : ℝ) : Prop where
  bound : ∀ x, |f x| ≤ M
  lip : ∀ x y, |f x - f y| ≤ M * dist x y

theorem Priced.linear {f : Fourier → ℝ} {M : ℝ} (h : Priced f M) (a c : ℝ) :
    Priced (fun x => a * f x + c) (|a| * M+|c|) := by
  constructor
  · intro x
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · intro x y
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.lip x y) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) dist_nonneg)

def nodePrice (p : Data) :=
  max (p.A+p.A^2*p.B) (p.A^2*p.B^2*p.C)

def price (p : Data) (u v : UnitTorusL2) :=
  ∑ i ∈ Finset.range p.n, |(-1:ℝ)^i * (p.n.choose (i+1):ℝ)| *
    (‖u‖ * (nodePrice p * ‖v‖))

private theorem node_pair (u v : UnitTorusL2) (T : Operator) :
    |(⟪u,T v⟫_ℂ).re| ≤ ‖u‖ * (‖T‖ * ‖v‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))

theorem interpolate_priced (p : Data) (u v : UnitTorusL2) :
    Priced (interpolate p u v) (price p u v) := by
  constructor
  · intro x
    unfold interpolate price
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((node_pair _ _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _))) (abs_nonneg _)
    have h := p.nodes (p.realX x)
    rw [damped,(p.paper_inverse x i hi).2]
    exact (wood_bound (h.bound i hi) (h.inverse i hi)).trans (le_max_left _ _)
  · intro x y
    unfold interpolate price
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [← mul_sub, ← Complex.sub_re, ← inner_sub_right, ← ContinuousLinearMap.sub_apply, abs_mul]
    have h₀ : ‖damped p i x - damped p i y‖ ≤ nodePrice p * dist x y := by
      have h := p.nodes (p.realX x)
      have h' := p.nodes (p.realX y)
      have hp : 0 ≤ p.A^2*p.B^2 := by positivity
      rw [damped,damped,(p.paper_inverse x i hi).2,(p.paper_inverse y i hi).2]
      exact (wood_lipschitz (h.bound i hi) (h.unit i hi) (h'.unit i hi)
        (h.inverse i hi) (h'.inverse i hi)).trans
        ((mul_le_mul_of_nonneg_left (p.smooth x y) hp).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    refine (mul_le_mul_of_nonneg_left ((node_pair _ _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
        (norm_nonneg _))) (abs_nonneg _)).trans_eq ?_
    ring

end Critical.Waves
