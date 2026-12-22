import Critical.JointSparse

/-! Quantitative estimates for the mass direction. The threshold
for an exceptional realization compensates twice the Lipschitz
exponent of the full history. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {β N L B x S a : ℝ} {i : Cutoff} {s : Setup β}

theorem deviation_small (r : Mesh s N (micro L B i)) (j : ℕ) (hj : j < r.k)
    (hl : 0 ≤ L) (hb : 0 < B) (hi : i.length ≤ 2*N)
    (ht : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20) (hx : |x| ≤ 2*β/1000) :
    deviation i x (micro L B i) (r.t (j+1)) ≤ Real.exp (-β*N) := by
  have hw : Real.sqrt (r.t (j+1)) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, show -β*N + -β*N = -2*β*N by ring]
    exact r.last _ hj
  have hw' := Real.log_le_log (Real.sqrt_pos.mpr (r.pos _)) hw
  rw [Real.log_exp] at hw'
  have hh := Seed.location (i := i) (r.pos (j+1)) hl hb ht
  rw [one_div,Real.log_inv] at hh
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 i.length_pos.le
  have h₁ := mul_le_mul_of_nonneg_left hi s.beta.le
  have h₂ := mul_pos s.beta i.length_pos
  rw [deviation,Real.exp_le_exp]
  linarith only [hh,hw',h₀,h₁,h₂]

theorem sparse_loss {p : ℝ} (t h C : ℝ) (hb : 0 < β) (ha : 0 ≤ a)
    (hs : 1 ≤ S) (hn : S ≤ N) (ht : 4 ≤ β*S) (hp : p ≤ Real.exp (-β*N)) :
    (p+p)*(t*S^a*h)^2 + Real.exp (-(2*C+β)*N)*(t*Real.exp (C*N)*h)^2 ≤
      (t*(S^a*Real.exp (-(β/4)*S))*h)^2 := by
  have h₀ : Real.exp (-β*N) ≤ Real.exp (-β*S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hb.le))
  have h₁ : 3*Real.exp (-β*S) ≤ Real.exp (-(β/4)*S)^2 := by
    have he : 3 ≤ Real.exp (β*S/2) := by linarith only [ht,Real.add_one_le_exp (β*S/2)]
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h₂ : Real.exp (-(2*C+β)*N)*(t*Real.exp (C*N)*h)^2 =
      Real.exp (-β*N)*(t*h)^2 := by
    rw [mul_pow,mul_pow,← Real.exp_nat_mul]
    have hx : Real.exp (-(2*C+β)*N)*Real.exp ((2:ℕ)*(C*N)) = Real.exp (-β*N) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [← hx]
    ring
  have h₃ : (t*h)^2 ≤ (t*S^a*h)^2 := by
    have hh := one_le_pow₀ (n := 2) (Real.one_le_rpow hs ha)
    exact (le_mul_of_one_le_left (sq_nonneg (t*h)) hh).trans_eq (by ring)
  rw [h₂]
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (t*S^a*h))
  have h₅ := mul_le_mul h₀ h₃ (sq_nonneg _) (Real.exp_pos _).le
  have h₆ := mul_le_mul_of_nonneg_right (hp.trans h₀) (sq_nonneg (t*S^a*h))
  linarith only [h₄,h₅,h₆]

end Critical.Shield.Method
