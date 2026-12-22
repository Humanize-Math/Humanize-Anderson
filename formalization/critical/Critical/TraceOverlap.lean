import Critical.LowProject
import PAM4D.BoundedKernelHilbertSchmidt

/-!
# Localized trace weights at a common reference operator, §6

The local quantities are integrals on the enlarged cells. Bounded
multiplicity gives the overlap bound on each eigenvector. The screened
gap and the trace of the screening operator pay for the rank term.
The low-mode capture estimate controls the damped resolvent term.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Finset
open scoped InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace TraceOverlap

def mass (E : Set UnitTorus) (f : UnitTorusL2) : ℝ :=
  ∫ x in E, ‖f x‖^2 ∂(volume : Measure UnitTorus)

theorem sum_mass {n : ℕ} (E : Fin n → Set UnitTorus) (f : UnitTorusL2)
    {M : ℝ} (hm : ∀ i, MeasurableSet (E i))
    (h : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M) :
    ∑ i, mass (E i) f ≤ M * ‖f‖^2 := by
  let g (x : UnitTorus) := ‖f x‖^2
  have hg : Integrable g (volume : Measure UnitTorus) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  let F (i : Fin n) := (E i).indicator g
  have hi (i) (_ : i ∈ (univ : Finset (Fin n))) :
      Integrable (F i) (volume : Measure UnitTorus) := hg.indicator (hm i)
  have he (i) : mass (E i) f = ∫ x, F i x ∂(volume : Measure UnitTorus) :=
    (integral_indicator (hm i)).symm
  simp_rw [he]
  rw [← integral_finset_sum _ hi, ← complexL2_integral_norm_sq f, ← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ hi) (hg.const_mul M) (fun x => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖f x‖))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ E i <;> simp [F, g, hx]

/-- The projected trace in the eigenbasis, with the Fourier radius exp(20N). -/
def trace (N : ℝ) (v : LowProject.Basis) (e : ℕ → ℝ) : ℝ :=
  ∑' j, LowProject.weight N v j * (1+(e j)^2)⁻¹

theorem trace_nonneg (N : ℝ) (v : LowProject.Basis) (e : ℕ → ℝ) :
    0 ≤ trace N v e :=
  tsum_nonneg fun j => mul_nonneg (LowProject.weight_range N v j).1 (by positivity)

theorem captured_sum {N σ : ℝ} (v : LowProject.Basis) (e : ℕ → ℝ) (J : Finset ℕ)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hc : ∀ j ∈ J, 1/2 ≤ LowProject.weight N v j) :
    ∑ j ∈ J, (e j ^ 2 + σ^2)⁻¹ ≤ 2*(σ^2)⁻¹ * trace N v e := by
  let f (j : ℕ) := LowProject.weight N v j * (1+e j^2)⁻¹
  have hn (j) : 0 ≤ f j :=
    mul_nonneg (LowProject.weight_range N v j).1 (by positivity)
  have hi : Summable f := by
    refine (LowProject.summable_weight N v).of_nonneg_of_le hn (fun j => ?_)
    exact mul_le_of_le_one_right (LowProject.weight_range N v j).1
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hi.sum_le_tsum J (fun j _ => hn j)) (by positivity : 0 ≤ 2*(σ^2)⁻¹))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h₁ : σ^2 * (1+e j^2) ≤ e j^2+σ^2 := by
    have hσ : σ^2 ≤ 1 := pow_le_one₀ hs.le hs'
    linarith only [mul_le_mul_of_nonneg_right hσ (sq_nonneg (e j))]
  have h₂ : (e j^2+σ^2)⁻¹ ≤ (σ^2)⁻¹ * (1+e j^2)⁻¹ := by
    rw [← mul_inv]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h₁
  have h₃ : 1 ≤ 2*LowProject.weight N v j := by linarith only [hc j hj]
  refine h₂.trans ((le_mul_of_one_le_left (by positivity) h₃).trans_eq ?_)
  ring

def square (E : Set UnitTorus) (R : UnitTorusOperator) (ρ : ℝ)
    (v : LowProject.Basis) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, (mass E (R (v j)) + ρ^4 * mass E (v j))

end TraceOverlap

/-- A sample of the common resampled law. The local coefficient A includes
the insertion cost at scale ρ. The constant B controls the number of cells
times ρ⁴. The trace bound K is in units of ρ⁻⁶. -/
structure TraceOverlap {n : ℕ} (w : Fin n → ℝ) (Z c : ℝ) where
  N : ℝ
  large : 1 ≤ N
  ρ : ℝ
  radius : 0 < ρ
  σ : ℝ
  damping : 0 < σ
  small : σ ≤ 1
  δ : ℝ
  gap : 0 < δ
  M : ℝ
  K : ℝ
  B : ℝ
  A : ℝ
  coeff : 0 ≤ M ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ A
  E : Fin n → Set UnitTorus
  measurable : ∀ i, MeasurableSet (E i)
  multiplicity : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M
  cells : (n:ℝ) * ρ^4 ≤ B
  T : UnitTorusDomain →ₗ[ℂ] UnitTorusL2
  R : UnitTorusOperator
  L : UnitTorusOperator
  v : LowProject.Basis
  e : ℕ → ℝ
  mem : ∀ j, v j ∈ UnitTorusDomain
  eigen : ∀ j, T ⟨v j,mem j⟩ = (e j : ℂ) • v j
  inverse : ∀ f : UnitTorusDomain,
    R (T f - ((σ:ℂ)*Complex.I) • (f:UnitTorusL2)) = (f:UnitTorusL2)
  kinetic : ∀ j, ‖torusFreeGenerator 1 ⟨v j,mem j⟩‖ ≤ 4*(|e j| + Real.exp (6*N))
  J : Finset ℕ
  low : ∀ j ∈ J, e j * ρ^2 ≤ δ/2
  cutoff : ∀ j ∈ J, |e j| ≤ Real.exp (6*N)
  screened : ∀ j ∈ J, δ ≤ (e j + (⟪v j,L (v j)⟫_ℂ).re)*ρ^2
  screening_trace : (∑ j ∈ J, (⟪v j,L (v j)⟫_ℂ).re) * ρ^6 ≤ K
  trace_eq : Z = 1 + TraceOverlap.trace N v e
  local_cost : ∀ i, w i ≤ A * (TraceOverlap.square (E i) R ρ v J + ρ^4)
  budget : A * (M * (2*(σ^2)⁻¹ + 2*K/δ) + B) ≤ c

namespace TraceOverlap
variable {n : ℕ} {w : Fin n → ℝ} {Z c : ℝ} (b : TraceOverlap w Z c)

theorem rank : (b.J.card:ℝ) * b.ρ^4 ≤ 2*b.K/b.δ := by
  have h (j : ℕ) (hj : j ∈ b.J) : b.δ/2 ≤ (⟪b.v j,b.L (b.v j)⟫_ℂ).re * b.ρ^2 := by
    linarith only [b.screened j hj,b.low j hj]
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ b.ρ^4 by positivity)
  rw [le_div_iff₀ b.gap]
  linarith only [he,b.screening_trace]

theorem norm_sq (j : ℕ) : ‖b.R (b.v j)‖^2 = (b.e j^2 + b.σ^2)⁻¹ := by
  have h := b.inverse ⟨b.v j,b.mem j⟩
  change b.R (b.T ⟨b.v j,b.mem j⟩ - ((b.σ:ℂ)*Complex.I) • b.v j) = b.v j at h
  rw [b.eigen, ← sub_smul, map_smul] at h
  have hs := congrArg (fun x : UnitTorusL2 => ‖x‖^2) h
  dsimp only at hs
  rw [norm_smul, mul_pow, b.v.orthonormal.norm_eq_one, one_pow, Complex.sq_norm,
    Complex.normSq_apply] at hs
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,mul_one,add_zero,
    sub_zero,zero_sub,neg_mul_neg] at hs
  rw [← one_div,eq_div_iff (by have := b.damping; positivity)]
  linarith only [hs]

theorem resolvents :
    ∑ j ∈ b.J, ‖b.R (b.v j)‖^2 ≤ 2*(b.σ^2)⁻¹ * trace b.N b.v b.e := by
  simp_rw [b.norm_sq]
  exact captured_sum b.v b.e b.J b.damping b.small fun j hj =>
    LowProject.capture b.v b.e b.large b.mem b.kinetic j (b.cutoff j hj)

theorem squares :
    ∑ i, square (b.E i) b.R b.ρ b.v b.J ≤
      b.M * (2*(b.σ^2)⁻¹ * trace b.N b.v b.e + 2*b.K/b.δ) := by
  unfold square
  rw [sum_comm]
  have h (j : ℕ) (_ : j ∈ b.J) :
      ∑ i, (mass (b.E i) (b.R (b.v j)) + b.ρ^4 * mass (b.E i) (b.v j)) ≤
        b.M * (‖b.R (b.v j)‖^2 + b.ρ^4) := by
    rw [sum_add_distrib,← mul_sum]
    refine (add_le_add (sum_mass b.E _ b.measurable b.multiplicity)
      (mul_le_mul_of_nonneg_left (sum_mass b.E _ b.measurable b.multiplicity)
        (by positivity : 0 ≤ b.ρ^4))).trans_eq ?_
    rw [b.v.orthonormal.norm_eq_one, one_pow]
    ring
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add b.resolvents b.rank) b.coeff.1

include b in
theorem bound : ∑ i, w i ≤ c * Z := by
  obtain ⟨hM,hK,hB,hA⟩ := b.coeff
  have hZ : 1 ≤ Z := b.trace_eq.symm ▸ le_add_of_nonneg_right (trace_nonneg b.N b.v b.e)
  have ht : trace b.N b.v b.e ≤ Z :=
    (le_add_of_nonneg_left zero_le_one).trans_eq b.trace_eq.symm
  refine (sum_le_sum (fun i _ => b.local_cost i)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b.budget (zero_le_one.trans hZ))
  rw [mul_assoc,add_mul,mul_assoc,add_mul]
  have hd := b.gap
  exact mul_le_mul_of_nonneg_left (add_le_add
    (b.squares.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left ht (by positivity))
      (le_mul_of_one_le_right (by positivity) hZ)) hM))
    (b.cells.trans (le_mul_of_one_le_right hB hZ))) hA

end TraceOverlap
end Critical
