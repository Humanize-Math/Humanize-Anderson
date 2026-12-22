import Critical.ReadoutLine
import Critical.ReadoutSymbols

/-!
# Coercivity for the two grids in the mass readout

In (Bcoer) the positive multiplier is the full heat P. In Data the field
p.P is its square root, so the same quadratic form is ‖p.P f‖². The
first grid starts at an invertible reference and needs no inverse for
the actual undamped operator. The terminal grid starts at its own gap.
-/

noncomputable section
namespace Critical.Readout
open FixedMass PAM4D
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

structure LocalForm (p : Data) (h : ℝ) (A : Hamiltonian) (r d z δ C : ℝ) where
  hr : 0 < r
  hd : 0 < d
  hz : 0 < z
  positive : 0 < δ
  nonneg : 0 ≤ C
  scalar : 0 ≤ h
  heat : p.P = Phalf r hr
  step : p.m = z/d^2
  ref : Hamiltonian
  R : Operator
  H : Operator
  reference : IsDomainInverse ref R
  shift : ∀ f, grid p h A 0 0 f = ref f + H (f : UnitTorusL2)
  refReal : ∀ f, (⟪ref f,(f : UnitTorusL2)⟫_ℂ).im = 0
  refGap : ∀ f : UnitTorusDomain, (δ/2)*‖(f : UnitTorusL2)‖^2 ≤
    r^2*(⟪ref f,(f : UnitTorusL2)⟫_ℂ).re
  real : ∀ f, (⟪grid p h A 0 0 f,(f : UnitTorusL2)⟫_ℂ).im = 0
  lower : ∀ f : UnitTorusDomain, (δ/2)*‖(f : UnitTorusL2)‖^2 ≤
    r^2*(⟪grid p h A 0 0 f,(f : UnitTorusL2)⟫_ℂ).re +
      C*(⟪(p.P*p.P) f,(f : UnitTorusL2)⟫_ℂ).re

structure FinalForm (p : Data) (h : ℝ) (A : Hamiltonian) (d δ : ℝ) where
  hd : 0 < d
  positive : 0 < δ
  symmetric : ∀ u v, ⟪u,p.P v⟫_ℂ = ⟪p.P u,v⟫_ℂ
  R : Operator
  inverse : IsDomainInverse (grid p h A 0 0) R
  real : ∀ f, (⟪grid p h A 0 0 f,(f : UnitTorusL2)⟫_ℂ).im = 0
  lower : ∀ f : UnitTorusDomain, (δ/2)*‖(f : UnitTorusL2)‖^2 ≤
    d^2*(⟪grid p h A 0 0 f,(f : UnitTorusL2)⟫_ℂ).re

private def displacement (p : Data) (h : ℝ) (j k : ℕ) : Operator :=
  p.P * scalarStep ((j:ℝ)*p.m) * p.P + (k:ℂ) • scalarStep h

private theorem grid_shift (p : Data) (h : ℝ) (A : Hamiltonian) (j k : ℕ)
    (f : UnitTorusDomain) :
    grid p h A j k f = grid p h A 0 0 f + displacement p h j k f := by
  have hw : p.W j = p.W 0 + scalarStep ((j:ℝ)*p.m) := by
    simp [Data.W,scalarStep,sub_eq_add_neg]
  rw [grid_apply,grid_zero,hw,mul_add,add_mul,displacement]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,add_assoc]

private theorem damping_inner (h : ℝ) (u : UnitTorusL2) :
    ⟪scalarStep h u,u⟫_ℂ = Complex.I * ((h * ‖u‖^2:ℝ):ℂ) := by
  rw [scalarStep,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_neg_left,
    inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_I,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_mul,show algebraMap ℝ ℝ ‖u‖ = ‖u‖ by rfl]
  ring

theorem grid_inner (p : Data) (h : ℝ) (A : Hamiltonian)
    (hs : ∀ u v, ⟪u,p.P v⟫_ℂ = ⟪p.P u,v⟫_ℂ)
    (j k : ℕ) (f : UnitTorusDomain) :
    ⟪grid p h A j k f,(f : UnitTorusL2)⟫_ℂ =
      ⟪grid p h A 0 0 f,(f : UnitTorusL2)⟫_ℂ +
        Complex.I * ((((j:ℝ)*p.m)*‖p.P f‖^2+(k:ℝ)*h*‖(f:UnitTorusL2)‖^2:ℝ):ℂ) := by
  rw [grid_shift,inner_add_left,displacement,ContinuousLinearMap.add_apply,inner_add_left,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← hs,damping_inner,
    ContinuousLinearMap.smul_apply,inner_smul_left,damping_inner]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, map_natCast]
  ring

private theorem normalize {δ a b x y z : ℝ} (hd : 0 < δ)
    (h : δ/2*x ≤ a*y+b*z) : x ≤ (2/δ*a)*y + (2/δ*b)*z := by
  calc
    x = 2/δ * (δ/2*x) := by field_simp; ring
    _ ≤ 2/δ * (a*y+b*z) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring


variable {p : Data} {h : ℝ} {A : Hamiltonian} {r d z δ C : ℝ}

namespace LocalForm
variable (l : LocalForm p h A r d z δ C)
include l

theorem symmetric (u v : UnitTorusL2) : ⟪u,p.P v⟫_ℂ = ⟪p.P u,v⟫_ℂ := by
  rw [l.heat]
  exact Phalf_inner l.hr u v

private theorem heat_estimate (j k : ℕ) (hj : 0 < j) (f : UnitTorusDomain) :
    (⟪(p.P*p.P) f,(f : UnitTorusL2)⟫_ℂ).re ≤
      d^2/z * (⟪grid p h A j k f,(f : UnitTorusL2)⟫_ℂ).im := by
  rw [ContinuousLinearMap.mul_apply,← l.symmetric,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (p.P f)).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re,grid_inner p h A l.symmetric,Complex.add_im,l.real,zero_add,
    Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,zero_add,one_mul,Complex.ofReal_re]
  have hd := l.hd
  have hz := l.hz
  have hs := l.scalar
  have hn : (1:ℝ) ≤ j := by exact_mod_cast hj
  calc
    ‖p.P f‖^2 = d^2/z * (p.m * ‖p.P f‖^2) := by rw [l.step]; field_simp; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.mpos.le hn)
        (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem start :
    Coercive l.ref (2/δ*r^2) (2/δ*(C*(d^2/z))) := by
  intro f
  apply normalize l.positive
  simpa only [l.refReal,mul_zero,add_zero] using l.refGap f

theorem finish (j k : ℕ) (hj : 0 < j) :
    Coercive (grid p h A j k) (2/δ*r^2) (2/δ*(C*(d^2/z))) := by
  intro f
  apply normalize l.positive
  refine (l.lower f).trans (add_le_add ?_ ?_)
  · rw [grid_inner p h A l.symmetric j k f,Complex.add_re,Complex.mul_re,Complex.I_re,
      zero_mul,Complex.ofReal_im,mul_zero,sub_zero,add_zero]
  · rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (l.heat_estimate j k hj f) l.nonneg

/-- All strictly positive local nodes, including zero auxiliary damping. -/
def entrance (j k : ℕ) (hj : 0 < j) :
    Entrance (grid p h A j k) (2/δ*(r^2+C*(d^2/z))) where
  A := l.ref
  R := l.R
  H := l.H + displacement p h j k
  a := 2/δ*r^2
  b := 2/δ*(C*(d^2/z))
  reference := l.reference
  shift f := by rw [grid_shift,l.shift,ContinuousLinearMap.add_apply,add_assoc]
  start := l.start
  finish := l.finish j k hj
  bound := by
    have := l.positive
    have := l.nonneg
    have := l.hz
    rw [abs_of_nonneg (by positivity : 0 ≤ 2/δ*r^2),
      abs_of_nonneg (by positivity : 0 ≤ 2/δ*(C*(d^2/z))),mul_add]

theorem regular {M : ℝ} (hsmall : r^2*z ≤ d^2) (hM : 2/δ*(1+C)*(d^2/z) ≤ M)
    (j k : ℕ) (hj : 0 < j) : Nonempty (Entrance (grid p h A j k) M) := by
  let e := l.entrance j k hj
  refine ⟨{ e with bound := e.bound.trans (le_trans ?_ hM) }⟩
  rw [mul_assoc (2/δ) (1+C),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ((le_div_iff₀ l.hz).mpr hsmall) le_rfl)
    (div_nonneg (by norm_num) l.positive.le)

end LocalForm

namespace FinalForm
variable (g : FinalForm p h A d δ)
include g

theorem finish (j : ℕ) : Coercive (grid p h A j 0) (2/δ*d^2) (2/δ*0) := by
  intro f
  apply normalize g.positive
  rw [zero_mul,add_zero,grid_inner p h A g.symmetric,Complex.add_re,Complex.mul_re,
    Complex.I_re,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,add_zero]
  exact g.lower f

/-- At the final gap even the undamped real node is included. -/
def entrance (j : ℕ) : Entrance (grid p h A j 0) (2/δ*d^2) where
  A := grid p h A 0 0
  R := g.R
  H := displacement p h j 0
  a := 2/δ*d^2
  b := 2/δ*0
  reference := g.inverse
  shift := grid_shift p h A j 0
  start := g.finish 0
  finish := g.finish j
  bound := by
    have := g.positive
    rw [mul_zero,abs_zero,add_zero,abs_of_nonneg (by positivity : 0 ≤ 2/δ*d^2)]

theorem regular {M : ℝ} (hM : 2/δ*d^2 ≤ M) (j : ℕ) :
    Nonempty (Entrance (grid p h A j 0) M) :=
  ⟨{ g.entrance j with bound := (g.entrance j).bound.trans hM }⟩

end FinalForm

end Critical.Readout
