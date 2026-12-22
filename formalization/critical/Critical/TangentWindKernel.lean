import Critical.TangentWindIter

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth.Wind
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovWindKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "X" => PAM4D.Coordinates 4
variable {n p q : ℕ} {a b c r s w : ℝ} {f g : X → ℝ} {Q G : KineticMatrix}

open GreenJet (symbol symbol_bound)

def packet (G Q : KineticMatrix) (x : X) :=
  (matrixForm G x-matrixForm 1 x)*Real.exp (-matrixForm Q x)

def shell (G Q : KineticMatrix) (z : ℝ) (k : I) :=
  (2*z)*(matrixSymbol G k-matrixSymbol 1 k)*Real.exp (-(z^2)*matrixSymbol Q k)

theorem symbol_deriv (G : KineticMatrix) (hQ : matrixCube Q (1/8)) (z : ℝ) (k : I) :
    HasDerivAt (fun s : ℝ => symbol G Q (s^2) k) (shell G Q z k) z := by
  have hh := ((((hasDerivAt_id' z).pow 2).neg.mul_const (matrixSymbol Q k)).exp.const_sub 1)
    |>.div_const (matrixSymbol Q k) |>.const_mul (matrixSymbol G k-matrixSymbol 1 k)
  have he : 0 < matrixSymbol Q k := (matrixHeat Q hQ).pos k
  convert hh using 1
  unfold shell
  norm_num
  field_simp
  ring

theorem form_smul (G : KineticMatrix) (z : ℝ) (x : X) :
    matrixForm G (z • x) = z^2*matrixForm G x := by
  simp only [matrixForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem shell_eq (G Q : KineticMatrix) (hs : 0 < s) :
    shell G Q s = fun k => (2/s*Real.exp (-(s^2)))*
      packet G Q (0+s • periodicFrequency 1 k) := by
  funext k
  simp only [shell,packet,zero_add,matrixSymbol,form_smul]
  rw [show -(s^2)*(1+matrixForm Q (periodicFrequency 1 k)) =
    -(s^2)+ -(s^2*matrixForm Q (periodicFrequency 1 k)) by ring,Real.exp_add]
  field_simp
  ring

def budget (n : ℕ) := factor n 2*(16*(2:ℝ)^n)

theorem budget_nn (n : ℕ) : 0 ≤ budget n :=
  mul_nonneg (factor_nonneg _ _) (by positivity)

theorem rate (hw : 0 < w) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ r) (hG : matrixCube G r)
    (ds : List I) (hn : ds.length = n+1) (k : I)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) w) :
    |iter ds (shell G Q s) k| ≤ 2*budget ds.length*r*w^n*tariff ds := by
  have hb := budget_nn ds.length
  have ht := tariff_nonneg ds
  rcases hs.1.eq_or_lt with he|hs'
  · subst s
    have hz : ∀ D : List I, iter D (fun _ => (0:ℝ)) = fun _ => 0 := by
      intro D
      induction D with
      | nil => rfl
      | cons d D ih => rw [iter,show diff d (fun _ => (0:ℝ)) = fun _ => 0 by funext l;exact sub_self _];exact ih
    rw [show shell G Q 0 = fun _ => (0:ℝ) by funext j;simp [shell],hz,abs_zero]
    positivity
  · have hJ : Jets ds.length (budget ds.length*r) (packet G Q) := by
      rw [budget,mul_assoc]
      exact (Growth.diff_form ds.length hG).jets hQ
    have hh := hJ.iterate ds hs'.le 0 k
    rw [shell_eq G Q hs',iter_scale,abs_mul,abs_of_pos (by positivity :
      0 < 2/s*Real.exp (-(s^2)))]
    have he := mul_le_of_le_one_right (by positivity : 0 ≤ (2:ℝ)/s)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg s)))
    refine (mul_le_mul he hh (abs_nonneg _) (by positivity)).trans ?_
    have he' : s^ds.length ≤ w^n*s := by
      rw [hn,pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs'.le hs.2 _) hs'.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ budget ds.length*r)) ht)
      (by positivity : 0 ≤ (2:ℝ)/s)).trans_eq (by field_simp;ring)

end Critical.TwoLoop.Return.Difference.Fourth.Wind
