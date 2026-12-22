import Critical.TensorMatrix
import FixedMass.ScreeningCorrectionLatticeBounds

/-!
# Coordinate slices of the anisotropic screening symbol

On each line the elliptic quadratic form is a translated square plus
a nonnegative transverse energy. The square root of that energy fits
in the second coordinate of the fixed-mass analytic strip estimate.
The argument uses no symmetry assumption on the entries of G.
-/
noncomputable section
namespace Critical.Shield.Symbol
open PAM4D FixedMass Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {G : KineticMatrix}

def coeff (G : KineticMatrix) (r : ℝ) (k : Grid 4) : ℂ :=
  correctionSymbol (r^2) (matrixSymbol G k)

private theorem expand (G : KineticMatrix) (p : Coordinates 4) (i : Fin 4) (t : ℝ) :
    matrixForm G (p + Pi.single i t) = matrixForm G p +
      ((∑ j, G j i * p j) + ∑ j, G i j * p j) * t + G i i * t^2 := by
  have h (j l : Fin 4) :
      G j l * (p + Pi.single i t : Coordinates 4) j * (p + Pi.single i t : Coordinates 4) l =
        G j l*p j*p l + (if l = i then G j i*p j*t else 0) +
        (if j = i then G i l*p l*t else 0) +
        (if j = i then if l = i then G i i*t^2 else 0 else 0) := by
    by_cases hj : j = i <;> by_cases hl : l = i <;>
      simp [Pi.single_apply, hj, hl] <;> ring
  unfold matrixForm
  simp_rw [h, Finset.sum_add_distrib]
  simp [← Finset.sum_mul, ← Finset.ite_sum_zero, add_mul, add_assoc]

theorem along (hG : matrixCube G (1/8)) (p : Coordinates 4) (i : Fin 4) :
    ∃ a b c : ℝ, 0 ≤ b ∧ 0 < c ∧ c ≤ 2 ∧
      ∀ t : ℝ, matrixForm G (p + Pi.single i t) = (a+c*t)^2+b := by
  have h := abs_le.mp (hG i i)
  rw [Matrix.one_apply_eq] at h
  have h₀ : 0 < G i i := by linarith only [h]
  let c := Real.sqrt (G i i)
  have hc : 0 < c := Real.sqrt_pos.mpr h₀
  have hc' : c ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h]⟩
  let z := ((∑ j, G j i * p j) + ∑ j, G i j * p j)
  let a := z/(2*c)
  let b := matrixForm G p - a^2
  have he (t : ℝ) : matrixForm G (p + Pi.single i t) = (a+c*t)^2+b := by
    have ha : z = a*(2*c) := (div_mul_cancel₀ _ (by positivity : 2*c ≠ 0)).symm
    rw [expand]
    change matrixForm G p + z*t + G i i*t^2 = _
    rw [ha, ← show c^2 = G i i from Real.sq_sqrt h₀.le]
    unfold b
    ring
  refine ⟨a,b,c,?_,hc,hc',he⟩
  have hpos := (hG.elliptic (p + Pi.single i (-a/c))).1
  rw [he, mul_div_cancel₀ _ hc.ne', add_neg_cancel, zero_pow (by decide : 2 ≠ 0),
    zero_add] at hpos
  exact le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) hpos

theorem form_scaled (G : KineticMatrix) (r : ℝ) (p : Coordinates 4) :
    matrixForm G (r • p) = r^2 * matrixForm G p := by
  simp only [matrixForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem shifted (r : ℝ) (i : Fin 4) (k : Grid 4) :
    r • periodicFrequency 1 (k + Pi.single i (1:ℤ)) =
      r • periodicFrequency 1 k + Pi.single i (2*Real.pi*r) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [periodicFrequency, gridPoint, Pi.smul_apply]
    ring
  · simp [periodicFrequency, gridPoint, Pi.smul_apply, Pi.single_eq_of_ne hj]

def arc (r b : ℝ) (z : ℂ) : ℂ :=
  complexCorrectionProfile (((r^2:ℝ):ℂ) + z^2 + (b:ℂ))

private theorem arg (r : ℝ) {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    ((r^2:ℝ):ℂ) + z^2 + (b:ℂ) =
      shiftedCorrectionArgument (r^2) ![z.re,Real.sqrt b,0,0] ![z.im,0,0,0] := by
  simp [shiftedCorrectionArgument, Fin.sum_univ_succ, ← Complex.ofReal_pow,
    Real.sq_sqrt hb, add_assoc]

private theorem strip {z : ℂ} (hz : |z.im| ≤ 1/4) (i : Fin 4) :
    |(![z.im,0,0,0] : Coordinates 4) i| ≤ 1/4 := by
  fin_cases i <;> simp
  simpa using hz

theorem analytic (r : ℝ) {b : ℝ} (hb : 0 ≤ b) (z : ℂ) (hz : |z.im| ≤ 1/4) :
    AnalyticAt ℂ (arc r b) z := by
  have ho : AnalyticAt ℂ complexCorrectionProfile (((r^2:ℝ):ℂ) + z^2 + (b:ℂ)) := by
    rw [arg r hb z]
    exact complexCorrectionProfile_analyticAt_shifted (sq_nonneg r) _ _ (strip hz)
  have hi : AnalyticAt ℂ (fun u : ℂ => ((r^2:ℝ):ℂ) + u^2 + (b:ℂ)) z :=
    (analyticAt_const.add (analyticAt_id.pow 2)).add analyticAt_const
  exact ho.comp (f := fun u : ℂ => ((r^2:ℝ):ℂ) + u^2 + (b:ℂ)) hi

theorem decay : ∃ D : ℝ, 0 ≤ D ∧ ∀ {r b : ℝ}, 0 < r → r ≤ 1 → 0 ≤ b →
    ∀ z : ℂ, |z.im| ≤ 1/4 → ‖arc r b z‖ ≤ (D * Real.exp (-b/2))*Real.exp (-z.re^2/2) := by
  obtain ⟨D,hD,h⟩ := exists_norm_complexCorrectionProfile_le_gaussian zero_le_one
  refine ⟨D,hD,?_⟩
  intro r b hr hr₁ hb z hz
  rw [arc, arg r hb z]
  refine (h (sq_nonneg r) (pow_le_one₀ hr.le hr₁) _ _ (strip hz)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp [Fin.sum_univ_succ, Real.sq_sqrt hb]
  ring_nf

theorem diff_eq {r b c : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (i : Fin 4) (n : ℕ) (k : Grid 4) (a : ℝ)
    (h : ∀ t : ℝ, matrixForm G (r • periodicFrequency 1 k + Pi.single i t) =
      (a+c*t)^2+b) :
    correctionGridDifference i (coeff G r) n k =
      (((r^2)⁻¹:ℝ):ℂ) * complexForwardDifference (c*(2*Real.pi*r)) (arc r b) n (a:ℂ) := by
  induction n generalizing k a with
  | zero =>
    have he := h 0
    simp only [Pi.single_zero, add_zero, mul_zero, form_scaled] at he
    have he' : r^2 * matrixSymbol G k = r^2 + a^2 + b := by
      unfold matrixSymbol
      linarith only [he]
    have hp : 0 < r^2 * matrixSymbol G k := by rw [he']; positivity
    rw [correctionGridDifference, complexForwardDifference, arc, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ← Complex.ofReal_add, ← he',
      complexCorrectionProfile_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, coeff]
    apply congrArg Complex.ofReal
    unfold correctionSymbol
    field_simp [hr.ne']
  | succ n ih =>
    let e : Grid 4 := Pi.single i (1:ℤ)
    let d := 2*Real.pi*r
    have he (t : ℝ) :
        matrixForm G (r • periodicFrequency 1 (k+e) + Pi.single i t) =
          (a+c*d+c*t)^2+b := by
      rw [shifted, add_assoc, ← Pi.single_add, h]
      unfold d
      ring
    simp only [correctionGridDifference, complexForwardDifference]
    rw [ih (k+e) (a+c*d) he, ih k a h, Complex.ofReal_add, mul_sub]

end Critical.Shield.Symbol
