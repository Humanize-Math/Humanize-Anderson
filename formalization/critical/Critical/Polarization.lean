import Critical.Escape

/-!
§12.4. Reduction of a mixed complex matrix entry to real quadratic
tests. The probability estimate uses bounded detectors throughout,
so the original inverse need not have an integrable matrix entry.
-/

noncomputable section
namespace Critical.Polarization
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 600000

def polar (d : Fin 4 → ℝ) : ℝ := (d 0 - d 1 + d 2 - d 3) / 4

theorem monotone_abs {x y : ℝ} (h : |x| ≤ |y|) :
    quadraticDetector x ≤ quadraticDetector y := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hh
  rw [quadraticDetector, quadraticDetector, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem bound (d : Fin 4 → ℝ) :
    quadraticDetector (polar d) ≤ ∑ j, quadraticDetector (d j) := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun j => |d j|) Finset.univ_nonempty
  have hs (i : Fin 4) := abs_le.mp (hmax i (Finset.mem_univ _))
  have hp : |polar d| ≤ |d j| := by
    rw [polar, abs_le]
    constructor <;> linarith only [(hs 0).1,(hs 0).2,(hs 1).1,(hs 1).2,
      (hs 2).1,(hs 2).2,(hs 3).1,(hs 3).2]
  exact (monotone_abs hp).trans
    (Finset.single_le_sum (f := fun i => quadraticDetector (d i))
      (fun i _ => quadraticDetector_nonneg _) hj)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem integrable {q : X → ℝ} (hq : Measurable q) :
    Integrable (fun x => quadraticDetector (q x)) μ :=
  (integrable_const (1 : ℝ)).mono'
    (quadraticDetector_measurable.comp hq).aestronglyMeasurable
    (.of_forall fun _ => quadraticDetector_bound _)

theorem integral_bound {q : X → ℝ} {d : Fin 4 → X → ℝ}
    (hd : ∀ j, Measurable (d j))
    (he : ∀ᵐ x ∂μ, q x = polar (fun j => d j x)) :
    (∫ x, quadraticDetector (q x) ∂μ) ≤ ∑ j, ∫ x, quadraticDetector (d j x) ∂μ := by
  have hm : Measurable (fun x => polar (fun j => d j x)) := by
    unfold polar
    exact ((((hd 0).sub (hd 1)).add (hd 2)).sub (hd 3)).div_const _
  have hh (j) (_ : j ∈ (Finset.univ : Finset (Fin 4))) :
      Integrable (fun x => quadraticDetector (d j x)) μ := integrable (hd j)
  rw [integral_congr_ae (he.mono fun _ hx => congrArg quadraticDetector hx),
    ← integral_finset_sum _ hh]
  exact integral_mono (integrable hm) (integrable_finset_sum _ hh)
    (fun x => bound (fun j => d j x))

/-- Select a single deterministic test after taking the expectation.
The four quadratic entries may have poles on null sets. -/
theorem exists_large {q : X → ℝ} {d : Fin 4 → X → ℝ} {Δ : ℝ}
    (hd : ∀ j, Measurable (d j))
    (he : ∀ᵐ x ∂μ, q x = polar (fun j => d j x))
    (h : Δ ≤ ∫ x, quadraticDetector (q x) ∂μ) :
    ∃ j, Δ/4 ≤ ∫ x, quadraticDetector (d j x) ∂μ := by
  have hsum := h.trans (integral_bound hd he)
  by_contra! hsmall
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
    Finset.univ_nonempty (fun j _ => hsmall j)
  have heq : (∑ _j : Fin 4, Δ/4) = Δ := by simp; ring
  exact (not_lt_of_ge hsum) (hh.trans_eq heq)

section Algebra

variable {E : Type*} [AddCommGroup E]

/-- Four real test vectors for the sum B(x,y)+B(z,w). -/
def vectors (x y z w : E) (j : Fin 4) : E :=
  if j = 0 then x+y else if j = 1 then x-y else if j = 2 then z+w else z-w

theorem vector_fixed (J : E → E) (ha : ∀ x y, J (x+y) = J x + J y)
    (hs : ∀ x y, J (x-y) = J x - J y) {x y z w : E}
    (hx : J x = x) (hy : J y = y) (hz : J z = z) (hw : J w = w) (j : Fin 4) :
    J (vectors x y z w j) = vectors x y z w j := by
  unfold vectors
  split_ifs <;> simp only [ha,hs,hx,hy,hz,hw]

/-- This version also applies to a bilinear form given by a convergent
Fourier series on a subspace, without boundedness on all of L². -/
theorem pair_formula (B : E → E → ℝ) (x y z w : E)
    (hxy : B (x+y) (x+y) - B (x-y) (x-y) = 4*B x y)
    (hzw : B (z+w) (z+w) - B (z-w) (z-w) = 4*B z w) :
    B x y + B z w =
      polar (fun j => B (vectors x y z w j) (vectors x y z w j)) := by
  change B x y + B z w =
    (B (x+y) (x+y) - B (x-y) (x-y) + B (z+w) (z+w) - B (z-w) (z-w)) / 4
  linarith only [hxy,hzw]

end Algebra

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : E →L[ℂ] E) (J : E → E)

def quadratic (x : E) := (⟪x, R x⟫_ℂ).re

theorem difference (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ) (x y : E) :
    quadratic R (x+y) - quadratic R (x-y) = 4 * (⟪x,R y⟫_ℂ).re := by
  have he : (⟪y,R x⟫_ℂ).re = (⟪x,R y⟫_ℂ).re := by
    rw [← hs, ← inner_conj_symm, Complex.conj_re]
  simp only [quadratic,map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re,he]
  ring

theorem real_entry (hj : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ)
    (hr : ∀ x, R (J x) = J (R x)) {x y : E} (hx : J x = x) (hy : J y = y) :
    (⟪x,R y⟫_ℂ).im = 0 := by
  have h := hj x (R y)
  rw [hx,← hr,hy] at h
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith only [hi]

/-- The real part uses two mixed real entries. All four test vectors
are real whenever J respects sums and differences. -/
theorem complex_re (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ)
    (hj : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ)
    (hr : ∀ x, R (J x) = J (R x)) {x y z w : E}
    (hx : J x = x) (hy : J y = y) (hz : J z = z) (hw : J w = w) :
    (⟪x + Complex.I • y, R (z + Complex.I • w)⟫_ℂ).re =
      polar (fun j => quadratic R (vectors x z y w j)) := by
  refine Eq.trans ?_ (pair_formula (fun u v => (⟪u,R v⟫_ℂ).re) x z y w
    (difference R hs x z) (difference R hs y w))
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_I,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    real_entry R J hj hr hx hw,real_entry R J hj hr hy hz]
  ring

theorem complex_im (hs : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ)
    (hj : ∀ x y, ⟪J x,J y⟫_ℂ = conj ⟪x,y⟫_ℂ)
    (hr : ∀ x, R (J x) = J (R x)) {x y z w : E}
    (hx : J x = x) (hy : J y = y) (hz : J z = z) (hw : J w = w) :
    (⟪x + Complex.I • y, R (z + Complex.I • w)⟫_ℂ).im =
      polar (fun j => quadratic R (vectors x w y (-z) j)) := by
  refine Eq.trans ?_ (pair_formula (fun u v => (⟪u,R v⟫_ℂ).re) x w y (-z)
    (difference R hs x w) (difference R hs y (-z)))
  simp only [map_add,map_smul,map_neg,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,inner_neg_right,Complex.conj_I,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    real_entry R J hj hr hx hz,real_entry R J hj hr hy hw]
  ring

end Hilbert

end Critical.Polarization
