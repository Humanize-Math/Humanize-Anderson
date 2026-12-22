import Critical.ProbeCoefficients
import Critical.Reality

/-!
# The smoothed Fourier form

The multiplier absorbs the loss of sixteen derivatives. Against bounded
coefficient sequences the form converges absolutely and yields a continuous
linear functional of the kernel. Hermitian symmetry and compatibility with
real functions follow by reindexing the two Fourier identities.
-/

noncomputable section
open PAM4D FixedMass
open scoped ENNReal FixedMass ComplexConjugate

namespace Critical.FourierForm
open ProbeCoefficients

def Bounded (a : Grid 4 → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖a k‖ ≤ C

def flip (a : Grid 4 → ℂ) (k : Grid 4) : ℂ := conj (a (-k))

/-- The order of the coefficient indices agrees with matrix entries
of the operator in the normalized exponential basis. -/
def val (a b : Grid 4 → ℂ) (x : Fourier) : ℂ :=
  ∑' k : Mode, conj (a k.1) * b k.2 * (multiplier k : ℂ) * x k

variable {a b c : Grid 4 → ℂ}

theorem Bounded.add (ha : Bounded a) (hb : Bounded b) : Bounded (a + b) := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨B,hB,g⟩ := hb
  exact ⟨A+B, add_nonneg hA hB, fun k => (norm_add_le _ _).trans (add_le_add (h k) (g k))⟩

theorem Bounded.sub (ha : Bounded a) (hb : Bounded b) : Bounded (a - b) := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨B,hB,g⟩ := hb
  exact ⟨A+B, add_nonneg hA hB, fun k => (norm_sub_le _ _).trans (add_le_add (h k) (g k))⟩

theorem Bounded.smul (ha : Bounded a) (z : ℂ) : Bounded (z • a) := by
  obtain ⟨A,hA,h⟩ := ha
  refine ⟨‖z‖ * A, mul_nonneg (norm_nonneg _) hA, fun k => ?_⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

theorem Bounded.flip (ha : Bounded a) : Bounded (flip a) := by
  obtain ⟨A,hA,h⟩ := ha
  refine ⟨A,hA,fun k => ?_⟩
  change ‖conj (a (-k))‖ ≤ A
  rw [Complex.norm_conj]
  exact h _

private theorem term_le {A B : ℝ} (ha : ∀ k, ‖a k‖ ≤ A) (hb : ∀ k, ‖b k‖ ≤ B)
    (x : Fourier) (k : Mode) :
    ‖conj (a k.1) * b k.2 * (multiplier k : ℂ) * x k‖ ≤
      A * B * multiplier k * ‖x‖ := by
  have hA := (norm_nonneg _).trans (ha k.1)
  have hB := (norm_nonneg _).trans (hb k.2)
  have hm := (multiplier_pos k).le
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (ha _) (hb _) (norm_nonneg _) hA) hm)
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hA hB) hm)

theorem summable (ha : Bounded a) (hb : Bounded b) (x : Fourier) :
    Summable (fun k : Mode => conj (a k.1) * b k.2 * (multiplier k : ℂ) * x k) := by
  obtain ⟨A,_,h⟩ := ha
  obtain ⟨B,_,g⟩ := hb
  exact Summable.of_norm_bounded _ ((summable_multiplier.mul_left (A*B)).mul_right ‖x‖)
    (term_le h g x)

private theorem linear_add (ha : Bounded a) (hb : Bounded b) (x y : Fourier) :
    val a b (x + y) = val a b x + val a b y := by
  unfold val
  rw [← (summable ha hb x).tsum_add (summable ha hb y)]
  exact tsum_congr fun k => mul_add _ _ _

private theorem linear_smul (a b : Grid 4 → ℂ) (r : ℝ) (x : Fourier) :
    val a b (r • x) = r • val a b x := by
  unfold val
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, mul_left_comm]

theorem exists_clm (ha : Bounded a) (hb : Bounded b) :
    ∃ f : Fourier →L[ℝ] ℝ, ∀ x, (val a b x).re = f x := by
  let L : Fourier →ₗ[ℝ] ℂ :=
    { toFun := val a b
      map_add' := linear_add ha hb
      map_smul' := linear_smul a b }
  have ht := summable ha hb
  obtain ⟨A,_,h⟩ := ha
  obtain ⟨B,_,g⟩ := hb
  have hL (x : Fourier) : ‖L x‖ ≤ (∑' k, A * B * multiplier k) * ‖x‖ := by
    have hs := summable_multiplier.mul_left (A*B)
    rw [← hs.tsum_mul_right]
    exact (norm_tsum_le_tsum_norm (ht x).norm).trans
      ((ht x).norm.tsum_le_tsum (term_le h g x) (hs.mul_right _))
  exact ⟨Complex.reCLM.comp (L.mkContinuous _ hL), fun _ => rfl⟩

theorem add_left (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (x : Fourier) :
    val (a + b) c x = val a c x + val b c x := by
  unfold val
  rw [← (summable ha hc x).tsum_add (summable hb hc x)]
  exact tsum_congr fun k => by simp only [Pi.add_apply, map_add, add_mul]

theorem add_right (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (x : Fourier) :
    val a (b + c) x = val a b x + val a c x := by
  unfold val
  rw [← (summable ha hb x).tsum_add (summable ha hc x)]
  exact tsum_congr fun k => by simp only [Pi.add_apply, mul_add, add_mul]

theorem sub_left (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (x : Fourier) :
    val (a - b) c x = val a c x - val b c x := by
  unfold val
  rw [← (summable ha hc x).tsum_sub (summable hb hc x)]
  exact tsum_congr fun k => by simp only [Pi.sub_apply, map_sub, sub_mul]

theorem sub_right (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) (x : Fourier) :
    val a (b - c) x = val a b x - val a c x := by
  unfold val
  rw [← (summable ha hb x).tsum_sub (summable ha hc x)]
  exact tsum_congr fun k => by simp only [Pi.sub_apply, mul_sub, sub_mul]

theorem smul_left (a b : Grid 4 → ℂ) (z : ℂ) (x : Fourier) :
    val (z • a) b x = conj z * val a b x := by
  unfold val
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem smul_right (a b : Grid 4 → ℂ) (z : ℂ) (x : Fourier) :
    val a (z • b) x = z * val a b x := by
  unfold val
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [mul_assoc]

theorem multiplier_swap (k l : Grid 4) : multiplier (l,k) = multiplier (k,l) := by
  simp only [multiplier, energy]
  rw [add_right_comm, mul_right_comm]

theorem multiplier_neg (k l : Grid 4) : multiplier (-k,-l) = multiplier (k,l) := by
  simp only [multiplier, damp, energy, frequency, gridPoint, Pi.neg_apply, Int.cast_neg,
    mul_neg, neg_sq]

/-- Transposition of the matrix produces conjugate symmetry of the form. -/
theorem swap (a b : Grid 4 → ℂ) {x : Fourier} (hx : RealSymmetric x) :
    val b a x = conj (val a b x) := by
  unfold val
  rw [Complex.conj_tsum]
  refine ((Equiv.prodComm (Grid 4) (Grid 4)).tsum_eq
    (fun k : Mode => conj (b k.1) * a k.2 * (multiplier k : ℂ) * x k)).symm.trans ?_
  refine tsum_congr fun k => ?_
  simp only [Equiv.prodComm_apply, Prod.swap, multiplier_swap k.1 k.2, (hx k.1 k.2).2,
    map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm (conj (b k.2))]

private def reverseSigns : Mode ≃ Mode where
  toFun k := (-k.1,-k.2)
  invFun k := (-k.1,-k.2)
  left_inv k := by simp
  right_inv k := by simp

/-- Reversing both frequencies represents conjugating the test functions. -/
theorem flip_both (a b : Grid 4 → ℂ) {x : Fourier} (hx : RealSymmetric x) :
    val (flip a) (flip b) x = conj (val a b x) := by
  unfold val
  rw [Complex.conj_tsum]
  refine (reverseSigns.tsum_eq
    (fun k : Mode => conj (flip a k.1) * flip b k.2 * (multiplier k : ℂ) * x k)).symm.trans ?_
  refine tsum_congr fun k => ?_
  simp only [reverseSigns, Equiv.coe_fn_mk, flip, neg_neg, multiplier_neg, (hx k.1 k.2).1,
    map_mul, Complex.conj_ofReal]


end Critical.FourierForm
