import Critical.StayProbe

/-!
# Anisotropic commutator for the outer correctors

After a shift by q the Fourier symbol of the generator changes by at
most a constant times (1+|q|²)√λ. The short Green operator absorbs √λ.
We take Fourier coefficients before summing the commutator, so the
unbounded generator need never pass through an infinite sum.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000

namespace Commutator

private theorem freq_nn (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem single_sq (k : Grid 4) (i : Fin 4) :
    (periodicFrequency 1 k i)^2 ≤ frequency k :=
  Finset.single_le_sum (f := fun j => (periodicFrequency 1 k j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem difference {G : KineticMatrix} (h : matrixCube G (1/8)) (q k : Grid 4) :
    |matrixSymbol G (q+k) - matrixSymbol G k| ≤
      192*(1+frequency q)*Real.sqrt (matrixSymbol G k) := by
  let x := periodicFrequency 1 k
  let y := periodicFrequency 1 q
  let r := Real.sqrt (matrixSymbol G k)
  let A := 1+frequency q
  have ha : 0 ≤ A := add_nonneg zero_le_one (freq_nn _)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = matrixSymbol G k := Real.sq_sqrt ((matrixHeat G h).pos k).le
  have hl : 1 + frequency k ≤ 2*matrixSymbol G k := by
    have hh := h.elliptic (periodicFrequency 1 k)
    change frequency k / 2 ≤ matrixForm G (periodicFrequency 1 k) ∧ _ at hh
    rw [matrixSymbol]
    linarith only [hh.1]
  have hr' : 1 ≤ 2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hl,hs,freq_nn k]
  have hx (i) : |x i| ≤ 2*r := by
    have hh : (x i)^2 ≤ frequency k := single_sq k i
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith only [hh,hl,hs,freq_nn k]
  have hy (i) : |y i| ≤ A := by
    have hh : (y i)^2 ≤ frequency q := single_sq q i
    unfold A
    nlinarith only [hh,sq_abs (y i),sq_nonneg (|y i|-1),freq_nn q]
  have hyy (i j) : |y i| * |y j| ≤ A := by
    have hi : (y i)^2 ≤ frequency q := single_sq q i
    have hj : (y j)^2 ≤ frequency q := single_sq q j
    unfold A
    nlinarith only [hi,hj,sq_abs (y i),sq_abs (y j),sq_nonneg (|y i|-|y j|)]
  have he (i j) : |G i j| ≤ 2 := by
    have hh := abs_le.mp (h i j)
    rw [Matrix.one_apply] at hh
    split at hh <;> apply abs_le.mpr <;> constructor <;> linarith only [hh.1, hh.2]
  have hp (i j) : |G i j * (y i+x i) * (y j+x j) - G i j * x i * x j| ≤
      12*A*r := by
    rw [show G i j * (y i+x i) * (y j+x j) - G i j * x i * x j =
      G i j * (y i*y j+y i*x j+x i*y j) by ring,abs_mul]
    refine (mul_le_mul_of_nonneg_right (he i j) (abs_nonneg _)).trans ?_
    have h₁ := mul_le_mul (hy i) (hx j) (abs_nonneg _) ha
    have h₂ := mul_le_mul (hx i) (hy j) (abs_nonneg _) (mul_nonneg (by norm_num) hr)
    have h₃ := (abs_add_le (y i*y j+y i*x j) (x i*y j)).trans
      (add_le_add_right (abs_add_le (y i*y j) (y i*x j)) _)
    simp only [abs_mul] at h₃
    linarith only [h₁,h₂,h₃,hyy i j,mul_le_mul_of_nonneg_left hr' ha]
  have hadd (i) : periodicFrequency 1 (q+k) i = y i + x i := by
    simp [periodicFrequency,gridPoint,x,y,mul_add]
  calc
    _ = |∑ i, ∑ j, (G i j * (y i+x i) * (y j+x j) - G i j * x i * x j)| := by
      simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,hadd,Finset.sum_sub_distrib,x]
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 12*A*r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hp i j)
    _ = _ := by simp [A,r]; ring

private theorem green {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    Real.sqrt x * cutoffGreenSymbol t x ≤ Real.sqrt t := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt hx.le,sq,← mul_assoc,mul_comm x,cutoffGreenSymbol_mul_mass hx]
  exact (mul_le_of_le_one_left (cutoffGreenSymbol_pos ht hx).le
    (sub_le_self _ (freeHeatSymbol_pos _ _).le)).trans (cutoffGreenSymbol_le_time hx)

variable {Ω : Type*} (a : Setup Ω)

private def radius := a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length

private theorem radius_nn : 0 ≤ radius a :=
  add_nonneg (mul_nonneg a.i.positive.le (Real.sqrt_nonneg _))
    (mul_nonneg (sq_nonneg _) a.i.length_pos.le)

private def symbol (q k : Grid 4) : ℂ :=
  (((matrixSymbol a.G (q+k) - matrixSymbol a.G k) *
    cutoffGreenSymbol (a.i.ε^2*a.i.length) (matrixSymbol a.G k) : ℝ):ℂ)

private theorem symbol_bound (q k) : ‖symbol a q k‖ ≤ 192*(1+frequency q)*radius a := by
  have ht := mul_pos (sq_pos_of_pos a.i.positive) a.i.length_pos
  have hx : 0 < matrixSymbol a.G k := (matrixHeat a.G a.cube).pos k
  have hc := cutoffGreenSymbol_pos ht hx
  rw [symbol,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_right (difference a.cube q k) hc.le).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (add_nonneg zero_le_one (freq_nn _)))
  refine (green ht hx).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a.i.positive.le]
  exact le_add_of_nonneg_right ht.le

private def multiplier (q : Grid 4) : UnitTorusOperator :=
  torusFourierMultiplier (symbol a q)
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (freq_nn _)))
      (radius_nn a)) (symbol_bound a q)

private theorem multiplier_norm (q) : ‖multiplier a q‖ ≤ 192*(1+frequency q)*radius a := by
  unfold multiplier
  exact torusFourierMultiplier_norm_le _ _ _

private def monomial (q : Grid 4) : FieldSample := torusFourierMonomial (L := 1) q

private def M (q : Grid 4) : UnitTorusOperator := torusMultiplication (monomial q)

private theorem monomial_norm (q) : ‖monomial q‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  simp [monomial,torusFourierMonomial,norm_prod,Circle.norm_coe]

private theorem M_norm (q) : ‖M q‖ ≤ 1 :=
  (torusMultiplication_norm_le (monomial q)).trans (monomial_norm q)

private theorem M_shift (q k : Grid 4) :
    M q (torusOperatorMode 1 k) = torusOperatorMode 1 (q+k) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (monomial q) (torusOperatorMode 1 k),
    torusOperatorMode_coe (L := 1) k,torusOperatorMode_coe (L := 1) (q+k)]
    with x h₁ h₂ h₃
  rw [M,h₁,h₂,h₃]
  simp only [monomial,torusFourierMonomial,ContinuousMap.coe_mk,torusOperatorModeFn,
    inv_one,one_pow,Complex.ofReal_one,one_mul,Pi.add_apply,fourier_add,Finset.prod_mul_distrib]

private def coeff (k : Grid 4) := innerSL ℂ ((torusOperatorFourierBasis 1) k)

private theorem coeff_apply (k) (u : UnitTorusL2) :
    coeff k u = (torusOperatorFourierBasis 1).repr u k := by
  rw [HilbertBasis.repr_apply_apply]
  rfl

private theorem M_coeff (q : Grid 4) (x : UnitTorusL2) (k) :
    (torusOperatorFourierBasis 1).repr (M q x) (q+k) =
      (torusOperatorFourierBasis 1).repr x k := by
  rw [← coeff_apply,← coeff_apply]
  have h := (torusOperatorFourierBasis 1).hasSum_repr x
  apply ((h.mapL (M q)).mapL (coeff (q+k))).unique
  apply (h.mapL (coeff k)).congr_fun
  intro j
  simp only [map_smul,coeff,innerSL_apply,torusOperatorFourierBasis_apply,M_shift,
    orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1),add_right_inj]

variable {f : UnitTorusL2}

private def weight (f : UnitTorusL2) (q : Grid 4) :=
  (1 + frequency q)*‖coeff q f‖

private theorem summable_weight (hf : RealProbe f) : Summable (weight f) := by
  apply Summable.of_nonneg_of_le (fun q => mul_nonneg (add_nonneg zero_le_one (freq_nn q))
    (norm_nonneg _)) _ hf.2
  intro q
  change (1+frequency q)*‖coeff q f‖ ≤ _
  rw [coeff_apply]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (le_add_of_nonneg_right (freq_nn q))
    (by decide : (8:ℕ) ≠ 0)) (norm_nonneg _)

private theorem multiplication (hf : RealProbe f) (b : Probe f) (x : UnitTorusL2) :
    HasSum (fun q => coeff q f • M q x) (torusMultiplication b.ψ x) := by
  have hs : Summable (fun q => coeff q f • monomial q) := by
    apply Summable.of_norm_bounded _ (summable_weight hf)
    intro q
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((monomial_norm q).trans
      (le_add_of_nonneg_right (freq_nn q))) (norm_nonneg _)
  let A := torusMultiplication (∑' q, coeff q f • monomial q)
  have hA (y : UnitTorusL2) : HasSum (fun q => coeff q f • M q y) (A y) := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply,torusMultiplicationCLM_apply,A,M] using
      (hs.hasSum.mapL (torusMultiplicationCLM (L := 1))).mapL
        (ContinuousLinearMap.apply ℂ UnitTorusL2 y)
  have he (k) : A (torusOperatorMode 1 k) = torusMultiplication b.ψ (torusOperatorMode 1 k) := by
    have hm : torusMultiplication b.ψ (M k oneMode) = M k (torusMultiplication b.ψ oneMode) := by
      unfold M
      apply Lp.ext
      filter_upwards [torusMultiplication_coe b.ψ (torusMultiplication (monomial k) oneMode),
        torusMultiplication_coe (monomial k) (torusMultiplication b.ψ oneMode),
        torusMultiplication_coe b.ψ oneMode,torusMultiplication_coe (monomial k) oneMode]
        with z h₁ h₂ h₃ h₄
      rw [h₁,h₂,h₃,h₄,mul_left_comm]
    rw [b.repr,oneMode,M_shift,add_zero] at hm
    rw [hm]
    apply (hA _).unique
    apply (((torusOperatorFourierBasis 1).hasSum_repr f).mapL (M k)).congr_fun
    intro q
    simp only [map_smul,torusOperatorFourierBasis_apply,M_shift,coeff_apply,add_comm k q]
  have hx := (torusOperatorFourierBasis 1).hasSum_repr x
  have eq : A x = torusMultiplication b.ψ x := by
    apply (hx.mapL A).unique
    apply (hx.mapL (torusMultiplication b.ψ)).congr_fun
    intro k
    simp only [map_smul,torusOperatorFourierBasis_apply,he]
  rw [← eq]
  exact hA x

private def term (f u : UnitTorusL2) (q : Grid 4) :=
  coeff q f • M q (multiplier a q u)

private theorem term_norm (f u : UnitTorusL2) (q) :
    ‖term a f u q‖ ≤ (192*radius a*‖u‖) * weight f q := by
  have hh := ((M q).le_opNorm (multiplier a q u)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M_norm q)).trans
      (((multiplier a q).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (multiplier_norm a q) (norm_nonneg _))))
  rw [term,norm_smul,weight]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)

private theorem term_coeff (f u : UnitTorusL2) (l q) :
    coeff l (term a f u q) =
      (matrixSymbol a.G l : ℂ)*coeff l (coeff q f • M q (a.K u)) -
        coeff l (coeff q f • M q (a.D (a.K u))) := by
  obtain ⟨k,rfl⟩ : ∃ k, l = q+k := ⟨l-q, by abel⟩
  simp only [term,map_smul,coeff_apply,M_coeff,multiplier,torusFourierMultiplier_repr,
    Setup.D,matrixKinetic_repr,Setup.K_repr,symbol,Complex.ofReal_mul,Complex.ofReal_sub,
    smul_eq_mul]
  ring

private theorem series (hf : RealProbe f) (b : Probe f) (u : UnitTorusL2)
    (hs : Summable (term a f u)) : a.bracket b (a.K u) = ∑' q, term a f u q := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  have hx := (multiplication hf b (a.K u)).mapL (coeff l)
  have hy := (multiplication hf b (a.D (a.K u))).mapL (coeff l)
  have ht := (hx.mul_left (matrixSymbol a.G l:ℂ)).sub hy
  have he := ht.unique ((hs.hasSum.mapL (coeff l)).congr_fun (fun q => (term_coeff a f u l q).symm))
  rw [Setup.bracket,map_sub,lp.coeFn_sub,Pi.sub_apply,Setup.D,matrixKinetic_repr]
  simpa only [coeff_apply,Probe.mul,Setup.D] using he


end Commutator

open Commutator

/-- Uniform in the cutoff and in the full matrix cube. The constant only
depends on the test and is independent of its continuous representative. -/
theorem commutator {f : UnitTorusL2} (hf : RealProbe f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Probe f) {Ω : Type*} (a : Setup Ω) (u : UnitTorusL2),
      ‖a.bracket b (a.K u)‖ ≤ C*(a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length)*‖u‖ := by
  have hw := summable_weight hf
  refine ⟨192*(∑' q, Commutator.weight f q),mul_nonneg (by norm_num) (tsum_nonneg fun q =>
    mul_nonneg (add_nonneg zero_le_one (Commutator.freq_nn q)) (norm_nonneg _)),?_⟩
  intro b Ω a u
  have ht := hw.hasSum.mul_left (192*radius a*‖u‖)
  have hs : Summable (term a f u) := Summable.of_norm_bounded _ ht.summable (term_norm a f u)
  rw [series a hf b u hs]
  refine (hs.hasSum.norm_le_of_bounded ht (term_norm a f u)).trans_eq ?_
  rw [radius]
  ring

/-- A common test-dependent constant for multiplication, the free
generator and both commutators in the outer residual. -/
theorem probe_cost {f : UnitTorusL2} (hf : RealProbe f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Probe f) {Ω : Type*} (a : Setup Ω),
      ‖torusMultiplication b.ψ‖ ≤ C ∧ ‖a.D ⟨f,b.mem⟩‖ ≤ C ∧
        ∀ u, ‖a.bracket b (a.K u)‖ ≤ C*(a.i.ε * Real.sqrt a.i.length + a.i.ε^2*a.i.length)*‖u‖ := by
  obtain ⟨C,hC,hcomm⟩ := commutator hf
  let W := ∑' q, Commutator.weight f q
  have hw : HasSum (Commutator.weight f) W := (summable_weight hf).hasSum
  have hn : 0 ≤ W := tsum_nonneg fun q =>
    mul_nonneg (add_nonneg zero_le_one (Commutator.freq_nn q)) (norm_nonneg _)
  refine ⟨1+C+3/2*W,by linarith only [hn,hC],?_⟩
  intro b Ω a
  refine ⟨le_trans (b := W) ?_ (by linarith only [hn,hC]),
    le_trans (b := 3/2*W) ?_ (by linarith only [hC]),?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hn
    intro x
    apply (multiplication hf b x).norm_le_of_bounded (hw.mul_right ‖x‖)
    intro q
    rw [norm_smul]
    have hm := ((Commutator.M q).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((M_norm q).trans
        (le_add_of_nonneg_right (Commutator.freq_nn q))) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by unfold Commutator.weight; ring)
  · let e := torusOperatorFourierBasis 1
    apply (e.hasSum_repr (a.D ⟨f,b.mem⟩)).norm_le_of_bounded (hw.mul_left (3/2))
    intro q
    rw [norm_smul,e.orthonormal.norm_eq_one q,mul_one]
    unfold e
    have hp : 0 < matrixSymbol a.G q := (matrixHeat a.G a.cube).pos q
    rw [Setup.D,matrixKinetic_repr,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hp.le,Commutator.weight,coeff_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.cube.upper q) (norm_nonneg _)
  · intro u
    exact (hcomm b a u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hn]) (radius_nn a)) (norm_nonneg _))

end Critical.Trajectory.FirstContact.Outer
