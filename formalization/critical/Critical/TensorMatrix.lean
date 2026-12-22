import Critical.TensorSymbol
import Critical.GapComparison
import Mathlib.Data.Matrix.Basic

/-!
# Four dimensional kinetic tensors on the identity cube

The Fourier symbol of 1 − div(G grad) is 1 + pᵀGp. Bounding every
entry of G − H by ε changes the quadratic form by at most 4ε|p|².
For symmetric matrices, bounds on the ten upper triangular entries
suffice. The same estimate supplies both the kinetic generator and
the reference matrix for the screened gap comparison.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

abbrev KineticMatrix := Matrix (Fin 4) (Fin 4) ℝ

def matrixForm (G : KineticMatrix) (x : Coordinates 4) : ℝ :=
  ∑ i, ∑ j, G i j * x i * x j

def matrixSymbol (G : KineticMatrix) (k : Grid 4) : ℝ :=
  1 + matrixForm G (periodicFrequency 1 k)

def matrixCube (G : KineticMatrix) (ε : ℝ) : Prop :=
  ∀ i j, |G i j - (1:KineticMatrix) i j| ≤ ε

variable {G H : KineticMatrix} {ε δ : ℝ}

theorem matrixCube_of_upper (hs : ∀ i j, G i j = G j i)
    (hu : ∀ i j, i ≤ j → |G i j - (1:KineticMatrix) i j| ≤ ε) : matrixCube G ε := by
  intro i j
  rcases le_total i j with hij | hji
  · exact hu i j hij
  · rw [hs i j]
    simpa only [Matrix.one_apply,eq_comm (a := j) (b := i)] using hu j i hji

theorem matrixForm_one (x : Coordinates 4) : matrixForm 1 x = squareSum x := by
  simp [matrixForm,Matrix.one_apply,ite_mul,squareSum,sq]

theorem matrixSymbol_one (k : Grid 4) : matrixSymbol 1 k = massiveFrequency 1 k := by
  rw [matrixSymbol,matrixForm_one]
  rfl

theorem matrixForm_change (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (x : Coordinates 4) : |matrixForm G x - matrixForm H x| ≤ 4*ε*squareSum x := by
  have hb (i j) : |(G i j - H i j)*x i*x j| ≤ ε/2*((x i)^2 + (x j)^2) := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _)).trans ?_
    have hh := mul_nonneg he (sq_nonneg (|x i| - |x j|))
    rw [sub_sq,sq_abs,sq_abs] at hh
    linarith only [hh]
  calc
    _ = |∑ i, ∑ j, (G i j - H i j)*x i*x j| := by
      simp only [matrixForm,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, ε/2*((x i)^2 + (x j)^2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb i j)
    _ = 4*ε*squareSum x := by
      simp only [squareSum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

theorem matrixSymbol_change (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε)
    (k : Grid 4) : |matrixSymbol G k - matrixSymbol H k| ≤ 4*ε*frequency k := by
  rw [matrixSymbol,matrixSymbol,add_sub_add_left_eq_sub]
  exact matrixForm_change he h _

theorem matrixCube.bound (h : matrixCube G ε) (he : 0 ≤ ε) (k : Grid 4) :
    |matrixSymbol G k - massiveFrequency 1 k| ≤ 4*ε*frequency k := by
  rw [← matrixSymbol_one]
  exact matrixSymbol_change he h k

theorem matrixCube.elliptic (h : matrixCube G (1/8)) (x : Coordinates 4) :
    squareSum x/2 ≤ matrixForm G x ∧ matrixForm G x ≤ (3/2)*squareSum x := by
  have hb := matrixForm_change (by norm_num : (0:ℝ) ≤ 1/8) (H := 1) h x
  rw [matrixForm_one] at hb
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  constructor <;> linarith only [hl,hu]

theorem matrixCube.ratio (h : matrixCube G (1/8)) (k : Grid 4) :
    |matrixSymbol G k / massiveFrequency 1 k - 1| ≤ 1/2 := by
  have hf := massiveFrequency_pos zero_lt_one k
  have he : massiveFrequency 1 k = 1 + frequency k := rfl
  rw [div_sub_one hf.ne',abs_div,abs_of_pos hf,div_le_iff₀ hf]
  linarith only [h.bound (by norm_num) k,he]

def matrixKinetic (G : KineticMatrix) (h : matrixCube G (1/8)) : Kinetic :=
  symbolKinetic (matrixSymbol G) h.ratio

theorem matrixKinetic_repr (h : matrixCube G (1/8)) (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((matrixKinetic G h).D u) k =
      (matrixSymbol G k:ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k :=
  symbolKinetic_repr _ _ u k

theorem matrixCube.upper (h : matrixCube G (1/8)) (k : Grid 4) :
    matrixSymbol G k ≤ 3/2*massiveFrequency 1 k := by
  have he : massiveFrequency 1 k = 1 + frequency k := rfl
  linarith only [he,(abs_le.mp (h.bound (by norm_num) k)).2]

def matrixHeat (G : KineticMatrix) (h : matrixCube G (1/8)) : RealAxis.HeatSymbol where
  ω := matrixSymbol G
  lower k := by
    have he : massiveFrequency 1 k = 1 + frequency k := rfl
    linarith only [he,(abs_le.mp (h.bound (by norm_num) k)).1]
  upper k := by
    have he : massiveFrequency 1 k = 1 + frequency k := rfl
    linarith only [he,(abs_le.mp (h.bound (by norm_num) k)).2,massiveFrequency_ge 1 k]

theorem matrixHeat_near (h : matrixCube G (1/8)) (hd : 0 < δ)
    (hh : matrixCube G (δ/256)) : Screen.Near (matrixHeat G h) δ := by
  intro k
  have hh' := (abs_le.mp (hh.bound (by positivity) k)).1
  change (1-δ/64)*massiveFrequency 1 k ≤ matrixSymbol G k
  rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hh' ⊢
  linarith only [hh',hd]

/-- The screened and the spectral constructions use the same generator. -/
theorem matrixKinetic_eq_heat (h : matrixCube G (1/8)) :
    (matrixKinetic G h).D = (matrixHeat G h).D := by
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [matrixKinetic_repr,RealAxis.HeatSymbol.D_repr]
  rfl

/-- Relative cost of varying the principal matrix while keeping the
underlying Fourier domain fixed. -/
theorem matrixKinetic_change (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (he : 0 ≤ ε) (h : ∀ i j, |G i j - H i j| ≤ ε) (u : UnitTorusDomain) :
    ‖(matrixKinetic G hG).D u - (matrixKinetic H hH).D u‖ ≤
      4*ε*‖torusFreeGenerator 1 u‖ := by
  let b (k : Grid 4) : ℂ := ↑((matrixSymbol G k - matrixSymbol H k) / massiveFrequency 1 k)
  have hc : 0 ≤ 4*ε := by positivity
  have hb (k) : ‖b k‖ ≤ 4*ε := by
    have hf := massiveFrequency_pos zero_lt_one k
    unfold b
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hf,div_le_iff₀ hf]
    refine (matrixSymbol_change he h k).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact le_add_of_nonneg_left zero_le_one
  let T : UnitTorusOperator := torusFourierMultiplier b hc hb
  have ht : (matrixKinetic G hG).D u - (matrixKinetic H hH).D u =
      T (bareDomainOperator 1 u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply,matrixKinetic_repr,
      T,torusFourierMultiplier_repr,bareDomainOperator_repr,b,← mul_assoc,← Complex.ofReal_mul,
      div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne',Complex.ofReal_sub,sub_mul]
  rw [ht,show bareDomainOperator 1 = torusFreeGenerator 1 by simp [bareDomainOperator]]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le b hc hb) (norm_nonneg _))


end Critical.Modes

