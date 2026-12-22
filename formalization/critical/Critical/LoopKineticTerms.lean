import Critical.LoopKineticError
import Critical.LoopScalar

/-! Spectral terms for the two kinetic derivatives. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)

def firstTerm (m : UnitTorusMollifier) (ε τ : ℝ) (Q H : KineticMatrix) (k : I) :=
  covariance m ε k * response τ Q H k

def secondTerm (m : UnitTorusMollifier) (ε τ : ℝ) (Q H : KineticMatrix) (k : I) :=
  let c := covariance m ε k
  4*(c^2+c)*cutoffGreenSymbol τ (matrixSymbol Q k)*response τ Q H k

def mass (m : UnitTorusMollifier) (ε τ : ℝ) (Q H : KineticMatrix) :=
  ∑' k, firstTerm m ε τ Q H k

def variance (m : UnitTorusMollifier) (ε τ : ℝ) (Q H : KineticMatrix) :=
  ∑' k, secondTerm m ε τ Q H k

theorem first_at (ε τ t : ℝ) (Q H : KineticMatrix) (k : I)
    (hp : matrixCube (Q+t • H) (1/8)) :
    HasDerivAt (fun s => first m ε τ (Q+s • H) k) (firstTerm m ε τ (Q+t • H) H k) t :=
  (response_deriv τ t Q H k (symbol_pos hp k)).const_mul _

theorem second_at (ε τ t : ℝ) (Q H : KineticMatrix) (k : I)
    (hp : matrixCube (Q+t • H) (1/8)) :
    HasDerivAt (fun s => lattice m ε τ (Q+s • H) k) (secondTerm m ε τ (Q+t • H) H k) t := by
  convert ((response_deriv τ t Q H k (symbol_pos hp k)).pow 2).const_mul
    (2*(covariance m ε k^2 + covariance m ε k)) using 1
  simp only [secondTerm,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem response_le (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (k : I) :
    |response τ Q H k| ≤ 8*R * cutoffGreenSymbol τ (matrixSymbol Q k) :=
  slope_bound ht (symbol_pos hQ k) (lower hQ k) hr (tangent_bound hr hH k)

theorem green_le (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (k : I) :
    cutoffGreenSymbol τ (matrixSymbol Q k) ≤ 2*cutoffGreenSymbol τ (matrixSymbol 1 k) := by
  rw [matrixSymbol_one]
  have hb := massiveFrequency_pos zero_lt_one k
  have ha := symbol_pos hQ k
  have hc := cutoffGreenSymbol_pos ht ha
  have hd := cutoffGreenSymbol_pos ht hb
  rcases le_total (matrixSymbol Q k) (massiveFrequency 1 k) with hh | hh
  · apply le_of_mul_le_mul_right _ (half_pos hb)
    refine (mul_le_mul_of_nonneg_left (lower hQ k) hc.le).trans
      ((ordered ht ha hh).2.trans_eq (by ring))
  exact (ordered ht hb hh).1.trans (by linarith only [hd])

theorem first_le_self (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |firstTerm m ε τ Q H k| ≤ 8*R*first m ε τ Q k := by
  rw [firstTerm,abs_mul,abs_of_nonneg (covariance_nn _ _ _),first,mul_left_comm (8*R)]
  exact mul_le_mul_of_nonneg_left (response_le ht hQ hr hH _) (covariance_nn _ _ _)

theorem first_le_unit (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |firstTerm m ε τ Q H k| ≤ 16*R*first m ε τ 1 k := by
  refine (first_le_self m ht hQ hr hH _ _).trans ?_
  unfold first
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (green_le ht hQ k) (covariance_nn _ _ _)) (by positivity : 0 ≤ 8*R)).trans_eq (by ring)

theorem second_le_self (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |secondTerm m ε τ Q H k| ≤ 16*R*lattice m ε τ Q k := by
  have hc := covariance_nn m ε k
  have hg := cutoffGreenSymbol_pos ht (symbol_pos hQ k)
  simp only [secondTerm,lattice]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(covariance m ε k^2+covariance m ε k) *
    cutoffGreenSymbol τ (matrixSymbol Q k))]
  exact (mul_le_mul_of_nonneg_left (response_le ht hQ hr hH _) (by positivity)).trans_eq (by ring)

theorem second_le_unit (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |secondTerm m ε τ Q H k| ≤ 64*R*lattice m ε τ 1 k := by
  have hc := covariance_nn m ε k
  have hg := cutoffGreenSymbol_pos ht (symbol_pos hQ k)
  refine (second_le_self m ht hQ hr hH _ _).trans ?_
  simp only [lattice]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg.le (green_le ht hQ k) 2)
    (by positivity : 0 ≤ 2*(covariance m ε k^2+covariance m ε k)))
    (by positivity : 0 ≤ 16*R)).trans_eq ?_
  ring

end Critical.TwoLoop.Return.Kinetic
