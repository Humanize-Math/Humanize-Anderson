import Critical.OriginMatrixLine

/-! Discrete shifts of the matrix variation applied to the inverse
of the free screened operator. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference.GreenJet
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 320000
variable {x v m u t r A B D E : ℝ} {Q G : KineticMatrix}
local notation "I" => Grid 4
local notation "K" => cutoffGreenSymbol
local notation "H" => freeHeatSymbol

local notation "X" => Coordinates 4
def symbol (G Q : KineticMatrix) (t : ℝ) (j : I) :=
  (matrixSymbol G j - matrixSymbol 1 j) * K t (matrixSymbol Q j)

theorem form_line (G : KineticMatrix) (v w : X) (z : ℝ) :
    poly (1+matrixForm G v) (linear G v w) (matrixForm G w) z =
      1+matrixForm G (v+z • w) := by
  simpa only [one_mul] using interpolate G v w 1 z

theorem form_diff (G : KineticMatrix) (v w : X) (z : ℝ) :
    poly (matrixForm G v-matrixForm 1 v) (linear G v w-linear 1 v w)
      (matrixForm G w-matrixForm 1 w) z =
      matrixForm G (v+z • w)-matrixForm 1 (v+z • w) := by
  have he := form_line G v w z
  have ht := form_line 1 v w z
  unfold poly at he ht ⊢
  linarith only [he,ht]

theorem relative (hr : 0 ≤ r) (hg : matrixCube G r) (hq : matrixCube Q (1/8)) (v : X) :
    |matrixForm G v-matrixForm 1 v| ≤ 8*r*(1+matrixForm Q v) := by
  refine (matrixForm_change hr hg _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hq.elliptic v).1 hr,hr]

theorem symbol_bound (hr : 0 ≤ r) (hg : matrixCube G r) (hq : matrixCube Q (1/8))
    (ht : 0 < t) (j : I) :
    |symbol G Q t j| ≤ 8*r := by
  have hx : 0 < matrixSymbol Q j := (matrixHeat Q hq).pos j
  have hv : |matrixSymbol G j-matrixSymbol 1 j| ≤ 8*r*matrixSymbol Q j := by
    rw [matrixSymbol,matrixSymbol,add_sub_add_left_eq_sub]
    exact relative hr hg hq _
  have hp := cutoffGreenSymbol_pos ht hx
  rw [symbol,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right hv hp.le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (charge _ hx)

theorem changes (hr : 0 ≤ r) (hg : matrixCube G r) (hq : matrixCube Q (1/8))
    (ht : 0 < t) (j k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    |symbol G Q t (k+j)-symbol G Q t j| ≤ 1280*r*Real.sqrt t ∧
    |symbol G Q t (k+j)-2*symbol G Q t j+symbol G Q t (j-k)| ≤ 100000*r*t := by
  let v := periodicFrequency 1 j
  let w := periodicFrequency 1 k
  change squareSum w ≤ 128 at hk
  have hl : Line (1+matrixForm Q v) (linear Q v w) (matrixForm Q w)
      (matrixForm G v-matrixForm 1 v) (linear G v w-linear 1 v w)
      (matrixForm G w-matrixForm 1 w) r := by
    refine ⟨hr,?_,?_,?_,?_⟩
    · constructor <;> linarith only [hq.elliptic w,squareSum_nonneg w,hk]
    · refine (matrixForm_change hr hg _).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hk hr]
    · intro z
      rw [form_line]
      linarith only [(hq.elliptic (v+z • w)).1, squareSum_nonneg (v+z • w)]
    · intro z
      rw [form_line,form_diff]
      exact relative hr hg hq _
  have h₁ : v+(1:ℝ) • w = periodicFrequency 1 (k+j) := by
    ext a
    simp [v,w,periodicFrequency,gridPoint,mul_add,add_comm]
  have h₂ : v+(-1:ℝ) • w = periodicFrequency 1 (j-k) := by
    ext a
    simp [v,w,periodicFrequency,gridPoint,mul_add,mul_sub,sub_eq_add_neg]
  have hh := hl.differences ht
  simp only [form_diff,form_line,h₁,h₂,zero_smul,add_zero] at hh
  simpa only [symbol,matrixSymbol,add_sub_add_left_eq_sub] using hh

end Critical.TwoLoop.Return.Difference.GreenJet
