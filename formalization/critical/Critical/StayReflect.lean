import Critical.StaySums

/-!
# The pairing terms in the centered quadratic corrector

The diagonal and the reflected pairing are involutions on the full
frequency lattice. Either can leave a finite summation set. The two
squares in the product estimate are therefore summed in opposite
orders, charging only the frequencies actually in the set.
-/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass Modes
set_option maxHeartbeats 1300000

def pairWeight (c S : ℝ) (G : KineticMatrix) (j : Grid 4) :=
  Real.exp (-c*S*matrixSymbol G j)

/-- The extra factor is applied only to the connected part. Summing
that part uses two first-power Green sums, leaving the loss from the
square sum available to pay for localization of the fourth moment. -/
def pairMajor (c S g : ℝ) (G : KineticMatrix) (k l i j : Grid 4) :=
  pairWeight c S G i * pairWeight c S G j *
    ((if i = j then 1 else 0) + (if i = l+k-j then 1 else 0) + S^2*g^(-1/16:ℝ) : ℝ)

theorem involution_bound (x : Grid 4 → ℝ) (t : Finset (Grid 4))
    (r : Grid 4 → Grid 4) (hr : Function.Involutive r) :
    (∑ i ∈ t, ∑ j ∈ t, x i*x j*(if i = r j then 1 else 0 : ℝ)) ≤
      ∑ i ∈ t, (x i)^2 := by
  have he (i j : Grid 4) : i = r j ↔ j = r i := by
    constructor <;> intro h <;> rw [h,hr]
  let Y (i j : Grid 4) := (x i)^2 * (if i = r j then 1 else 0 : ℝ)
  have hy : (∑ i ∈ t, ∑ j ∈ t, Y i j) ≤ ∑ i ∈ t, (x i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    simp only [Y,he i,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hx : 2 * (∑ i ∈ t, ∑ j ∈ t, x i*x j*(if i = r j then 1 else 0 : ℝ)) ≤
      ∑ i ∈ t, ∑ j ∈ t, (Y i j + Y j i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only [Y]
    simp only [he i j]
    split
    · simp only [mul_one]
      nlinarith only [sq_nonneg (x i-x j)]
    · simp
  simp only [Finset.sum_add_distrib] at hx
  have hs : (∑ i ∈ t, ∑ j ∈ t, Y j i) = ∑ i ∈ t, ∑ j ∈ t, Y i j :=
    Finset.sum_comm
  linarith only [hs,hx,hy]

variable {c S g : ℝ} {G : KineticMatrix}

theorem pairWeight_le (hc : 0 < c) (hG : matrixCube G (1/8)) (hs : 0 < S)
    (j : Grid 4) : pairWeight c S G j ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs.le) ((matrixHeat G hG).pos j).le)

theorem pair_sum (hc : 0 < c) (hG : matrixCube G (1/8))
    (hs : 0 < S) (hg : 0 < g) (hu : g ≤ 1) (k l : Grid 4) (t : Finset (Grid 4)) :
    S^2 * (∑ i ∈ t, ∑ j ∈ t, greenSymbol G S g i * greenSymbol G S g j *
      pairMajor c S g G k l i j) ≤ (2*greenCost c + (greenCost c)^2)*g^(-1/16:ℝ) := by
  let x (i : Grid 4) := pairWeight c S G i * greenSymbol G S g i
  have hx (i : Grid 4) : 0 ≤ x i := mul_nonneg (Real.exp_pos _).le
    (div_nonneg (cutoffGreenSymbol_pos (div_pos hs (sq_pos_of_pos hg))
      ((matrixHeat G hG).pos i)).le hs.le)
  obtain ⟨h₁,h₂,_⟩ := green_sums hc hG hs hg hu t
  have hsq : S^2 * (∑ i ∈ t, (x i)^2) ≤ greenCost c * g^(-1/16:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _)) h₂
    intro i _
    rw [show (x i)^2 = (pairWeight c S G i)^2 * (greenSymbol G S g i)^2 from mul_pow _ _ _]
    exact mul_le_mul_of_nonneg_right
      ((sq (pairWeight c S G i)).trans_le
        (mul_le_of_le_one_left (Real.exp_pos _).le (pairWeight_le hc hG hs i))) (sq_nonneg _)
  let A (r : Grid 4 → Grid 4) :=
    ∑ i ∈ t, ∑ j ∈ t, x i*x j*(if i = r j then 1 else 0 : ℝ)
  have ha (r) (hr : Function.Involutive r) :
      S^2 * A r ≤ greenCost c * g^(-1/16:ℝ) :=
    (mul_le_mul_of_nonneg_left (involution_bound x t r hr) (sq_nonneg _)).trans hsq
  have hdiag := ha id (fun _ => rfl)
  have href := ha (fun j => l+k-j) (fun j => sub_sub_cancel (l+k) j)
  have hrest : (S^2 * ∑ i ∈ t, x i)^2 * g^(-1/16:ℝ) ≤
      (greenCost c)^2 * g^(-1/16:ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => hx i)) h₁ 2) (by positivity)
  have he :
      (∑ i ∈ t, ∑ j ∈ t, greenSymbol G S g i * greenSymbol G S g j *
        pairMajor c S g G k l i j) =
      A id + A (fun j => l+k-j) + (∑ i ∈ t, x i)^2*S^2*g^(-1/16:ℝ) := by
    have hm : (∑ i ∈ t, x i)^2*S^2*g^(-1/16:ℝ) = ∑ i ∈ t, ∑ j ∈ t, x i*x j*S^2*g^(-1/16:ℝ) := by
      rw [sq (∑ i ∈ t, x i)]
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    rw [hm]
    simp only [A,id_eq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold pairMajor x
    ring
  rw [he]
  linarith only [hdiag,href,hrest]

end Critical.Stay
