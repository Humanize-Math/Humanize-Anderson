import PaperAlignment.ShapeBubblePrice

/-! Initial covariance variation. The physical heat time is (εℓ)², with
ε = 1/L. Derivatives are within the closed interval, so both endpoints
are included. All constants are chosen before ℓ,L,Q and before cutting
the interval into pieces. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}


def along (t : ℝ) : UnitTorusMollifier :=
  if ht : t ∈ Icc (0:ℝ) 1 then segment m n t ht else m

theorem along_eq (ht : t ∈ Icc (0:ℝ) 1) : along m n t = segment m n t ht :=
  dif_pos ht

theorem finite_within (hQ : Q ∈ interior) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => B (along m n s) Q) (finiteSpeed m n Q t) (Icc 0 1) t := by
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      B (along m n s) Q = polynomial (finiteNodes m n Q) s := by
    rw [along_eq m n hs,finite_value m n hs hQ]
  exact (finite_deriv m n Q t).hasDerivWithinAt.congr he (he _ ht)

theorem correction_within (hQ : Q ∈ interior) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun s => C (along m n s) Q) (-finiteSpeed m n Q t / d Q) (Icc 0 1) t := by
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      C (along m n s) Q = extend m n s Q := by
    rw [along_eq m n hs,agreement m n hs hQ]
  exact (correction_deriv m n Q t).hasDerivWithinAt.congr he (he _ ht)

def physical (L ℓ : ℝ) (Q : Entries) (t : ℝ) : ℝ :=
  sumZ (along m n t) L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q)

theorem shapeB :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ Q : Entries,
      matrixCube (Matrix.of Q) (1/ℓ^3) → Q ∈ interior ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        HasSum (lattice (along m n t) L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q))
          (physical m n L ℓ Q t) ∧
        HasDerivWithinAt (physical m n L ℓ Q) (gridSpeed m n L ℓ (Matrix.of Q) t) (Icc 0 1) t ∧
        HasDerivWithinAt (fun s => B (along m n s) Q) (finiteSpeed m n Q t) (Icc 0 1) t ∧
        |gridSpeed m n L ℓ (Matrix.of Q) t - finiteSpeed m n Q t| ≤ K/ℓ^2) ∧
      ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
        |(physical m n L ℓ Q b - B (along m n b) Q) -
         (physical m n L ℓ Q a - B (along m n a) Q)| ≤ K/ℓ^2 * (b-a) := by
  choose D _ hD using fun i => one_grid (sample m n i)
  obtain ⟨C,hC,h⟩ := uniform_nodes D
  obtain ⟨W,hW,hw⟩ := change_bound
  refine ⟨W*C,mul_pos hW hC,?_⟩
  filter_upwards [eventually_all.mpr hD,eventually_ge_atTop (4:ℝ)] with ℓ hd hℓ L hL Q hQ
  have hi : Q ∈ interior := by
    rw [interior,mem_ball,dist_eq_norm]
    exact (norm_entries hQ).trans_lt (one_div_lt_one_div_of_lt (by norm_num)
      (lt_of_lt_of_le (by norm_num : (32:ℝ) < 4^3) (pow_le_pow_left₀ (by norm_num) hℓ 3)))
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (lattice (along m n t) L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q))
        (polynomial (gridNodes m n L ℓ (Matrix.of Q)) t) := by
    rw [along_eq m n ht]
    exact grid_hasSum m n (fun i => (hd i L hL Q hQ).1) ht
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      physical m n L ℓ Q s = polynomial (gridNodes m n L ℓ (Matrix.of Q)) s := (hz _ hs).tsum_eq
  have hs : ∀ t ∈ Icc (0:ℝ) 1,
      |gridSpeed m n L ℓ (Matrix.of Q) t - finiteSpeed m n Q t| ≤ W*C/ℓ^2 := by
    intro t ht
    rw [mul_div_assoc]
    refine slope_bound (c := d₀ * Real.log ℓ) (hw t ht) (by positivity) ?_
    exact fun i => (hd i L hL Q hQ).2.trans (div_le_div_of_nonneg_right (h i) (sq_nonneg _))
  refine ⟨hi,?_,?_⟩
  · intro t ht
    refine ⟨?_,(grid_deriv m n L ℓ (Matrix.of Q) t).hasDerivWithinAt.congr he
      (he _ ht),finite_within m n hi ht,hs t ht⟩
    rw [he t ht]
    exact hz t ht
  intro a ha b hb hab
  rw [he a ha,he b hb,along_eq m n ha,along_eq m n hb,finite_value m n ha hi,finite_value m n hb hi]
  exact step_bound (u := gridNodes m n L ℓ (Matrix.of Q)) (v := finiteNodes m n Q) hs ha hb hab

end Critical.TwoLoop.Return.FinitePart.Mixing
end
