import PaperAlignment.ShapeBubbleGrid

/-! The estimates are uniform on the physical diagonal. It suffices that
ℓ² ≤ ε⁻¹ and |Q-I| ≤ ℓ⁻³. In particular this covers ℓ ≍ N^(1/100)
and deviations of order N⁻¹ or N⁻¹ᐟ² with arbitrary fixed constants. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

variable {L ℓ : ℝ} {M : KineticMatrix}

def gridPrice (m : UnitTorusMollifier) :=
  8*(imageCost+1) + 128*m.radius^2 + 33*(1+|profilePart m / 2|)

theorem gridPrice_nonneg : 0 ≤ gridPrice m := by
  have hh := image_nonneg
  unfold gridPrice
  positivity

theorem grid_budget (hℓ : 1 ≤ ℓ) (hL : ℓ^2 ≤ L) :
    budget m L ℓ (1/ℓ^3) (profilePart m / 2) ≤ gridPrice m / ℓ^2 := by
  have hp := zero_lt_one.trans_le hℓ
  have hh := image_nonneg
  have hu : 0 < L := lt_of_lt_of_le (by positivity) hL
  have he : Real.log ℓ + |profilePart m / 2| ≤ (1+|profilePart m / 2|)*ℓ := by
    linarith only [Real.log_le_sub_one_of_pos hp,
      mul_le_mul_of_nonneg_left hℓ (abs_nonneg (profilePart m / 2))]
  unfold budget gridPrice
  rw [add_div,add_div]
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 8*(imageCost+1)*ℓ^2)
      (by positivity) (pow_le_pow_left₀ (sq_nonneg ℓ) hL 2)).trans_eq ?_
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 33*(1/ℓ^3))).trans_eq ?_
    field_simp
    ring

theorem one_grid :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ Q : Entries,
      matrixCube (Matrix.of Q) (1/ℓ^3) →
        HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q))
          (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q)) ∧
        |sumZ m L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q) - d₀*Real.log ℓ - B m Q| ≤ C/ℓ^2 := by
  obtain ⟨D,hD,hd⟩ := near_origin m
  refine ⟨gridPrice m + D,add_pos_of_nonneg_of_pos (gridPrice_nonneg m) hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (8*m.radius)]
    with ℓ hh hℓ hr L hL Q hQ
  have ht : 1 ≤ ℓ := by linarith
  have hs : ℓ ≤ ℓ^2 := by nlinarith
  have hw : 1/ℓ^3 ≤ (1/32:ℝ) :=
    one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (32:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) hℓ 3))
  have hi : matrixCube 1 (1/ℓ^3) := fun i j => by
    rw [sub_self,abs_zero]; positivity
  obtain ⟨hz,hb⟩ := matrix_part_explicit m (by nlinarith : 0 < L)
    (hr.trans (hs.trans hL)) ht (by nlinarith) (by positivity) hw hQ hi
    d₀_range.1 d₀_range.2 (by rw [Matrix.det_one,Real.sqrt_one,mul_one])
  refine ⟨hz,?_⟩
  rw [show sumZ m L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q) - d₀*Real.log ℓ - B m Q =
      (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) (Matrix.of Q) - d₀*(Real.log ℓ + profilePart m / 2)) -
        (B m Q - B m origin) by rw [origin_B]; ring,add_div]
  refine (abs_sub _ _).trans (add_le_add (hb.trans (grid_budget m ht hL)) ?_)
  exact (hh Q hQ).trans (div_le_div_of_nonneg_left hD.le (by positivity)
    (pow_le_pow_right₀ ht (by decide)))

end Critical.TwoLoop.Return.FinitePart.Mixing
end
