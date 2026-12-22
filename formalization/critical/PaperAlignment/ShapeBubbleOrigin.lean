import PaperAlignment.ShapeBubbleEstimate

/-! The origin can replace the slowly varying measurement in the finite
part of the initial covariance derivative. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}


theorem finite_origin_size :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc (0:ℝ) 1, |finiteSpeed m n origin t| ≤ D := by
  obtain ⟨C,hC,hc⟩ := uniform_nodes (fun i => |finiteNodes m n origin i|)
  obtain ⟨W,hW,hw⟩ := change_bound
  refine ⟨W*C,mul_pos hW hC,?_⟩
  intro t ht
  have he := slope_bound (u := finiteNodes m n origin) (v := fun _ => 0) (c := 0)
    (hw t ht) hC.le (fun i => by simpa only [sub_zero] using hc i)
  simpa only [finiteSpeed,slope,mul_zero,Finset.sum_const_zero,sub_zero] using he

theorem finite_origin_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ Q : Entries, matrixCube (Matrix.of Q) (1/ℓ^3) →
      ∀ t ∈ Icc (0:ℝ) 1, |finiteSpeed m n Q t - finiteSpeed m n origin t| ≤ K/ℓ^3 := by
  choose D _ hD using fun i => near_origin (sample m n i)
  obtain ⟨C,hC,h⟩ := uniform_nodes D
  obtain ⟨W,hW,hw⟩ := change_bound
  refine ⟨W*C,mul_pos hW hC,?_⟩
  filter_upwards [eventually_all.mpr hD,eventually_ge_atTop (1:ℝ)] with ℓ hd hℓ Q hQ t ht
  rw [mul_div_assoc]
  refine slope_bound (c := 0) (hw t ht) (by positivity) ?_
  intro i
  rw [sub_zero]
  exact (hd i Q hQ).trans (div_le_div_of_nonneg_right (h i) (by positivity))

theorem grid_origin_error :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ L ≥ ℓ^2, ∀ Q : Entries,
      matrixCube (Matrix.of Q) (1/ℓ^3) → Q ∈ interior ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        |gridSpeed m n L ℓ (Matrix.of Q) t - finiteSpeed m n origin t| ≤ K/ℓ^2 := by
  obtain ⟨U,hU,hu⟩ := shapeB m n
  obtain ⟨V,hV,hv⟩ := finite_origin_error m n
  refine ⟨U+V,add_pos hU hV,?_⟩
  filter_upwards [hu,hv,eventually_ge_atTop (1:ℝ)] with ℓ hh hd hℓ L hL Q hQ
  obtain ⟨hi,hb,_⟩ := hh L hL Q hQ
  refine ⟨hi,?_⟩
  intro t ht
  rw [add_div]
  refine (abs_sub_le _ (finiteSpeed m n Q t) _).trans (add_le_add (hb t ht).2.2.2 ?_)
  exact (hd Q hQ t ht).trans (div_le_div_of_nonneg_left hV.le (by positivity)
    (pow_le_pow_right₀ hℓ (by decide)))

theorem near_tensor {η : ℝ} {G : KineticMatrix}
    (hQ : matrixCube (Matrix.of Q) η) (hG : matrixCube G η) (i j : Fin 4) :
    |G i j - tensor Q i j| ≤ 2*η := by
  have hj := hQ j i
  rw [show (1:KineticMatrix) j i = (1:KineticMatrix) i j by simp [Matrix.one_apply,eq_comm]] at hj
  rw [tensor,Matrix.of_apply]
  have hi := hQ i j
  rw [Matrix.of_apply] at hi hj
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hj,abs_le.mp hi,abs_le.mp (hG i j)],
    by linarith only [abs_le.mp hj,abs_le.mp hi,abs_le.mp (hG i j)]⟩

end Critical.TwoLoop.Return.FinitePart.Mixing
end
