import Critical.LoopCut
import Critical.LoopCovariance

/-! The other physical contraction Iε is absolutely convergent
and at most a constant times ε⁻². The bound is uniform in the
whole kinetic cube, also for the first partial heat step. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

def first (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (k : Grid 4) :=
  covariance m ε k * cutoffGreenSymbol τ (matrixSymbol Q k)

theorem first_nn (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (ε : ℝ) (k : Grid 4) :
    0 ≤ first m ε τ Q k :=
  mul_nonneg (covariance_nn _ _ _)
    (cutoffGreenSymbol_pos ht ((matrixHeat Q hQ).pos k)).le

theorem first_le (ht : 0 < τ) (hu : τ ≤ 1) (hQ : matrixCube Q (1/8)) (ε : ℝ)
    (ha : a ≤ 1) (k : Grid 4) :
    first m ε τ Q k ≤ 2*(covariance m ε k * a + rest a k) := by
  refine (mul_le_mul_of_nonneg_left (scalar_matrix hQ ht hu a k) (covariance_nn m ε k)).trans ?_
  rw [mul_left_comm,mul_add (covariance m ε k)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_left (rest_nonneg ha k) (spectrum_range _ _).2)) (by norm_num)

theorem first_control :
    ∃ C ≥ (0:ℝ), ∀ {L τ : ℝ} {Q : KineticMatrix}, 2 ≤ L → 4*m.radius ≤ L →
      0 < τ → τ ≤ 1 → matrixCube Q (1/8) →
      Summable (first m L⁻¹ τ Q) ∧ (∑' k, first m L⁻¹ τ Q k) ≤ C*L^2 := by
  obtain ⟨A,hA,h⟩ := covariance_bound m
  obtain ⟨D,hD,h'⟩ := rest_sum
  refine ⟨2*(A+D),by positivity,?_⟩
  intro L τ Q hl hx ht hu hQ
  obtain ⟨hs,hb⟩ := h hl hx
  have hp : 0 < L := by linarith only [hl]
  have ha : 1/L^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith only [hl])
  have hf (s : Finset (Grid 4)) : (∑ k ∈ s, first m L⁻¹ τ Q k) ≤ 2*(A+D)*L^2 := by
    refine (Finset.sum_le_sum (s := s) (fun k _ => first_le m ht hu hQ _ ha k)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
    have hc := (hs.sum_le_tsum s (fun k _ => covariance_nn _ _ k)).trans hb
    have hh := add_le_add (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/L^2))
      (h' s _ (by positivity) ha)
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by field_simp;ring)
  have hi := summable_of_sum_le (first_nn m ht hQ L⁻¹) hf
  exact ⟨hi,le_of_tendsto' hi.hasSum hf⟩

end Critical.TwoLoop.Return
