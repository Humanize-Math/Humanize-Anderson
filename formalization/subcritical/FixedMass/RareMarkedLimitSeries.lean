import FixedMass.RareMarkedL1Morrey
import FixedMass.RareSeriesWeakEquation
import FixedMass.RareAddedPotentialLimit

/-! Global cell covers make the actual limiting screening source
absolutely summable in (L^1). -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem rareMarkedLimit_series_of_morrey (η : ℕ → ℝ) (Z : ℕ → Set (Coordinates 4))
    (hη : ∀ i, 0 < η i) {B P Q q : ℝ} (hB : 0 < B) (hP : 0 < P) (hq : 0 < q) (hq₁ : q < 1)
    (hLo : ∀ i, P*q^i ≤ η i) (hHi : ∀ i, η i ≤ Q*q^i)
    {N : ℕ} (c : ℕ → Fin N → Coordinates 4)
    (hCover : ∀ i x, rareAddedPotential (Z i) (η i) B x ≠ 0 →
      ∃ j, x ∈ closedBall (c i j) ((4+2*B)*η i))
    (u : EuclideanRealL2) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hMor : ∀ (z : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ x in closedBall z r,(u x)^2) ≤ D*r^(2*a)) :
    let b (i : ℕ) := rareAddedPotential (Z i) (η i) B
    (∀ i, Integrable (fun x => b i x*u x)) ∧ Summable (fun i => ∫ x,‖b i x*u x‖) := by
  intro b
  have hQ : 0 < Q := by
    have h := hHi 0
    rw [pow_zero,mul_one] at h
    exact (hη 0).trans_le h
  let A := (4+2*B)*Q/P
  have hA : 0 < A := by dsimp only [A]; positivity
  apply rare_marked_L1_and_summability_of_morrey_covers u b c hq hq₁ hP hA ha hD hMor
    (fun i => (rareAddedPotential_measurable (Z i) (η i) B).aestronglyMeasurable)
  · intro i x
    have hPos : 0 < P*q^i := mul_pos hP (pow_pos hq _)
    have hSq := pow_le_pow_left₀ hPos.le (hLo i) 2
    have hInv := inv_anti₀ (sq_pos_of_pos hPos) hSq
    rw [show ‖b i x‖ = b i x from Real.norm_of_nonneg (rareAddedPotential_nonneg (Z i) (η i) B x)]
    exact (rareAddedPotential_le (Z i) (η i) B x).trans
      (mul_le_mul_of_nonneg_left (by simpa only [inv_pow] using hInv) (by norm_num))
  · intro i x hx
    obtain ⟨j,hj⟩ := hCover i x hx
    refine ⟨j,closedBall_subset_closedBall ?_ hj⟩
    calc
      _ ≤ (4+2*B)*(Q*q^i) := mul_le_mul_of_nonneg_left (hHi i) (by positivity)
      _ = A*(P*q^i) := by dsimp only [A]; field_simp [hP.ne']; ring

theorem rareMarkedLimit_series_test_pairing
    (b : ℕ → Coordinates 4 → ℝ) (u : EuclideanRealL2) (k : RareWeakPDETest)
    (hB : ∀ i, Integrable (fun x => b i x*u x))
    (hSum : Summable (fun i => ∫ x,‖b i x*u x‖)) (μ : ℝ) :
    (∑'i, μ*(∫ x,b i x*(k.asLp x*u x))) =
      μ*(∫ x,rareSummedAddedPotential b x*(k.value x*u x)) := by
  have hEq (i : ℕ) : (∫ x,b i x*(k.asLp x*u x)) = ∫ x,k.value x*b i x*u x := by
    apply integral_congr_ae
    have hK : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value := MemLp.coeFn_toLp _
    filter_upwards [hK] with x hx
    rw [hx]
    ring
  simp_rw [hEq]
  rw [rareSummedAddedPotential_test_pairing b u k hB hSum μ]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by ring

end FixedMass
