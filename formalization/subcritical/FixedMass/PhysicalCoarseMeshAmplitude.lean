import FixedMass.PhysicalCoarseMeshWeight
import FixedMass.PhysicalCoarseDilatedTensorBounds

/-! Exact lattice factors behind the box amplitude and summed
localization cost in the coarse MGF of §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalCoarseMeshPairWeight (N : ℕ) (r A : ℝ) (u : CoarseBoxIndex N) : ℝ :=
  (A/r^2)*coarseMeshWeight N r u

theorem physicalCoarseMeshPairWeight_nonneg (N : ℕ) (r : ℝ) {A : ℝ} (hA : 0 ≤ A) (u : CoarseBoxIndex N) :
    0 ≤ physicalCoarseMeshPairWeight N r A u :=
  mul_nonneg (div_nonneg hA (sq_nonneg _)) (coarseMeshWeight_nonneg _ _ _)

theorem physicalCoarseMeshPairWeight_test_le {N : ℕ} (hN₀ : 0 < N)
    {r ρ A : ℝ} (hr : 0 < r) (hρr : ρ ≤ r) (hN : 1/(N : ℝ) ≤ ρ) (hA : 0 ≤ A)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (hψ : ∀ x y, ‖ψ (x,y)‖ ≤ (A/r^2)*coarsePolynomialWeight r x) :
    ∀ u p, p.1 ∈ unitCoarseGridSource N u → ‖ψ p‖ ≤ physicalCoarseMeshPairWeight N r A u := by
  intro u p hp
  exact (hψ p.1 p.2).trans (mul_le_mul_of_nonneg_left
    (coarsePolynomialWeight_le_coarseMeshWeight hN₀ hr (hN.trans hρr) u hp) (by positivity))

set_option maxHeartbeats 850000 in
theorem exists_sum_physicalCoarseMeshPairWeight_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} (hN₀ : 0 < N) {r ρ A : ℝ}
      [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hA : 0 ≤ A)
      (_hLower : ρ/2 ≤ 1/(N : ℝ)) (_hUpper : 1/(N : ℝ) ≤ ρ),
      (∑ u, physicalCoarseMeshPairWeight N r A u) ≤ B*A*(r/ρ)^2/ρ^2 := by
  obtain ⟨D,hD,hI⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨(2:ℝ)^4*3^12*D,by positivity,?_⟩
  intro N hN₀ r ρ A _ hr hρ hρr hA hLower hUpper
  let a := (1/(N : ℝ))^4
  let d := (ρ/2)^4
  have ha : d ≤ a := pow_le_pow_left₀ (by positivity) hLower 4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hSum₀ : 0 ≤ ∑ u, coarseMeshWeight N r u := Finset.sum_nonneg fun u _ ↦ coarseMeshWeight_nonneg _ _ _
  have hSum := coarseMeshWeight_sum_le hN₀ hr (hUpper.trans hρr)
  have hSum' : (∑ u, coarseMeshWeight N r u) ≤ (3:ℝ)^12*(D*r^4)/d := (le_div_iff₀ hd).2 (by
    rw [mul_comm _ d]
    exact (mul_le_mul_of_nonneg_right ha hSum₀).trans (hSum.trans
      (mul_le_mul_of_nonneg_left (hI hr) (by positivity))))
  simp only [physicalCoarseMeshPairWeight,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hSum' (div_nonneg hA (sq_nonneg _))).trans_eq
    (by dsimp only [d]; field_simp [hr.ne',hρ.ne']; ring)

theorem sum_box_physicalCoarseMeshPairWeight_le {n m : ℕ} {r A : ℝ}
    (hA : 0 ≤ A) (b : CoarseBoxIndex n) (S : Finset (CoarseBoxIndex m)) :
    (∑ i ∈ S, physicalCoarseMeshPairWeight (n*m) r A (unitCoarseBoxCellEquiv n m (b,i))) ≤
      (3:ℝ)^6 * (A/r^2) * (m : ℝ)^4 := by
  have hs : (S.card : ℝ) ≤ (m : ℝ)^4 := by
    convert (show (S.card : ℝ) ≤ (Fintype.card (CoarseBoxIndex m) : ℝ) by exact_mod_cast Finset.card_le_univ S) using 1
    simp only [CoarseBoxIndex,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  calc
    _ ≤ ∑ _i ∈ S, (3:ℝ)^6 * (A/r^2) := Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (coarseMeshWeight_le (n*m) r (unitCoarseBoxCellEquiv n m (b,i)))
        (div_nonneg hA (sq_nonneg _))).trans_eq (mul_comm _ _)
    _ = (3:ℝ)^6 * (A/r^2) * S.card := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_le {n m s : ℕ} {r A : ℝ}
    (hA : 0 ≤ A) (c : CoarseBoxIndex n → CoarseColour) (b : CoarseCoreStripBoxes c) :
    (∑ i : CoarseCoreStripCells m s b,
        physicalCoarseMeshPairWeight (n*m) r A (coarseCoreStripGridIndex c m s ⟨b,i⟩)) ≤
      (3:ℝ)^6 * (A/r^2) * (m : ℝ)^4 := by
  have hPt (u : CoarseBoxIndex (n*m)) :
      physicalCoarseMeshPairWeight (n*m) r A u ≤ (3:ℝ)^6 * (A/r^2) :=
    (mul_le_mul_of_nonneg_left (coarseMeshWeight_le (n*m) r u) (by positivity)).trans_eq (mul_comm _ _)
  have hCard : Fintype.card (CoarseCoreStripCells m s b) ≤ m^4 := by
    rcases b with b | ⟨j,b⟩
    · have h := Fintype.card_le_of_injective (fun i : CoarseCoreIndex m s ↦ i.1) Subtype.val_injective
      simpa only [CoarseBoxIndex,Fintype.card_fun,Fintype.card_fin] using h
    · have h := Fintype.card_le_of_injective (fun i : CoarseStripIndex m s ↦ i.1) Subtype.val_injective
      simpa only [CoarseBoxIndex,Fintype.card_fun,Fintype.card_fin] using h
  calc
    _ ≤ ∑ _i : CoarseCoreStripCells m s b, (3:ℝ)^6 * (A/r^2) :=
      Finset.sum_le_sum fun i _ ↦ hPt (coarseCoreStripGridIndex c m s ⟨b,i⟩)
    _ = (3:ℝ)^6 * (A/r^2) * (Fintype.card (CoarseCoreStripCells m s b) : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hCard) (by positivity)

theorem sum_coarseCoreStripCells_physicalCoarseMeshPairWeight_eq {n m s : ℕ} (r A : ℝ)
    (c : CoarseBoxIndex n → CoarseColour) :
    (∑ b : CoarseCoreStripBoxes c, ∑ i : CoarseCoreStripCells m s b,
      physicalCoarseMeshPairWeight (n*m) r A (coarseCoreStripGridIndex c m s ⟨b,i⟩)) =
      ∑ u, physicalCoarseMeshPairWeight (n*m) r A u := by
  have h := Equiv.sum_comp (coarseCoreStripGridIndex c m s) (physicalCoarseMeshPairWeight (n*m) r A)
  rw [Fintype.sum_sigma] at h
  exact h

end FixedMass
