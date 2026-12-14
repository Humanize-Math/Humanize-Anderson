import FixedMass.ShootingPath
import FixedMass.ShootingDerivativeBound

/-! Return barriers on ordinary drift intervals separated by controlled inserted intervals. -/

open Filter Function Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1000000 in
theorem exists_tuned_parameter_of_piecewise_drift_and_jump {n : ℕ}
    (piece : ℕ → ℝ → ℝ → ℝ) (s : ℕ → ℝ) (hs : Monotone s)
    {cMin cMax h K D : ℝ} (hc : cMin ≤ cMax) (hh : 0 < h) (hK : K ≤ h)
    (hD : 0 ≤ D) (hBudget : ((2*n+1:ℕ):ℝ)*D < h/2)
    (hJoin : ∀ C ∈ Icc cMin cMax, ∀ i, i+1 < 2*n+1 → piece i C 1 = piece (i+1) C 0) :
    let path := joinedMeanPath piece (2*n+1)
    (∀ i < 2*n+1, ContinuousOn (uncurry (piece i)) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1)) →
    h < piece 0 cMin 0 → piece 0 cMax 0 < -h →
    (∀ C ∈ Icc cMin cMax, ∀ j ≤ n, ∀ v ∈ Ioo (0:ℝ) 1,
      (∀ u ∈ Icc 0 (((2*j:ℕ):ℝ)+v), |path C u| ≤ 2*h) →
      let speed := s (j+1)-s j
      DifferentiableAt ℝ (piece (2*j) C) v ∧
        |deriv (piece (2*j) C) v-2*speed*piece (2*j) C v| ≤ speed*K) →
    (∀ C ∈ Icc cMin cMax, ∀ j < n,
      (∀ u ∈ Icc 0 ((2*j+1:ℕ):ℝ), |path C u| ≤ 2*h) →
      ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1,
        |piece (2*j+1) C w-piece (2*j+1) C v| ≤ D*|w-v|) →
    ∃ C ∈ Icc cMin cMax, piece (2*n) C 1 = 0 ∧
      ∀ i < 2*n+1, ∀ v ∈ Icc (0:ℝ) 1, |piece i C v| < h := by
  intro path hCont hLeft hRight hOrd hJump
  let N := 2*n+1
  let loss (i : ℕ) := if i%2 = 0 then 0 else D
  have hLoss (i : ℕ) (_ : i < N) : 0 ≤ loss i := by unfold loss; split_ifs; exacts [le_rfl,hD]
  have hSum : (∑ i ∈ Finset.range N, loss i) < h/2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ D) (fun i _ ↦ ?_)).trans_lt ?_
    · unfold loss
      split_ifs <;> first | exact hD | exact le_rfl
    · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hBudget
  have hRetreat (C : ℝ) (hC : C ∈ Icc cMin cMax) (i : ℕ) (hi : i < N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      {v w : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (hvw : v ≤ w)
      (hGood : ∀ t ∈ Icc 0 ((i:ℝ)+w), |path C t| ≤ 2*h)
      (hBand : ∀ u ∈ Icc v w, σ*piece i C u ∈ Icc (h/2) (2*h)) :
      σ*piece i C v-σ*piece i C w ≤ loss i := by
    let j := i/2
    let slice (u : ℝ) : ℝ × ℝ := (C,u)
    have hSlice : Continuous slice := continuous_const.prodMk continuous_id
    have hMaps : MapsTo slice (Icc v w) (Icc cMin cMax ×ˢ Icc (0:ℝ) 1) :=
      fun _ hu ↦ ⟨hC,hv.1.trans hu.1,hu.2.trans hw.2⟩
    have hcPiece : ContinuousOn (piece i C) (Icc v w) := by
      change ContinuousOn ((uncurry (piece i)) ∘ slice) (Icc v w)
      exact (hCont i hi).comp hSlice.continuousOn hMaps
    have hUU (u : ℝ) (hu : u ∈ Ioo v w) : u ∈ Ioo (0:ℝ) 1 := ⟨hv.1.trans_lt hu.1,hu.2.trans_le hw.2⟩
    rcases Nat.mod_two_eq_zero_or_one i with hParity | hParity
    · have hI : i = 2*j := by dsimp only [j]; omega
      have hj : j ≤ n := by dsimp only [j,N] at *; omega
      have hB (u : ℝ) (hu : u ∈ Ioo v w) :
          DifferentiableAt ℝ (piece i C) u ∧ |deriv (piece i C) u-2*(s (j+1)-s j)*piece i C u| ≤ (s (j+1)-s j)*K := by
        have hP (t : ℝ) (ht : t ∈ Icc 0 (((2*j:ℕ):ℝ)+u)) : |path C t| ≤ 2*h :=
          hGood t ⟨ht.1,ht.2.trans (by rw [← hI]; linarith only [hu.2])⟩
        simpa only [← hI] using hOrd C hC j hj u (hUU u hu) hP
      rw [show loss i = 0 by simp only [loss,hParity,if_true]]
      exact signed_mean_retreat_nonpos_of_scaled_drift hvw (sub_nonneg.mpr (hs (Nat.le_succ j))) hK hσ hcPiece
        (fun u hu ↦ (hB u hu).1) (fun u hu ↦ (hB u hu).2) (fun u hu ↦ (hBand u hu).1)
    · have hI : i = 2*j+1 := by dsimp only [j]; omega
      have hj : j < n := by dsimp only [j,N] at *; omega
      have hP (t : ℝ) (ht : t ∈ Icc 0 (((2*j+1:ℕ):ℝ))) : |path C t| ≤ 2*h :=
        hGood t ⟨ht.1,ht.2.trans (by rw [← hI]; linarith only [hw.1])⟩
      have hAbs : |piece i C w-piece i C v| ≤ D*(w-v) := by
        simpa only [← hI,abs_of_nonneg (sub_nonneg.mpr hvw)] using hJump C hC j hj hP v hv w hw
      rw [show loss i = D by simp only [loss,hParity,one_ne_zero,if_false]]
      have hRet : σ*piece i C v-σ*piece i C w ≤ D*(w-v) := by
        rcases hσ with h | h <;> rw [h] <;> linarith only [(abs_le.mp hAbs).1,(abs_le.mp hAbs).2]
      exact hRet.trans (mul_le_of_le_one_right hD (by linarith only [hv.1,hw.2]))
  obtain ⟨C,hC,hFinal,hBound⟩ := exists_tuned_parameter_of_prefix_good_joined_pieces
    (show 0 < N by dsimp only [N]; omega) hc hh hCont hJoin hLeft hRight loss hLoss hSum hRetreat
  refine ⟨C,hC,?_,hBound⟩
  simpa only [N,Nat.add_sub_cancel] using hFinal

end FixedMass
