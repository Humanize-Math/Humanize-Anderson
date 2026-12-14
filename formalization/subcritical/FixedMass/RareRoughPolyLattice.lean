import FixedMass.RareRoughPolyPhysicalLimit

/-! A two-colouring in each coordinate allows all the limiting mesh
cells, including adjacent cells, in the v9 rough square bound. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareRoughLatticePoint (η : ℝ) (i : Fin 4 → ℤ) : Coordinates 4 := fun k => η*(i k : ℝ)

def rareRoughLatticeColour (i : Fin 4 → ℤ) (k : Fin 4) : Fin 2 :=
  ⟨(i k % 2).toNat,by have := Int.emod_nonneg (i k) (by decide : (2:ℤ) ≠ 0); omega⟩

theorem rareRoughLatticePoint_dist_of_same_colour {η : ℝ} (hη : 0 < η) {i j : Fin 4 → ℤ}
    (hne : i ≠ j) (hColour : rareRoughLatticeColour i = rareRoughLatticeColour j) :
    2*η ≤ dist (rareRoughLatticePoint η i) (rareRoughLatticePoint η j) := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp (show ¬ ∀ k, i k = j k from fun h => hne (funext h))
  have hMod := congrArg (fun c : Fin 4 → Fin 2 => (c k).val) hColour
  change (i k % 2).toNat = (j k % 2).toNat at hMod
  have hi := Int.emod_nonneg (i k) (by decide : (2:ℤ) ≠ 0)
  have hj := Int.emod_nonneg (j k) (by decide : (2:ℤ) ≠ 0)
  have hAbs : (2:ℤ) ≤ |i k-j k| := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [abs_of_nonpos (by omega : i k-j k ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ i k-j k)]
      omega
  have hAbs' : (2:ℝ) ≤ |(i k : ℝ)-(j k : ℝ)| := by exact_mod_cast hAbs
  rw [dist_eq_norm]
  rw [mul_comm (2:ℝ) η]
  refine (mul_le_mul_of_nonneg_left hAbs' hη.le).trans ?_
  have h := norm_le_pi_norm (rareRoughLatticePoint η i-rareRoughLatticePoint η j) k
  change |η*(i k:ℝ)-η*(j k:ℝ)| ≤ _ at h
  rwa [← mul_sub,abs_mul,abs_of_pos hη] at h

set_option maxHeartbeats 1300000 in
theorem rareRoughLatticeLimit_physical_square_sum_le (K : Finset (Fin 4 → ℤ))
    {η M α C : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ i ∈ K, ‖rareRoughLatticePoint η i‖ ≤ M)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (r ρ : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hρ : ∀ n, 0 < ρ n)
    (hGrid : ∀ n, 1/(N n:ℝ) ≤ ρ n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hRel : Tendsto (fun n => ρ n/r n) atTop (𝓝 η))
    (z : ℕ → UnitTorus) (V : ℕ → UnitTorusOperator) (F : Coordinates 4 → Coordinates 4 → ℝ)
    (hLim : ∀ a b, Tendsto (fun n => physicalRoughKernelEnvelope (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
      (V n) (rareRoughCellProjection (r n) (z n) a) (rareRoughCellProjection (r n) (z n) b)) atTop (𝓝 (F a b)))
    (hWindow : ∀ᶠ n in atTop,
      (∑ i ∈ physicalRoughWindowCells (N n) (z n) (r n) (ρ n) M,
        (physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos (hρ n))) (ρ n)
          (V n) (unitCoarseGridCentre (N n) i))^2) ≤ C) :
    (∑ i ∈ K, (rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2) ≤ 16*C := by
  classical
  let Pal := Fin 4 → Fin 2
  let Ic (p : Pal) := {i : ↥K // rareRoughLatticeColour i.1 = p}
  let x (i : Fin 4 → ℤ) := rareRoughLatticePoint η i
  have hBound (p : Pal) : (∑ i : Ic p, (rareRoughCellLimitSupremum η F (x i.1.1))^2) ≤ C :=
    rareRoughCellLimit_physical_square_sum_le (fun i : Ic p => x i.1.1) hη hM hα hC
      (fun i => hK i.1.1 i.1.2) (fun i j hij => rareRoughLatticePoint_dist_of_same_colour hη
        (fun h => hij (Subtype.ext (Subtype.ext h))) (i.2.trans j.2.symm))
      N hN r ρ hr hρ hGrid hr₀ hRel z V F hLim hWindow
  let f : (Σ p, Ic p) ≃ ↥K :=
    { toFun := fun i => i.2.1
      invFun := fun i => ⟨rareRoughLatticeColour i.1,⟨i,rfl⟩⟩
      left_inv := by
        rintro ⟨p,i,h⟩
        subst p
        rfl
      right_inv := fun _ => rfl }
  have hSum := Equiv.sum_comp f (fun i => (rareRoughCellLimitSupremum η F (x i.1))^2)
  rw [Fintype.sum_sigma] at hSum
  have hSum' : (∑ p, ∑ i : Ic p, (rareRoughCellLimitSupremum η F (x i.1.1))^2) =
      ∑ i ∈ K, (rareRoughCellLimitSupremum η F (x i))^2 :=
    hSum.trans (Finset.sum_attach K (fun i => (rareRoughCellLimitSupremum η F (x i))^2))
  change (∑ i ∈ K, (rareRoughCellLimitSupremum η F (x i))^2) ≤ 16*C
  rw [← hSum']
  calc
    _ ≤ ∑ _ : Pal, C := Finset.sum_le_sum fun p _ => hBound p
    _ = _ := by simp [Pal,Fintype.card_pi,nsmul_eq_mul]

end FixedMass
