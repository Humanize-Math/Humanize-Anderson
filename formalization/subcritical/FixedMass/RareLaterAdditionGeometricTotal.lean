import FixedMass.RareMarkedMorreyRemainder

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_eventually_rareLaterAddition_total_morrey_norm
    {H : Type*} [NormedAddCommGroup H] {ι : Type*} {l : Filter ι}
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) (v : ℕ → ι → H)
    {P Q q ω C : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hω : ω < 2) (hC : 0 ≤ C)
    (hLo : ∀ j, P*q^j ≤ η j) (hHi : ∀ j, η j ≤ Q*q^j)
    (hPiece : ∀ i ε, 0 < ε → ∀ᶠ n in l, ‖v i n‖ ≤ C*(η i)^(ω-2)+ε) :
    ∃ B ≥ 0, ∀ j, ∀ᶠ n in l, ‖∑ i ∈ Finset.range j, v i n‖ ≤ B*(η j)^(ω-2) := by
  let c := C+1
  let t := q^(2-ω)
  let A := (Q/P)^(2-ω)
  let B := c*A/(1-t)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hq.le _
  have ht₁ : t < 1 := Real.rpow_lt_one hq.le hq₁ (sub_pos.mpr hω)
  have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg hQ hP.le) _
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hc hA) (sub_nonneg.mpr ht₁.le)
  refine ⟨B,hB,fun j ↦ ?_⟩
  have hPiece' (i : ℕ) : ∀ᶠ n in l, ‖v i n‖ ≤ c*(η i)^(ω-2) := by
    refine (hPiece i ((η i)^(ω-2)) (Real.rpow_pos_of_pos (hη i) _)).mono fun n hn ↦ ?_
    exact hn.trans_eq (by dsimp only [c]; ring)
  have hAll : ∀ᶠ n in l, ∀ i ∈ Finset.range j, ‖v i n‖ ≤ c*(η i)^(ω-2) :=
    (Filter.eventually_all_finset (Finset.range j)).mpr fun i _ ↦ hPiece' i
  filter_upwards [hAll] with n hn
  have hLocal (i : ℕ) (hi : i < j) : (η j)^2*‖v i n‖ ≤ (c*A)*(η j)^ω*t^(j-i) := by
    have hηt : η j/η i ≤ Q/P*q^(j-i) := by
      refine ((div_le_div_of_nonneg_right (hHi j) (hη i).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hQ (pow_nonneg hq.le _))
          (mul_pos hP (pow_pos hq _)) (hLo i))).trans_eq ?_
      field_simp [hP.ne',pow_ne_zero _ hq.ne']
      calc
        _ = Q*(q^(j-i)*q^i)*P := by rw [← pow_add,Nat.sub_add_cancel hi.le]
        _ = _ := by ring
    have hPow := Real.rpow_le_rpow (div_nonneg (hη j).le (hη i).le) hηt (sub_nonneg.mpr hω.le)
    rw [Real.mul_rpow (div_nonneg hQ hP.le) (pow_nonneg hq.le _),
      ← Real.rpow_natCast_mul hq.le,mul_comm (↑(j-i):ℝ) (2-ω),Real.rpow_mul hq.le,Real.rpow_natCast] at hPow
    have he : (η j)^2*(η i)^(ω-2) = (η j)^ω*((η j)/(η i))^(2-ω) := by
      rw [Real.div_rpow (hη j).le (hη i).le]
      have hηj : (η j)^2 = (η j)^ω*(η j)^(2-ω) := by
        rw [← Real.rpow_add (hη j),add_sub_cancel,Real.rpow_two]
      rw [hηj,show (η i)^(ω-2) = ((η i)^(2-ω))⁻¹ by
        rw [← Real.rpow_neg (hη i).le]; congr 1; ring]
      ring
    calc
      _ ≤ (η j)^2*(c*(η i)^(ω-2)) := mul_le_mul_of_nonneg_left (hn i (Finset.mem_range.mpr hi)) (sq_nonneg _)
      _ = c*((η j)^2*(η i)^(ω-2)) := by ring
      _ = (c*(η j)^ω)*((η j)/(η i))^(2-ω) := by rw [he,mul_assoc]
      _ ≤ (c*(η j)^ω)*(A*t^(j-i)) := mul_le_mul_of_nonneg_left hPow (mul_nonneg hc (Real.rpow_nonneg (hη j).le _))
      _ = _ := by ring
  have hh := rare_scaled_later_addition_norm_le (fun i ↦ v i n) j (sq_nonneg (η j))
    (Real.rpow_nonneg (hη j).le _) (mul_nonneg hc hA) ht₀ ht₁ hLocal
  have he : (η j)^2*(B*(η j)^(ω-2)) = B*(η j)^ω := by
    rw [← mul_left_comm,← Real.rpow_two (η j),← Real.rpow_add (hη j)]
    congr 2
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hη j))
  rwa [he]

end FixedMass
