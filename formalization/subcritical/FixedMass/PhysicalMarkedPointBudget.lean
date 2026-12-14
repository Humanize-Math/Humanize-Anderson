import FixedMass.PhysicalMarkedScheduleMoments

/-! The three contributions in the marked point estimate are bounded by
one explicit larger logarithmic threshold at every sufficiently large L. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem eventually_physicalMarkedPointBudget_le_threshold {strength d B : ℝ}
    (hStr : 0 < strength) (hd : 0 < d) (hB : 0 ≤ B) (k p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {β z : ℝ} {n : ℕ}, 0 ≤ β → β ≤ B*(strength*L^(-1/2:ℝ)) →
      z ≤ roughThreshold strength L k → (n:ℝ) ≤ B*L →
      (β+β^2)*(p:ℝ)+Real.sqrt p*(1+Real.log L)^4*(z+1/Real.sqrt L)+
        (n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) ≤ C*roughThreshold strength L (k+4) := by
  let C := (B+B^2*strength)*(p:ℝ)+Real.sqrt p*(1+strength⁻¹)+B*strength⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let c := min (d/2) 1/(p:ℝ)
  have hc : 0 < c := div_pos (lt_min (by positivity) zero_lt_one) (Nat.cast_pos.mpr hp)
  have hLim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2:ℝ) c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hLim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))]
    with L hL hExp
  intro β z n hβ hβL hz hn
  let a := 1+Real.log L
  let u := L^(-1/2:ℝ)
  let g := strength*u
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have ha : 1 ≤ a := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hu : 0 ≤ u := Real.rpow_nonneg hLpos.le _
  have hInv : 1/Real.sqrt L = u := by
    rw [Real.sqrt_eq_rpow,one_div]
    simpa only [u,neg_div] using (Real.rpow_neg hLpos.le (1/2)).symm
  have hu₁ : u ≤ 1 := by
    rw [← hInv]
    exact (div_le_one (Real.sqrt_pos.2 hLpos)).2 (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL)
  have hg : 0 ≤ g := mul_nonneg hStr.le hu
  have hg₁ : g ≤ strength := mul_le_of_le_one_right hStr.le hu₁
  have hPow (j : ℕ) : 1 ≤ a^j := one_le_pow₀ ha
  have hTarget : roughThreshold strength L (k+4) = g*a^(k+4) := rfl
  rw [hTarget]
  have hGTarget : g ≤ g*a^(k+4) := le_mul_of_one_le_right hg (hPow _)
  have hBTerm : (β+β^2)*(p:ℝ) ≤ ((B+B^2*strength)*(p:ℝ))*g := by
    have hβSq : β^2 ≤ (B*g)^2 := pow_le_pow_left₀ hβ hβL 2
    have hgSq : g^2 ≤ strength*g := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hg₁ hg
    calc
      _ ≤ (B*g+(B*g)^2)*(p:ℝ) := mul_le_mul_of_nonneg_right (add_le_add hβL hβSq) (by positivity)
      _ = (B*g+B^2*g^2)*(p:ℝ) := by ring
      _ ≤ (B*g+B^2*(strength*g))*(p:ℝ) := mul_le_mul_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hgSq (sq_nonneg _)) _) (by positivity)
      _ = _ := by ring
  have hU : u = strength⁻¹*g := by dsimp only [g]; rw [← mul_assoc,inv_mul_cancel₀ hStr.ne',one_mul]
  have hFlowTerm : Real.sqrt p*a^4*(z+1/Real.sqrt L) ≤ (Real.sqrt p*(1+strength⁻¹))*(g*a^(k+4)) := by
    rw [hInv]
    have hz' : z ≤ g*a^k := hz
    have hUp : u ≤ strength⁻¹*(g*a^k) := hU.le.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hg (hPow _)) (inv_nonneg.mpr hStr.le))
    calc
      _ ≤ Real.sqrt p*a^4*(g*a^k+strength⁻¹*(g*a^k)) := mul_le_mul_of_nonneg_left
        (add_le_add hz' hUp) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hE : Real.exp (-((min (d/2) 1)*L/(p:ℝ))) = Real.exp (-(c*L)) := by
    congr 1; dsimp only [c]; ring
  have hExp' : L*Real.exp (-(c*L)) ≤ u := by
    have hExp₁ : L^(3/2:ℝ)*Real.exp (-(c*L)) < 1 := by simpa only [neg_mul] using hExp
    have hMul := mul_le_mul_of_nonneg_left hExp₁.le hu
    have hScale : u*L^(3/2:ℝ) = L := by
      dsimp only [u]
      rw [← Real.rpow_add hLpos]
      norm_num
    simpa only [← mul_assoc,hScale,mul_one] using hMul
  have hJumpTerm : (n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) ≤ (B*strength⁻¹)*g := by
    rw [hE]
    calc
      _ ≤ (B*L)*Real.exp (-(c*L)) := mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
      _ ≤ B*u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hExp' hB
      _ = _ := by rw [hU,mul_assoc]
  change (β+β^2)*(p:ℝ)+Real.sqrt p*a^4*(z+1/Real.sqrt L)+
    (n:ℝ)*Real.exp (-((min (d/2) 1)*L/(p:ℝ))) ≤ _
  refine (add_le_add (add_le_add (hBTerm.trans (mul_le_mul_of_nonneg_left hGTarget (by positivity)))
    hFlowTerm) (hJumpTerm.trans (mul_le_mul_of_nonneg_left hGTarget (by positivity)))).trans_eq ?_
  dsimp only [C]
  ring

end FixedMass
