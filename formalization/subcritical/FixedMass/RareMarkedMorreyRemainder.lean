import FixedMass.RareRayleighLimitPairings
import Mathlib.Analysis.SpecificLimits.Normed

/-! The geometric estimate for the later-potential remainder in the
finite low-frequency equation. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rare_geom_reverse_sum_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (j : ℕ) :
    (∑ i ∈ Finset.range j,q^(j-i)) ≤ (1-q)⁻¹ := by
  let g (i : ℕ) := j-i
  have hg : Set.InjOn g (↑(Finset.range j) : Set ℕ) := by
    intro a ha b hb h
    have ha' : a < j := Finset.mem_range.mp ha
    have hb' : b < j := Finset.mem_range.mp hb
    change j-a = j-b at h
    omega
  rw [← Finset.sum_image (f := fun i : ℕ => q^i) hg]
  have hs : Summable (fun i : ℕ => q^i) := summable_geometric_of_lt_one hq₀ hq₁
  exact (hs.sum_le_tsum _ (fun i _ => pow_nonneg hq₀ _)).trans_eq (tsum_geometric_of_lt_one hq₀ hq₁)

theorem rare_scaled_later_addition_norm_le
    {H : Type*} [NormedAddCommGroup H] (v : ℕ → H) (j : ℕ)
    {t E C q : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E) (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hLocal : ∀ i < j, t*‖v i‖ ≤ C*E*q^(j-i)) :
    t*‖∑ i ∈ Finset.range j, v i‖ ≤ (C/(1-q))*E := by
  have h := rare_geom_reverse_sum_le hq₀ hq₁ j
  calc
    _ ≤ t*(∑ i ∈ Finset.range j,‖v i‖) := mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht
    _ = ∑ i ∈ Finset.range j,t*‖v i‖ := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.range j,C*E*q^(j-i) :=
      Finset.sum_le_sum fun i hi => hLocal i (Finset.mem_range.mp hi)
    _ ≤ (C/(1-q))*E := by
      rw [← Finset.mul_sum,div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg hC hE)).trans_eq (by ring)

theorem rare_geometric_radius_power_comparison
    {a b ω : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ℕ) (hij : i ≤ j) :
    (b*a^j)^2*(b*a^i)^(ω-2) = (b*a^j)^ω*(a^(2-ω))^(j-i) := by
  let r (n : ℕ) := b*a^n
  have hp (n : ℕ) : 0 < r n := mul_pos hb (pow_pos ha _)
  have hRatio : r j/r i = a^(j-i) := by
    apply (div_eq_iff (hp i).ne').mpr
    change b*a^j = a^(j-i)*(b*a^i)
    rw [mul_left_comm _ b,← pow_add,Nat.sub_add_cancel hij]
  have hω : (r i)^(ω-2) = ((r i)^(2-ω))⁻¹ := by
    rw [← Real.rpow_neg (hp i).le]
    congr 1
    ring
  have hPow : (r j)^2 = (r j)^ω*(r j)^(2-ω) := by
    rw [← Real.rpow_add (hp j),add_sub_cancel,Real.rpow_two]
  have hA : (a^(j-i))^(2-ω) = (a^(2-ω))^(j-i) := by
    rw [← Real.rpow_natCast_mul ha.le,mul_comm (↑(j-i) : ℝ) (2-ω),
      Real.rpow_mul ha.le,Real.rpow_natCast]
  change (r j)^2*(r i)^(ω-2) = (r j)^ω*(a^(2-ω))^(j-i)
  rw [hω,hPow,mul_assoc,← div_eq_mul_inv,← Real.div_rpow (hp j).le (hp i).le,hRatio,hA]

theorem rare_scaled_later_addition_morrey_error
    {H : Type*} [NormedAddCommGroup H] (v : ℕ → H) (j : ℕ)
    {a b ω C : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hω : ω < 2)
    (hC : 0 ≤ C) (hV : ∀ i < j, ‖v i‖ ≤ C*(b*a^i)^(ω-2)) :
    (b*a^j)^2*‖∑ i ∈ Finset.range j,v i‖ ≤ (C/(1-a^(2-ω)))*(b*a^j)^ω := by
  have hq₀ : 0 ≤ a^(2-ω) := Real.rpow_nonneg ha₀.le _
  have hq₁ : a^(2-ω) < 1 :=
    Real.rpow_lt_one (show 0 ≤ a from ha₀.le) ha₁ (sub_pos.mpr hω)
  refine rare_scaled_later_addition_norm_le v j (sq_nonneg _) (Real.rpow_nonneg (by positivity) _) hC hq₀ hq₁
    (fun i hi => ?_)
  refine (mul_le_mul_of_nonneg_left (hV i hi) (sq_nonneg _)).trans_eq ?_
  rw [show (b*a^j)^2*(C*(b*a^i)^(ω-2)) =
    C*((b*a^j)^2*(b*a^i)^(ω-2)) by ring,rare_geometric_radius_power_comparison ha₀ hb i j hi.le,← mul_assoc]

end FixedMass
