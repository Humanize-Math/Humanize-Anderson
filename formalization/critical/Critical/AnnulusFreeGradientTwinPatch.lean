import Critical.AnnulusFreeQuad

noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass ComplexConjugate
local instance gradientTwinTileFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 315000

variable {n : ℕ} {N M r θ γ : ℝ}
local notation "α" => UnitTorus
local notation "S" => UnitTorus × UnitTorus
local notation "U" => 256*(1+|M|)*Real.log N*r

theorem twin_patch (hN : 1 ≤ Real.log N) (hr : 0 < r)
    (t : α) (i : Cell n) {p : S} (hp : p ∈ patch r (M*Real.log N) 0)
    {x : α} (hx : x ∈ ({(baseAt t i p).1,(baseAt t i p).2} : Set α)) :
    dist x (tile t i) ≤ (U)/128 := by
  have hn := zero_le_one.trans hN
  have he (y : α) : dist (y+tile t i) (tile t i) = dist y 0 := by
    simp
  have ha := mul_le_mul_of_nonneg_right hN hr.le
  have hb : 0 ≤ |M| * Real.log N*r := by positivity
  obtain ⟨h₁,h₂⟩ := hp
  rcases Set.mem_insert_iff.mp hx with hx|hx
  · rw [hx]
    change dist (p.1+tile t i) (tile t i) ≤ _
    rw [he]
    linarith only [ha,hb,h₁,hr]
  · rw [Set.mem_singleton_iff.mp hx]
    change dist (p.2+tile t i) (tile t i) ≤ _
    rw [he]
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) hn) hr.le
    linarith only [ha,hb,h₁,h₂,h₃,dist_triangle p.2 p.1 0,dist_comm p.1 p.2,hr]

theorem twin_power {C : ℝ} (hγ : 0 < γ) (hn : 1 ≤ N) (hc : C ≤ N)
    (hr : 0 < r) (hm : 221 ≤ γ*M) :
    C*Real.exp (-(γ*(((U)/32)/r))) ≤ 1/N^220 := by
  have hN := zero_lt_one.trans_le hn
  have hl := Real.log_nonneg hn
  have ha : 221 ≤ γ*(8*(1+|M|)) := by
    linarith only [hm,mul_le_mul_of_nonneg_left (le_abs_self M) hγ.le,hγ]
  have hb : 221*Real.log N ≤ γ*(((U)/32)/r) := by
    refine (mul_le_mul_of_nonneg_right ha hl).trans_eq ?_
    field_simp
    ring
  refine (mul_le_mul hc (Real.exp_le_exp.mpr (neg_le_neg hb)) (Real.exp_pos _).le hN.le).trans_eq ?_
  rw [Real.exp_neg,show (221:ℝ) = ((221:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hN,
    pow_succ N 220]
  field_simp
  exact mul_comm _ _


theorem twin_width {D : ℝ} (hd : D ≤ Real.log N) (hn : 0 ≤ Real.log N)
    (hr : 0 < r) : D*r ≤ (U)/32 := by
  linarith only [mul_le_mul_of_nonneg_right hd hr.le,mul_nonneg hn hr.le,
    mul_nonneg (mul_nonneg (abs_nonneg M) hn) hr.le]

end Critical.Tangent.FreeSum.View
