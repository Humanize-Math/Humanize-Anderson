import Critical.ClockProfileBackwardPath

/-! Jump and terminal budgets in the normalized scalar equation. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward


variable {S b q J₀ U₀ E : ℝ}


variable {ε R v₀ H : ℝ}


variable {c : ℝ}





theorem power_limit (hc : 1 ≤ c) (hn : N = c^16) (hd : δ ≤ 1/100)
    (hK : K*N^(-δ) ≤ 1) : K ≤ c := by
  have hp := zero_lt_one.trans_le hc
  subst N
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_le_one (by positivity)] at hK
  rw [← Real.rpow_natCast_mul hp.le] at hK
  exact hK.trans ((Real.rpow_le_rpow_of_exponent_le hc
    (show (↑(16:ℕ):ℝ)*δ ≤ 1 by norm_num; linarith)).trans_eq (Real.rpow_one _))

theorem jump_amount {n : ℕ} (hc : 1000000 ≤ c) (hn : N = c^16)
    (hk : (n:ℝ) ≤ c^18) :
    n*((1+c)*(c^18)*(1/N^4)+8*(1/N^4)) ≤ 1/c^23 := by
  subst N
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  calc
    _ ≤ c^18*((2*c)*(c^18)*(1/(c^16)^4)+8*(1/(c^16)^4)) := by gcongr; linarith only [h₀]
    _ = 2/c^27 + 8/c^46 := by field_simp; ring
    _ ≤ 2/c^27 + 8/c^27 := by gcongr <;> first | assumption | norm_num
    _ ≤ _ := by
      rw [← add_div,show c^27 = c^4*c^23 by ring,← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_one (by positivity)]
      linarith only [le_self_pow₀ h₀ (by decide : (4:ℕ) ≠ 0),hc]

theorem jump_bound {a' b' S' : ℝ} (hi : 0 < i) (hi' : i ≤ 1)
    (hb : 0 < b) (hi₀ : 1/b ≤ c^18) (ha : |a'| ≤ c)
    (hm : |a*b-a'*b'| ≤ ε) (hB : |b-b'| ≤ ε) (hT : |S-S'| ≤ ε) :
    |residual i a b S - residual i a' b' S'| ≤ (1+c)*(c^18)*ε+8*ε := by
  have hc := (abs_nonneg _).trans ha
  have he := (abs_nonneg _).trans hB
  have h₀ : |a-a'| ≤ (1+c)*(c^18)*ε := by
    have hu := mul_le_mul ha hB (abs_nonneg _) hc
    rw [← abs_mul] at hu
    have h₁ : |a*b-a'*b| ≤ (1+c)*ε := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hm,abs_le.mp hu]
    have h₂ := mul_le_mul h₁ hi₀ (by positivity) (by positivity)
    rw [← abs_of_pos (by positivity : 0 < 1/b),← abs_mul,
      show (a*b-a'*b)*(1/b) = a-a' by field_simp; ring] at h₂
    exact h₂.trans_eq (by ring)
  have h₁ := mul_le_mul (coeff_bound hi hi') hB (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hi' hT (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁
  rw [← abs_of_pos hi,← abs_mul] at h₂
  rw [residual,residual,corr,corr,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,he]

theorem terminal_bound (hc : 1 ≤ c) (hC : 0 ≤ C) (hw : 0 < ω)
    (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ 1/c^12)
    (hs : |S| ≤ 4*(1/c^12)) (ha : |a|+13 ≤ C/2*ω) :
    |residual i a b S| ≤ C/2*envelope c ω l u u := by
  have hp := zero_lt_one.trans_le hc
  have h₀ := (corr_bound hi hi' hb hb' hs).trans
    (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 12)
      ((div_le_one (by positivity)).mpr (one_le_pow₀ hc)))
  have he : ω ≤ envelope c ω l u u := by
    rw [envelope,sub_self,mul_zero,Real.exp_zero,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [residual,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,hi,hi',ha,le_abs_self a,neg_le_abs a]

end Backward
end Critical.TwoLoop.Physical
