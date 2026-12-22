import Critical.ClockProfileFactor

/-! The product of means follows from the mass estimate at every point. -/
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


variable {c b E : ℝ}


variable {m S : ℝ}


variable {R : ℝ}

theorem absorb_binary (hc : 1000000 ≤ c) (hu : 1 ≤ C) (hE : 1/c^23 ≤ E) :
    324000/c^24 + (1024/c^24 + C*E*(32/c^12)) ≤ C*E := by
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have h₁ : 1/c^23 ≤ C*E :=
    hE.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 1/c^23).trans hE) hu)
  have h₂ : 32/c^12 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    linarith only [hc,le_self_pow₀ h₀ (by decide : (12:ℕ) ≠ 0)]
  have h₃ : 324000/c^24 + 1024/c^24 ≤ (1/c^23)/2 := by
    rw [← add_div,show c^24 = c^23*c by ring,← div_div]
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hc]
  linarith only [h₁,h₃,
    mul_le_mul_of_nonneg_left h₂ ((by positivity : 0 ≤ 1/c^23).trans h₁)]

theorem charge_binary (hc : 1000000 ≤ c) (hu : 1 ≤ C)
    (hE : 1/c^23 ≤ E) (hb : 0 < b) (hi : 1/b ≤ c^18)
    (ht : 0 < t) (ht' : t ≤ 1/c^48)
    (h₁ : |m+i| ≤ 32/c^12 + C*E) (h₂ : |2*b*(m-i)+4*S| ≤ 32/c^12)
    (h : |R - (2*(m*b)^2+4*(m*b)*S)| ≤ 4*(81000*t)) :
    |b*(R/b^2 - Profile.binary i (S/b))| ≤ C*E := by
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have h₃ : |(R - (2*(m*b)^2+4*(m*b)*S))*(1/b)| ≤ 324000/c^24 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/b)]
    refine (mul_le_mul h hi (by positivity) (by positivity)).trans ?_
    have he := ht'.trans (one_div_le_one_div_of_le (by positivity : 0 < c^42)
      (pow_le_pow_right₀ h₀ (by decide)))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (by norm_num : (0:ℝ) ≤ 81000)) (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ c^18)).trans_eq ?_
    field_simp
    ring
  have he : b*(R/b^2 - Profile.binary i (S/b)) =
      (R - (2*(m*b)^2+4*(m*b)*S))*(1/b) +
      b*(2*m^2+4*m*(S/b)-Profile.binary i (S/b)) := by field_simp; ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₃ (binary_error hc hb h₁ h₂)).trans
    (absorb_binary hc hu hE))

end Critical.TwoLoop.Physical
