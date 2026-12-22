import Critical.ClockProfileCancel

/-! Uniform bounds of the scalar, joined and cubic coefficients without dividing the kinetic trace. -/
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

theorem coeff_bound (hi : 0 < i) (hi' : i ≤ 1) : |coeff i| ≤ 6 := by
  have he := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3/2)
  have he' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  rw [coeff,abs_mul,abs_of_nonneg (sq_nonneg i)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hi.le hi')).trans
    (by rw [abs_le]; constructor <;> linarith only [he,he'])

theorem corr_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ q)
    (hs : |S| ≤ 4*q) : |corr i b S| ≤ 12*q := by
  have he := mul_le_mul (coeff_bound hi hi') hb' hb.le (by norm_num)
  have he' := mul_le_mul (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 3/2))
    hs (abs_nonneg _) (by norm_num)
  rw [corr]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hb,abs_mul (3/2*i),abs_of_pos (by positivity : 0 < 3/2*i)]
  linarith only [he,he']

theorem third_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ q)
    (hs : |S| ≤ 4*q)
    (hj : |J₀-(16*i+b*Profile.third i (S/b))| ≤ C*E) :
    |J₀-16*i| ≤ 204*q+C*E := by
  have he := Profile.variance_eq hi (S/b)
  change Profile.third i (S/b)+8*integratedAlpha i (S/b) = _ at he
  have ht : b*Profile.third i (S/b) = 44*i^2*b -16*i*S -8*corr i b S := by
    rw [corr_eq hb,eq_sub_of_add_eq he]
    field_simp
    ring
  have h₀ : |i^2*b| ≤ q := by
    rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left hb.le (pow_le_one₀ hi.le hi')).trans hb'
  have h₁ : |i*S| ≤ 4*q := by
    rw [abs_mul,abs_of_pos hi]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi').trans hs
  rw [ht] at hj
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hj,abs_le.mp h₀,abs_le.mp h₁,
    abs_le.mp (corr_bound hi hi' hb hb' hs)]

theorem joined_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ q)
    (hs : |S| ≤ 4*q) (hu : |U₀-b*Profile.joined i (S/b)| ≤ C*E) :
    |U₀| ≤ 17*q+C*E := by
  have he : b*Profile.joined i (S/b) = -i^2*b + 4*i*S := by
    rw [Profile.joined,jSlope_eq]
    field_simp
    ring
  have h₀ : |i^2*b| ≤ q := by
    rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left hb.le (pow_le_one₀ hi.le hi')).trans hb'
  have h₁ : |i*S| ≤ 4*q := by
    rw [abs_mul,abs_of_pos hi]
    exact (mul_le_of_le_one_left (abs_nonneg _) hi').trans hs
  rw [he] at hu
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp h₀,abs_le.mp h₁]

end Backward
end Critical.TwoLoop.Physical
