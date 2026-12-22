import Critical.ClockProfileAlpha
import Critical.ClockProfilePower

/-! The backward first moment supplies the binary coefficient away from both faces. -/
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

theorem first_product_control (hc : 1000000 ≤ c) (hb : 0 < b) (hb' : b ≤ 1/c^14)
    (hi : 0 < i) (hi' : i ≤ 1) (hC : C ≤ c^2) (hu : 1 ≤ C) (hE : E ≤ 3)
    (hs : |S| ≤ 4/c^12)
    (hm : |m - (-i + b*integratedAlpha i (S/b))| ≤ C*E) :
    |m+i| ≤ 32/c^12 + C*E ∧ |m*b| ≤ 6/c^12 ∧
    |2*b*(m-i)+4*S| ≤ 32/c^12 := by
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have h₁ : b ≤ 1/c^12 := hb'.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ h₀ (by decide)))
  have ha := alpha_one_bound hi hi' (D := (4/c^12)/b)
    ((one_le_div hb).mpr (h₁.trans (by gcongr; norm_num))) (z:=S/b)
    (by rw [abs_div,abs_of_pos hb]; gcongr)
  have he : |b*integratedAlpha i (S/b)| ≤ 32/c^12 := by
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left ha hb.le).trans_eq (by field_simp; ring)
  have h₂ : |m+i| ≤ 32/c^12+C*E := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp hm]
  have h₃ : |m| ≤ 6*c^2 := by
    have h₄ : 32/c^12 ≤ 1 :=
      (div_le_one (by positivity)).mpr ((show (32:ℝ) ≤ c by linarith only [hc]).trans
        (le_self_pow₀ h₀ (by decide)))
    have h₅ := (mul_le_mul_of_nonneg_left hE (zero_le_one.trans hu)).trans
      (mul_le_mul_of_nonneg_right hC (by norm_num : (0:ℝ) ≤ 3))
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₂,h₄,h₅,hi,hi',one_le_pow₀ h₀ (n:=2)]
  have h₄ : |m*b| ≤ 6/c^12 := by
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_mul h₃ hb' hb.le (by positivity)).trans_eq (by field_simp; ring)
  have h₅ := (mul_le_of_le_one_left hb.le hi').trans h₁
  refine ⟨h₂,h₄,?_⟩
  rw [abs_le]
  simp only [div_eq_mul_inv] at h₄ hs h₅ ⊢
  constructor <;> linarith only [abs_le.mp h₄,abs_le.mp hs,h₅,
    show 0 ≤ i*b by positivity,show 0 ≤ (c^12)⁻¹ by positivity]

theorem binary_error (hc : 1000000 ≤ c) (hb : 0 < b)
    (h₁ : |m+i| ≤ 32/c^12 + C*E) (h₂ : |2*b*(m-i)+4*S| ≤ 32/c^12) :
    |b*(2*m^2+4*m*(S/b)-Profile.binary i (S/b))| ≤
      1024/c^24 + C*E*(32/c^12) := by
  have hp : 0 < c := by linarith only [hc]
  rw [show b*(2*m^2+4*m*(S/b)-Profile.binary i (S/b)) =
    (m+i)*(2*b*(m-i)+4*S) by unfold Profile.binary; field_simp; ring,abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq
    (by field_simp; ring)

end Critical.TwoLoop.Physical
