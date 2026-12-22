import Critical.ClockProfileCoefficients

/-! Source estimates for the backward equation before integration. -/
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

theorem velocity_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ ε)
    (ha : |a*b| ≤ ε) : |b*(6*a+10*i)| ≤ 16*ε := by
  have he := (mul_le_of_le_one_left hb.le hi').trans hb'
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,he,(mul_pos hi hb),hb,hb']

theorem raw_bound (hq : ε ≤ q) (ha : |a*b| ≤ ε) (hs : |S| ≤ 4*q)
    (ht : t ≤ ε*q) (hp : |R-(2*(a*b)^2+4*(a*b)*S)| ≤ 4*(81000*t)) :
    |R| ≤ 324018*ε*q := by
  have he := (abs_nonneg _).trans ha
  have h₀ := mul_le_mul ha (ha.trans hq) (abs_nonneg _) he
  rw [← sq,sq_abs] at h₀
  have h₁ := mul_le_mul ha hs (abs_nonneg _) he
  rw [← abs_mul] at h₁
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,ht,h₀,abs_le.mp h₁,sq_nonneg (a*b),
    mul_nonneg he (he.trans hq)]

theorem rate_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ ε)
    (ha : |a*b| ≤ ε) (hq : ε ≤ q) (he : q ≤ 1)
    (hj : |J₀-16*i| ≤ 204*q+C*E) :
    |b^2*(J₀+8*a)| ≤ 228*ε*q+ε*(C*E) := by
  have h₀ := (mul_le_of_le_one_right hb.le (hb'.trans (hq.trans he))).trans hb'
  have h₁ : |b^2*(J₀-16*i)| ≤ ε*(204*q+C*E) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg b),sq]
    exact mul_le_mul h₀ hj (abs_nonneg _) (hb.trans_le hb').le
  have h₂ : |b^2*a| ≤ ε*q := by
    rw [show b^2*a = a*b*b by ring,abs_mul,abs_of_pos hb]
    exact mul_le_mul ha (hb'.trans hq) hb.le (hb.trans_le hb').le
  have h₃ : |b^2*i| ≤ ε*q := by
    rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg b) hi').trans
      ((sq b).trans_le (mul_le_mul hb' (hb'.trans hq) hb.le (hb.trans_le hb').le))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,hi]

theorem source_bound (hi : 0 < i) (hi' : i ≤ 1) (hb : 0 < b) (hb' : b ≤ ε)
    (ha : |a*b| ≤ ε) (hq : ε ≤ q) (he : q ≤ 1) (hs : |S| ≤ 4*q)
    (hj : |J₀-16*i| ≤ 204*q+C*E) (hu : |U₀| ≤ 17*q+C*E)
    (hp : |R| ≤ 324018*ε*q) (ht : |t*a| ≤ ε*q)
    (hv : |v₀-target i b S| ≤ H) :
    |source i a b S J₀ U₀ R v₀ t| ≤ H+1000000*ε*q+9*ε*(C*E) := by
  have hε := (hb.trans_le hb').le
  have h₀ := mul_le_mul (velocity_bound hi hi' hb hb' ha)
    (corr_bound hi hi' hb (hb'.trans hq) hs) (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul ha hj (abs_nonneg _) hε
  have h₂ := mul_le_mul (coeff_bound hi hi') (rate_bound hi hi' hb hb' ha hq he hj)
    (abs_nonneg _) (by norm_num)
  have h₃ : |b*U₀| ≤ ε*(17*q+C*E) := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_mul hb' hu (abs_nonneg _) hε
  have h₄ := mul_le_mul hi' ((abs_add_le _ _).trans (add_le_add h₃ hp))
    (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₀ h₁ h₂
  rw [← abs_of_pos hi,← abs_mul] at h₄
  rw [source,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,
    abs_le.mp h₄,abs_le.mp ht,abs_le.mp hv,mul_nonneg hε (hε.trans hq),
    mul_le_mul_of_nonneg_left ((abs_nonneg _).trans hj) hε]

end Backward
end Critical.TwoLoop.Physical
