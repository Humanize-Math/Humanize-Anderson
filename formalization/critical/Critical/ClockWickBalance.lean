import Critical.ClockWickMass

/-! A coarse covariance pinning error is sufficient for the unstable zero mode. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




namespace WickPrefix


theorem density_rate {a s E g p Y K : ℝ} (hn : 0 < N) (hs : 0 < s) (hu : s ≤ N⁻¹)
    (hg : 1/2 ≤ g) (hp : 0 < p) (hY : |Y-2*κ| ≤ 5000*N⁻¹+10*(E/p))
    (hK : |K| ≤ tiny N^750) :
    |-2*s*a+2*a^2+(Y-2*κ)*(p/g)+κ*(K/g)| ≤
      2*N⁻¹*|a|+2*|a|^2+10000*N⁻¹*p+20*E+2*tiny N^750 := by
  have hg' : 0 < g := by linarith only [hg]
  have hi : g⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hg']; linarith only [hg]
  have h : |(Y-2*κ)*(p/g)| ≤ 10000*N⁻¹*p+20*E := by
    rw [abs_mul,abs_of_pos (div_pos hp hg'),div_eq_mul_inv,← mul_assoc]
    have h₀ := mul_le_mul_of_nonneg_right hY hp.le
    rw [add_mul, mul_assoc 10, div_mul_cancel₀ _ hp.ne'] at h₀
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ |Y-2*κ| * p)).trans
      (by linarith only [h₀])
  have hk : |κ*(K/g)| ≤ 2*tiny N^750 := by
    rw [abs_mul,abs_of_pos κ_pos,abs_div,abs_of_pos hg',div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) κ_le).trans
      ((mul_le_mul hK hi (by positivity) (pow_nonneg (tiny_pos hn).le _)).trans_eq (mul_comm _ _))
  apply (abs_add_le ..).trans
  refine add_le_add ((abs_add_le ..).trans ?_) hk
  rw [add_assoc (_+_) _ (20*E)]
  refine add_le_add ((abs_add_le ..).trans ?_) h
  simp only [abs_mul,abs_neg,abs_of_pos hs,abs_of_pos (zero_lt_two' ℝ),abs_pow]
  exact add_le_add (by gcongr) le_rfl

theorem balance_cost {C D H : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ {a p E o t : ℝ}, |a| ≤ C/N → p ≤ D/N →
      E ≤ H/N*(tiny N^505+Real.exp (-(t-o))) →
      2*N⁻¹*|a|+2*|a|^2+10000*N⁻¹*p+20*E+2*tiny N^750 ≤ 2*threshold N o t := by
  let A := 2*C+2*C^2+10000*D+20*H
  have ha : 0 ≤ A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),threshold_eventually ha] with N hn hz
  intro a p E o t hs hp hE
  have h := zero_lt_one.trans_le hn
  obtain ⟨h₁,h₂⟩ := hz o t
  rw [two_mul (threshold ..)]
  refine add_le_add (le_trans ?_ h₁) h₂
  have h₃ : N⁻¹*N⁻¹ ≤ tiny N^761 := by
    rw [← tiny_512 h,← pow_add]
    exact pow_le_pow_of_le_one (tiny_pos h).le (tiny_small hn) (by decide)
  have h₄ : N⁻¹*tiny N^505 ≤ tiny N^761 := by
    rw [← tiny_512 h,← pow_add]
    exact pow_le_pow_of_le_one (tiny_pos h).le (tiny_small hn) (by decide)
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [div_eq_mul_inv] at hs hp hE h₅
  unfold A
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ N⁻¹),h₅,
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ N⁻¹),hE,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*C+2*C^2+10000*D),
    mul_le_mul_of_nonneg_left h₄ hH,
    mul_nonneg (by positivity : 0 ≤ 2*C+2*C^2+10000*D)
      (by positivity : 0 ≤ N⁻¹*Real.exp (-(t-o)))]

end WickPrefix
end Critical.Shield.Method
