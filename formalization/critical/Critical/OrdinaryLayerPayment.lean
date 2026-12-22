import Critical.OrdinaryThirdBound

/-! Payment for the decaying term after integrating the second equation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryPaymentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Ordinary
open Mean.PairPath OffBall.Source.Boot WickPrefix


theorem pair_payment {a b c U C D A H M v : ℝ} (hn : 0 < N)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hb : 0 ≤ b) (h₁ : a ≤ U + H/N) (h₂ : b ≤ M/N)
    (h₃ : c ≤ A*tiny N^1024 + D*tiny N^1018*v) :
    C*(c+2*(a*b)) ≤
      (C*(A+2*H*M)*tiny N^1024 + (2*C*M)/N*U) + C*D*tiny N^1018*v := by
  refine (mul_le_mul_of_nonneg_left (add_le_add h₃
    (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hb (by positivity)) zero_le_two)) hC).trans_eq ?_
  rw [show tiny N^1024 = N⁻¹^2 by rw [← tiny_512 hn,← pow_mul]]
  ring

theorem layer_decay {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ Real.exp (-x/2) ∧ x * Real.exp (-x) ≤ 2 * Real.exp (-x/2) := by
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  have he : x ≤ 2*Real.exp (x/2) := by linarith only [Real.add_one_le_exp (x/2)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show x/2 + -x = -x/2 by ring]

def fee (A D H L T C : ℝ) := C*(A+2*D+L+H+T)

theorem layer_payment {x U A D H L T C b z : ℝ}
    (hn : 1 ≤ N) (hx : 0 ≤ x) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hh : 0 ≤ H) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (hb : b ≤ A/N) (hz : z ≤ L*tiny N^1024) :
    C*(Real.exp (-x)*b + z + (H*tiny N^1024 + T/N*U)) +
      x*(C*(D*tiny N^1018)*Real.exp (-x)) ≤
      fee A D H L T C / N * Real.exp (-x/2) + fee A D H L T C*tiny N^1024 +
      fee A D H L T C / N * U := by
  have hp := zero_lt_one.trans_le hn
  have htiny := tiny_pos hp
  have h₀ : tiny N^1018 ≤ N⁻¹ :=
    (pow_le_pow_of_le_one htiny.le (tiny_small hn) (by decide : 512 ≤ 1018)).trans_eq (tiny_512 hp)
  obtain ⟨h₁,h₂⟩ := layer_decay hx
  have hm := mul_le_mul h₀ h₂ (mul_nonneg hx (Real.exp_pos _).le) (inv_nonneg.mpr hp.le)
  have he := mul_le_mul_of_nonneg_left hm (mul_nonneg hC hd)
  have hk := mul_le_mul h₁ (le_refl (A/N)) (by positivity) (Real.exp_pos _).le
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans hk) hz) (le_refl _)) hC)
    (le_refl _)).trans ?_
  let K := fee A D H L T C
  have hf : C*(A+2*D) ≤ K := mul_le_mul_of_nonneg_left (by linarith only [hh,hl,ht]) hC
  have hg : C*(L+H) ≤ K := mul_le_mul_of_nonneg_left (by linarith only [ha,hd,ht]) hC
  have hi : C*T ≤ K := mul_le_mul_of_nonneg_left (by linarith only [ha,hd,hl,hh]) hC
  have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf hp.le) (Real.exp_pos (-x/2)).le
  have h₄ := mul_le_mul_of_nonneg_right hg (pow_nonneg htiny.le 1024)
  have h₅ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi hp.le) hU
  change _ ≤ K / N * Real.exp (-x/2) + K*tiny N^1024 + K / N * U
  simp only [div_eq_mul_inv] at he h₃ h₄ h₅ ⊢
  linarith only [he,h₃,h₄,h₅]

end Ordinary
end Critical.Shield.Method
