import Critical.ClockCutCircuit
import Critical.ClockManyFifthBound

/-! Power counting for the four-point transport and its initial strip. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 590000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}










def bulk (K A C Q : ℝ) :=
  12*(272*(1+A)+4+12*(1+K*(C+12*K^2)))+648*K^2*Q

def strip (K D : ℝ) :=
  12*(272 +12*(1+K*D))+3+216*K^3

theorem strip_initial {K D r : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) (hr : 0 < r) (hu : r ≤ 1) :
    3*r^1262+216*(K*r^512)^3 ≤ strip K D*r^1262 := by
  rw [mul_pow,← pow_mul]
  have hs : r^(512*3) ≤ r^1262 := pow_le_pow_of_le_one hr.le hu (by decide)
  unfold strip
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K^3),
    show 0 ≤ r^1262 by positivity,show 0 ≤ K*D*r^1262 by positivity]

theorem powers {K A C D Q r T E m p a b c d f : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ Q)
    (hr : 0 < r) (hu : r ≤ 1) (ht : 0 < T) (ht' : T ≤ r^512) (he : 0 ≤ E)
    (hm : 0 ≤ m) (hm' : m ≤ K*r^512) (hp : T*p ≤ r^494)
    (h₃ : 0 ≤ a) (h₃' : a ≤ r^1006*T)
    (h₄ : 0 ≤ b) (h₄' : b ≤ r^1262*T^2)
    (h₅ : c ≤ ((1+A)*r^1755+r^1518*E)*T^3)
    (h₂ : d ≤ r^1016+r^511*E) (hf : 0 ≤ f)
    (hf' : f ≤ (C*r^1262+D*r^1005*E)*T) :
    12*(272*c/T+4*T*p*b+6*(2*T*(d*a + m*(f+12*T^2*m^2))))+648*T^2*m^2*(Q*r^988)
      ≤ (bulk K A C Q*r^1755+strip K D*r^1262*E)*T^2 := by
  have hw {m n : ℕ} (h : m ≤ n) : r^n ≤ r^m := pow_le_pow_of_le_one hr.le hu h
  have hm₂ := pow_le_pow_left₀ hm hm' 2
  rw [mul_pow,← pow_mul] at hm₂
  change m^2 ≤ K^2*r^1024 at hm₂
  have hg : f+12*T^2*m^2 ≤ ((C+12*K^2)*r^1262 + D*r^1005*E)*T := by
    have hh := mul_le_mul ht' hm₂ (sq_nonneg _) (by positivity)
    rw [mul_left_comm _ (K^2),← pow_add] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hw (show 1262 ≤ 512+1024 by decide))
      (sq_nonneg _))
    linarith only [hf',mul_le_mul_of_nonneg_right hh' ht.le]
  have hg' := mul_le_mul hm' hg (by positivity) (by positivity)
  have heq : m*(f+12*T^2*m^2) ≤ (K*(C+12*K^2)*r^1755 + K*D*r^1262*E)*T := by
    have hh₁ := hw (show 1755 ≤ 1774 by decide)
    have hh₂ := hw (show 1262 ≤ 1517 by decide)
    rw [show K*r^512*(((C+12*K^2)*r^1262 + D*r^1005*E)*T) =
        (K*(C+12*K^2)*r^1774+K*D*r^1517*E)*T by ring] at hg'
    apply hg'.trans
    gcongr
  have hl : d*a ≤ (r^1755+r^1262*E)*T := by
    have hh := mul_le_mul h₂ h₃' h₃ (add_nonneg (pow_nonneg hr.le _) (mul_nonneg (pow_nonneg hr.le _) he))
    rw [show (r^1016+r^511*E)*(r^1006*T) = (r^2022+r^1517*E)*T by ring] at hh
    have hh₁ := hw (show 1755 ≤ 2022 by decide)
    have hh₂ := hw (show 1262 ≤ 1517 by decide)
    apply hh.trans
    gcongr
  have hv : T*p*b ≤ r^1755*T^2 := by
    have hh := mul_le_mul hp h₄' h₄ (by positivity)
    rw [← mul_assoc,← pow_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hw (by decide)) (sq_nonneg _))
  have hz : c/T ≤ ((1+A)*r^1755+r^1262*E)*T^2 := by
    rw [div_le_iff₀ ht,mul_assoc _ (T^2),← pow_succ]
    have hx := hw (show 1262 ≤ 1518 by decide)
    apply h₅.trans
    gcongr
  have ht'' : m^2*r^988 ≤ K^2*r^1755 := by
    have hh := mul_le_mul_of_nonneg_right hm₂ (by positivity : 0 ≤ r^988)
    rw [mul_assoc,← pow_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hw (by decide)) (sq_nonneg _))
  rw [mul_div_assoc]
  unfold strip bulk
  linarith only [hz,hv,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_right heq ht.le,mul_le_mul_of_nonneg_right ht''
      (show 0 ≤ T^2*Q by positivity),mul_nonneg (mul_nonneg (pow_nonneg hr.le 1262) he) (sq_nonneg T),
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hk 3) (pow_nonneg hr.le 1262)) he) (sq_nonneg T)]

end FourPoint
end Critical.TwoLoop.Physical.Character

