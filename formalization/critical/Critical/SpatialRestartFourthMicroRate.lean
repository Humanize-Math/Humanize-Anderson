import Critical.SpatialRestartFourthLastD

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticMicroRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


variable {R S U V W X D₀ T : ℝ}

def lastBill (C B D T : ℝ) :=
  8*C^4*B + 8*(8*(6*C)^4*D + 8*(16*(6*C)^2*T^4))

theorem lastBill_nn (hB : 0 ≤ B) (hD : 0 ≤ D) (C T : ℝ) :
    0 ≤ lastBill C B D T := by unfold lastBill; positivity

theorem shrink (hs : 1/4^n ≤ s^2) (hr : 0 ≤ R) (hR : s^2*R ≤ T*S) (hS : S^4 ≤ X) :
    (6*C*R)^2*((s^2/4^n)*R)^2 ≤ (6*C)^2*T^4*X := by
  have hh : (6*C*R)^2*((s^2/4^n)*R)^2 = (6*C)^2*(s^2*R^2*(1/4^n))^2 := by ring
  have hd : s^2*R^2*(1/4^n) ≤ (T*S)^2 :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      ((le_of_eq (show s^2*R^2*s^2=(s^2*R)^2 by ring)).trans (pow_le_pow_left₀ (by positivity) hR _))
  rw [hh]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
    (sq_nonneg _)).trans ?_
  rw [← pow_mul,show (2:ℕ)*2=4 by decide,mul_pow T S,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

theorem last_rate (hU : U ≤ B*X) (hV : V ≤ D*X)
    (hW : (6*C*R)^2*((s^2/4^n)*R)^2 ≤ (6*C)^2*T^4*X)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hn : 1 ≤ (n:ℝ)) :
    microFee C U V R s n ≤ lastBill C B D T * n^4 * X := by
  have ha := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 8*C^4)
  have hb := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 64*(n*(6*C))^4)
  have hc := one_le_pow₀ hn (n:=4)
  have hd := le_mul_of_one_le_left (by positivity : 0 ≤ 8*C^4*B*X) hc
  have he := le_mul_of_one_le_left (by positivity : 0 ≤ (6*C)^2*T^4*X) hc
  unfold microFee lastBill
  linarith only [ha,hb,hd,he,hW]

end Critical.Shield.Spatial.Quartic
