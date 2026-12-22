import Critical.SpatialRestartFourthSumCost
import Critical.SpatialRestartFourthSchur
import Critical.SpatialRestartFourthEnvelope
import Critical.SpatialRestartFourthPrices
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticIntegrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem integrated {F : Field} {K L : ℝ} {p q : UnitTorus → ℝ}
    {U E : UnitTorus → ℝ} (hE : Continuous E)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hm : Integrable q ν)
    (hu : ∀ x, U x ^ 4 ≤ C/s^4*weighted a x f 4)
    (hp : ∀ x, p x^4 ≤ q x)
    (hz : ∀ y, (∫ x, q x * window a x y) ≤ K*s^4)
    (h₁ : ∀ x, ‖F x‖ ≤ L*p x*U x+E x) :
    mass F ≤ 8*four E^4 + 8*L^4*C*K*mass f := by
  let c := 8*L^4*(C/s^4)
  have hc : 0 ≤ c := by unfold c; positivity
  have hw := (weighted_fubini hm ha f).1
  have hh (x : UnitTorus) : ‖F x‖^4 ≤ 8*E x^4 + c*(q x * weighted a x f 4) := by
    have hq : 0 ≤ q x := (show 0 ≤ p x ^ 4 by positivity).trans (hp x)
    have h := (pow_le_pow_left₀ (norm_nonneg _) (h₁ x) 4).trans (sum_fourth _ _)
    have hd := mul_le_mul (hp x) (hu x) (by positivity) hq
    have h' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8*L^4)
    unfold c
    linarith only [h,h']
  have hb : Integrable (fun x => 8*E x^4) ν := ci (by fun_prop)
  have h := integral_mono (ci (by fun_prop)) (hb.add (hw.const_mul c)) hh
  change mass F ≤ ∫ x, 8*E x^4 + c*(q x * weighted a x f 4) at h
  rw [integral_add hb (hw.const_mul c),integral_const_mul,integral_const_mul] at h
  rw [four_pow hE]
  refine h.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (weighted_le hm ha f hz) hc).trans_eq ?_
  unfold c
  field_simp
  ring

end Critical.Shield.Spatial.Quartic
