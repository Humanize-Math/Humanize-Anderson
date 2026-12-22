import Critical.AnnulusPowerRescue

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highJacketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
theorem weighted_integral_bound16 (ha : 0 ≤ a) (f : Field)
    (h : ∀ x, (∫ y, window a x y) ≤ B) :
    (∫ x, weighted a x f 16) ≤ B * mass16 f := by
  have hh (y : UnitTorus) : (∫ x, (1:ℝ) * window a x y) ≤ B := by
    have hg (x) : (1:ℝ)*window a x y = window a y x := by rw [one_mul,window,window,dist_comm]
    simp_rw [hg]
    exact h y
  simpa only [one_mul] using weighted_le16 (integrable_const 1) ha f hh

theorem wages_mass16 (s κ : ℝ) (u : UV) :
    mass16 (wages s κ u) = cost16 s κ u ^ 16 := by
  rw [mass16,cost16_pow]
  simp_rw [wages_norm]

theorem jacket_sixteen (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 < B) (hb : ∀ x, (∫ y, window a x y) ≤ B*s^4) (κ : ℝ) (u : UV) :
    sixteen (jacket s κ a u) ^ 16 ≤ (B / tax κ)^8 * cost16 s κ u ^ 16 := by
  have ht := tax_pos κ
  let f := wages s κ u
  have hw (x : UnitTorus) : (jacket s κ a u x) ^ 16 ≤
      (B*s^4)^7/(s^4*tax κ)^8 * weighted a x f 16 := by
    have hh := weighted_eighth a x f (by positivity) (hb x)
    unfold jacket
    rw [show (16:ℕ) = 2*8 by decide,pow_mul,Real.sq_sqrt
      (div_nonneg (weighted_nn _ _ _ _) (by positivity)),div_pow]
    refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
    ring
  rw [sixteen_pow (jacket_cts _ _ _ _)]
  refine (integral_mono (ci ((jacket_cts _ _ _ _).pow 16))
    ((ci (weighted_cts16 a f)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (weighted_integral_bound16 ha f hb)
    (by positivity : 0 ≤ (B*s^4)^7/(s^4*tax κ)^8)).trans_eq ?_
  rw [show mass16 f = cost16 s κ u^16 from wages_mass16 _ _ _]
  field_simp
  ring

end Critical.Shield.Spatial.Quartic
