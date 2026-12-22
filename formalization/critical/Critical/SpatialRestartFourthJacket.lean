import Critical.SpatialRestartFourthTransport

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticJacketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def jacket (s κ a : ℝ) (u : UV) (x : UnitTorus) :=
  Real.sqrt (weighted a x (wages s κ u) 2/(s^4*tax κ))

theorem jacket_nn (s κ a : ℝ) (u : UV) (x : UnitTorus) : 0 ≤ jacket s κ a u x :=
  Real.sqrt_nonneg _

theorem jacket_cts (s κ a : ℝ) (u : UV) : Continuous (jacket s κ a u) := by
  let f := wages s κ u
  have hc : Continuous (fun z : UnitTorus × UnitTorus =>
      window a z.1 z.2 * ‖f z.2‖^2) := by unfold window; fun_prop
  have hh : Continuous (fun x => weighted a x f 2) := by
    simpa only [weighted,setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ:=ν) hc isCompact_univ
  exact (hh.div_const _).sqrt

theorem wrapped (hs : Small s) (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hu : 3*(a*s) ≤ κ) (x y : UnitTorus) (u : UV) :
    window a x y * W y s κ u ≤ jacket s κ a u x := by
  apply Real.le_sqrt_of_sq_le
  have := tax_pos κ
  have := hs.pos
  exact (le_div_iff₀' (by positivity)).mpr (weighted_amp hs hk ha hu x y u)

theorem weighted_integral_bound (ha : 0 ≤ a) (f : Field)
    (h : ∀ x, (∫ y, window a x y) ≤ B) :
    (∫ x, weighted a x f 4) ≤ B * mass f := by
  have hh (y : UnitTorus) : (∫ x, (1:ℝ) * window a x y) ≤ B := by
    have hg (x) : (1:ℝ)*window a x y = window a y x := by rw [one_mul,window,window,dist_comm]
    simp_rw [hg]
    exact h y
  simpa only [one_mul] using weighted_le (integrable_const 1) ha f hh

theorem jacket_four (hs : 0 < s) (ha : 0 ≤ a)
    (hB : 0 < B) (hb : ∀ x, (∫ y, window a x y) ≤ B*s^4) (κ : ℝ) (u : UV) :
    four (jacket s κ a u) ^ 4 ≤ (B / tax κ)^2 * cost s κ u ^ 4 := by
  have ht := tax_pos κ
  let f := wages s κ u
  have hw (x : UnitTorus) : (jacket s κ a u x) ^ 4 ≤
      (B*s^4)/(s^4*tax κ)^2 * weighted a x f 4 := by
    have hh := weighted_sq a x f (by positivity) (hb x)
    unfold jacket
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt
      (div_nonneg (weighted_nn _ _ _ _) (by positivity)),div_pow]
    refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
    ring
  rw [four_pow (jacket_cts _ _ _ _)]
  refine (integral_mono (ci ((jacket_cts _ _ _ _).pow 4))
    ((ci (weighted_cts a f)).const_mul _) hw).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (weighted_integral_bound ha f hb)
    (by positivity : 0 ≤ B*s^4/(s^4*tax κ)^2)).trans_eq ?_
  rw [show mass f = cost s κ u^4 from wages_mass _ _ _]
  field_simp
  ring

end Critical.Shield.Spatial.Quartic
