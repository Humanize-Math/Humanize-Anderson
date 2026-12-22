import Critical.TransitFreezeMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeDiscountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Critical.Budget RealAxis.HeatSymbol

namespace Shot
variable {D X : ℝ}

private theorem still_price (Z D : ℝ) :
    D * stillPrice β (Lens.dampRate Z) / time (-(-Critical.Budget.a*Z))^3 =
      D * (16 * (‖Lens.image‖ * (1+8/β)^2)) * Real.exp ((10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z) := by
  rw [stillPrice,Lens.Pin.fee,Lens.dampRate,time,neg_mul Critical.Budget.a,neg_neg,← Real.exp_neg,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [div_eq_mul_inv,← Real.exp_neg]
  rw [show D * (‖Lens.image‖ * (16 * (1 + 8/β)^2 *
      Real.exp (2*(-(-5*(tau Critical.Budget.a*Z)))))) *
      Real.exp (-(3*(2*(-(Critical.Budget.a*Z)))) ) =
      D * (16 * (‖Lens.image‖ * (1+8/β)^2)) * (Real.exp (2*(-(-5*(tau Critical.Budget.a*Z)))) *
      Real.exp (-(3*(2*(-(Critical.Budget.a*Z)))))) by ring,← Real.exp_add]
  rw [show 2*(-(-5*(tau Critical.Budget.a*Z))) + -(3*(2*(-(Critical.Budget.a*Z)))) =
    (10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z by ring]

theorem still_discount (hC : 1 ≤ C) (hα : 10*α ≤ tau Critical.Budget.a)
    (hZ : 40 ≤ Z) (hl : 32768 * (‖Lens.image‖ * (1+8/β)^2) ≤ Z) (ha : Z ≤ A)
    (hd : D ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*Z)/4)) :
    D * stillPrice β (Lens.dampRate Z) / time (-(-Critical.Budget.a*Z))^3 + Real.exp (-A) ≤
      C/4 * Real.exp (-5*α*Z) := by
  rw [still_price]
  let r := (-A/2 + Critical.Budget.a*Z)/4 +
    (10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z
  have hh : 1024*(‖Lens.image‖ * (1+8/β)^2) ≤ Real.exp (-5*α*Z - r) := by
    have hu := mul_le_mul_of_nonneg_right hα (show 0 ≤ Z by linarith)
    have ht := Real.add_one_le_exp (-5*α*Z - r)
    unfold r tau Critical.Budget.a at ht ⊢
    unfold tau Critical.Budget.a at hu
    linarith only [ht,hu,hl,hZ,ha]
  have hw : 8 ≤ Real.exp (-5*α*Z - -A) := by
    unfold tau Critical.Budget.a at hα
    linarith only [Real.add_one_le_exp (-5*α*Z - -A),mul_le_mul_of_nonneg_right
      hα (show 0 ≤ Z by linarith),hZ,ha]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hh hw
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (by positivity)) (Real.exp_pos _).le) le_rfl).trans ?_
  rw [show 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*Z)/4) * (16*(‖Lens.image‖ * (1+8/β)^2)) *
         Real.exp ((10*tau Critical.Budget.a + 6*Critical.Budget.a)*Z) =
       4*(1+C)*(16*(‖Lens.image‖ * (1+8/β)^2))*Real.exp r by unfold r; rw [Real.exp_add]; ring]
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ C by linarith)
  have he := mul_le_mul_of_nonneg_right hC (show 0 ≤ (‖Lens.image‖ * (1+8/β)^2)*Real.exp r from by positivity)
  linarith only [hw,ht,he,mul_le_mul_of_nonneg_right hC (Real.exp_pos (-5*α*Z)).le]

end Shot

theorem point_still (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A Z C α : ℝ} {w v : Input} {s : Gauge W φ m B A}
      (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w),
      1 ≤ C → 10*α ≤ tau Critical.Budget.a → N ≤ A → A ≤ 2*N → N ∈ Icc Z (2*Z) →
      (∀ᶠ u in 𝓝 w, s.Room u) → ‖v‖ ≤ Real.exp (8*A) →
      (ν₀).real (h.safe (s.grid.firstFace (-Critical.Budget.a*Z)))ᶜ ≤
        Real.exp (-(crudePrice m+2)*A) →
      ∀ {U : (ℕ → Ω) → Operator} {D : ℝ}, 0 ≤ D →
      D ≤ 4*(1+C)*Real.exp ((-A/2 + Critical.Budget.a*Z)/4) →
      p.Points h v U D → ∀ (data : Shot.MotionData s U) {f}, Controlled Z f →
      data.Read (p.stillObserved (Lens.dampRate Z) f w) (p.stillGradient h (Lens.dampRate Z) f) →
      |p.signedStill h v f| ≤ C/4 * Real.exp (-5*α*Z) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (large_tests W φ m B hb)
  filter_upwards [eventually_ge_atTop (2*T),eventually_ge_atTop (80:ℝ),
    eventually_ge_atTop (2*(32768*(‖Lens.image‖*(1+8/β)^2)))] with N hT hN hM
  intro A Z C α w v s p h hC hα hn ha hz hw hv hbad U D hd hD hp data f hf hread
  have hh := ht Z (by linarith only [hT,hz.2]) A
    ⟨hz.1.trans hn,by linarith only [ha,hz.2]⟩ s
  exact (p.still_points h hh hf hw hv hbad data hread hp hd).trans
    (Shot.still_discount (β := β) hC hα (by linarith only [hN,hz.2])
      (by linarith only [hM,hz.2]) (hz.1.trans hn) hD)

end Gauge
end Critical.Shield.Method.Vary
