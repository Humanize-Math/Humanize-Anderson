import Critical.TransitArcSecantCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

theorem harmonicFluctuation_meas (w : Input) : Measurable (p.harmonicFluctuation w) :=
  (p.harmonic_meas 0 w).sub measurable_const

include b in
theorem fluctuation_price (ha : -A ≤ y) (ht : t₀ ≤ β/2) (z : ℕ → Ω) :
    |p.harmonicFluctuation w z| ≤ X^6 := by
  let C := (α₀ 0)^2*(t₀/(β/2))+|α₀ 0|
  have ht' := div_pos (RealAxis.HeatSymbol.time_pos (-y)) (half_pos q.beta)
  have hv (r : ℕ → Ω) : |p.harmonic 0 w r| ≤ C := by
    by_cases g : s.Room w
    · rw [p.harmonic_eq _ g,Meter.diagonal]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((Meter.entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans
          ((g.contact p.bound p.arc).fixed_spec g.near q.short r).2) (sq_nonneg _)
    rw [harmonic,dif_neg g,abs_zero]
    unfold C
    positivity
  have hm : |∫ r, p.harmonic 0 w r ∂ν₀| ≤ C := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono
      ((p.harmonic_lp 0 w).integrable one_le_two).abs (integrable_const C) hv).trans_eq ?_)
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  have hr := harmonic_reference b ha (k:=0) (.inl rfl)
  have h₁ : C ≤ X^4+X^2 := by
    unfold C
    refine add_le_add ((mul_le_of_le_one_right (sq_nonneg _) ((div_le_one
      (half_pos q.beta)).mpr ht)).trans ?_) hr
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq (by ring)
  refine (abs_sub _ _).trans ((add_le_add ((hv z).trans h₁) (hm.trans h₁)).trans ?_)
  have hp := b.pos
  have h₂ : X^2 ≤ X^4 := pow_le_pow_right₀ b.one (by decide)
  have h₃ : 4 ≤ X^2 := by nlinarith only [b.large]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ X^4)]

end Shot
end Gauge
end Critical.Shield.Method.Vary
