import Critical.TransitArcMeanSignal
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMeanMaskSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

variable {x : Coordinates.Kinetic} {M : ℝ}


local notation "mode" => torusOperatorMode 1
variable {U : (ℕ → Ω) → Op} {i j : Fin 4}


variable {H : ℝ} {S : Set (ℕ → Ω)} {k : Grid 4}

omit [MeasurableSpace Ω] in
theorem signal_point (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8)
    (hh : 256 ≤ H) (hw : 1/t ≤ H)
    (hk : k = 0 ∨ Switched i j k) (v : ℕ → Ω) (hq : ‖Q v‖ ≤ σ*H^14) :
    |signal t x Q k v| ≤ σ*H^18 := by
  have hp := refSum_pos ht hx k
  have ha : 0 < H := by linarith only [hh]
  have h₀ : t*refSum t x k ≤ 256 := by
    rcases hk with rfl|h
    · exact (shape_zero ht hu hx).2.trans (by norm_num)
    exact h.price ht hu hx
  have h₁ : refSum t x k ≤ H^2 := by
    have he := (le_div_iff₀' ht).mpr h₀
    rw [← mul_one_div] at he
    exact he.trans ((mul_le_mul hh hw (by positivity) ha.le).trans_eq (sq H).symm)
  have he : |entry (mode k) (Q v)| ≤ ‖Q v‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] using
      (Q v).le_opNorm (mode k)
  rw [signal,differential,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul (pow_le_pow_left₀ hp.le h₁ 2) (he.trans hq)
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem signal_fade (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8)
    (hh : 256 ≤ H) (hw : 1/t ≤ H)
    (hq : Integrable Q μ₀) (hS : MeasurableSet S)
    (hQ : ∀ᵐ z ∂μ₀, ‖Q z‖ ≤ σ*H^14)
    (hk : k = 0 ∨ Switched i j k) :
    |mean μ₀ (signal t x Q) k - ∫ z in S, signal t x Q k z ∂μ₀| ≤
      (μ₀).real Sᶜ*(σ*H^18) := by
  have hi := signal_integrable hq t x k
  rw [mean,← integral_add_compl hS hi,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (σ*H^18)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_of_ae hQ] with z hz
    rw [Real.norm_eq_abs]
    exact signal_point ht hu hx hh hw hk z hz
  rw [setIntegral_const,smul_eq_mul]

end Critical.LinearFlow.Meter
