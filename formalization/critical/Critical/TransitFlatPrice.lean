import Critical.TransitFlatTape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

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


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData
variable {H T σ : ℝ}

theorem stationary_norm (hA : 0 ≤ A) (ha : Real.exp (-2*A) ≤ σ)
    (hl : 1 ≤ L) (hu : 0 ≤ U) (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U)
    (hh : 1601*(L*U)+|-e.1*σ^2| ≤ H) :
    ‖((0,e,0) : Input)‖ ≤ Real.exp (4*A)*H := by
  have he : 1 ≤ Real.exp (4*A) := Real.one_le_exp_iff.mpr (by linarith only [hA])
  have ht := le_mul_of_one_le_left hu hl
  have hu' : 1601*U ≤ H := by linarith only [hh,ht,abs_nonneg (-e.1*σ^2)]
  have hp := hu'.trans (le_mul_of_one_le_left (by linarith only [hu,hu']) he)
  have hc : 1 ≤ Real.exp (4*A)*σ^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ha 2)
      (Real.exp_pos _).le)
    rw [sq,← Real.exp_add,← Real.exp_add,show 4*A+(-2*A+-2*A) = 0 by ring,Real.exp_zero]
  have hm : |e.1| ≤ Real.exp (4*A)*H := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg σ)] at hh
    refine (le_mul_of_one_le_left (abs_nonneg _) hc).trans ?_
    rw [mul_assoc,mul_comm (σ^2)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,ht,hu]) (Real.exp_pos _).le
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hv
  simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs]
  exact max_le ((abs_nonneg _).trans hm) (max_le (max_le hm (max_le
    (by linarith only [hv,hp,norm_nonneg e.2.2,abs_nonneg e.2.1])
    (by linarith only [hv,hp,abs_nonneg e.2.1]))) ((abs_nonneg _).trans hm))

theorem terminal_reserve (p : Tangent.Budget) (hp : 1 ≤ p.C)
    (hb : 400*p.C*(2400*R+1024/β^2) ≤ 1601*L) (hc : 1600*p.C ≤ Real.exp (5*A))
    (hu : 0 ≤ U) (hl : 1 ≤ L) (hh : 1601*(L*U) ≤ H) :
    2400*R*U + p.slack H/2 + (1024/β^2)*U +
      (4*Real.exp (-(9*A)))*(Real.exp (4*A)*H) ≤ p.slack H := by
  have ha := zero_lt_one.trans_le hp
  have hz : 0 ≤ H := (by have := zero_lt_one.trans_le hl; positivity : 0 ≤ 1601*(L*U)).trans hh
  have ht : 2400*R*U + (1024/β^2)*U ≤ p.slack H/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 400*p.C by positivity)
    linarith only [p.slack_cost (H:=H) hp,hh,mul_le_mul_of_nonneg_right hb hu]
  have he : (4*Real.exp (-(9*A)))*(Real.exp (4*A)*H) ≤ p.slack H/4 := by
    have eq : (4*Real.exp (-(9*A)))*(Real.exp (4*A)*H) = 4*H / Real.exp (5*A) := by
      rw [div_eq_mul_inv,← Real.exp_neg,show -(5*A) = -(9*A)+4*A by ring,Real.exp_add]
      ring
    rw [eq,Tangent.Budget.slack]
    exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*H) (by positivity) hc).trans_eq
      (by field_simp; ring)
  linarith only [ht,he]

end Gauge
end Critical.Shield.Method.Vary
