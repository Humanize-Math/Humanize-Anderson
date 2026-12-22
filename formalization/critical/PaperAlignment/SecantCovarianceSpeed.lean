import PaperAlignment.SecantMassVelocity

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantCovarianceSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

variable {σ g Q : ℝ}

/-- The recorded coefficient in the covariance row is the derivative of
the square of the coupling. Both square-root bounds enter the price. -/
theorem secant_covariance_speed (hn : 0 < N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hg : 0 < g) (hq : g^2*L ≤ 64)
    (hs : 0 < σ) (hm : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hQ : 25600 ≤ 1601*Q) :
    |2*g*l| ≤ 1601*(Q*σ)/L := by
  have hp := hn.trans_le hl
  have ht := Real.sqrt_pos.mpr hn
  have hh : g*Real.sqrt L ≤ 8 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hp.le]
    linarith only [hq]
  have hw : Real.sqrt L ≤ 2*Real.sqrt N := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt hp.le,mul_pow,Real.sq_sqrt hn.le]
    linarith only [hu,hn]
  rw [abs_mul,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs] at hm
  have he : |l| * Real.sqrt N ≤ 800*σ := by
    rw [← mul_div_assoc,mul_comm σ] at hm
    exact (le_div_iff₀ ht).mp hm
  rw [le_div_iff₀ hp,abs_mul,abs_of_pos (by positivity : 0 < 2*g)]
  calc
    _ = 2*(g*Real.sqrt L)*(|l| * Real.sqrt L) := by
      rw [show 2*(g*Real.sqrt L)*(|l| * Real.sqrt L) = 2*g*|l| * (Real.sqrt L)^2 by ring,
        Real.sq_sqrt hp.le]
    _ ≤ 2*8*(|l| * (2*Real.sqrt N)) := by gcongr
    _ ≤ 1601*(Q*σ) := by linarith only [he,mul_le_mul_of_nonneg_right hQ hs.le]

theorem secant_covariance_speed_price (hβ : 0 < β) (hb : β ≤ 1) (hc : 1 ≤ C)
    (hp : 400*C*(1024/β^2) ≤ 1601*Q) : 25600 ≤ 1601*Q := by
  have he : (1024:ℝ) ≤ 1024/β^2 := (le_div_iff₀ (sq_pos_of_pos hβ)).mpr
    (by nlinarith only [hb,hβ])
  exact le_trans (by linarith only [mul_le_mul hc he (by norm_num) (by linarith only [hc])]) hp

end Gauge
end Critical.Shield.Method.Vary
