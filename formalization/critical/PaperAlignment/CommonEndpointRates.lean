import PaperAlignment.CommonEndpointReading

/-! Express the uniform bounds with the strip index n and ν = 1/200. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
open Trajectory (Sensors)
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


private theorem from_scale {t : ℝ} (ha : activeStrip N n) (hn : 64 ≤ N) (ht : 0 < t) :
    N^(-t) ≤ 4^t * (n:ℝ)^(-t) := by
  have hp : 0 < (n:ℝ) := by linarith only [hn,ha.1]
  have hl := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n:ℝ)/4)
    (show (n:ℝ)/4 ≤ N by linarith only [ha.2]) (neg_nonpos.mpr ht.le)
  refine hl.trans_eq ?_
  rw [Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,mul_comm]

variable {v₁ : PaperField (dampedRules W φ m B J R C r) N n (1/Real.sqrt (2*N))}

theorem detector_global_speed
    (v : PaperField (dampedRules W φ m B J R C r) N n η)
    (ha : activeStrip N n) (hn : 64 ≤ N) (p : StripPoint) :
    ‖kinetic (v.velocity p)‖ ≤
      ((max r.K (184*(1+|C|)*64))*4^(1+1/200:ℝ))*(n:ℝ)^(-1-1/200:ℝ) := by
  let K := max r.K (184*(1+|C|)*64)
  have hk : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1280).trans (r.size.trans (le_max_left _ _))
  have hs : ‖kinetic (v.velocity p)‖ ≤ K * N^(-(2*(1/400:ℝ)))/N := v.speed p
  apply hs.trans
  rw [show -(2*(1/400:ℝ)) = -1/200 by norm_num,
    show (-1-1/200:ℝ) = -(1+1/200) by norm_num,mul_assoc]
  have he : N^(-(1+1/200:ℝ)) = N^(-1/200:ℝ)/N := by
    rw [show -(1+1/200:ℝ) = -1/200-1 by norm_num,
      Real.rpow_sub (by linarith only [hn] : (0:ℝ) < N),Real.rpow_one]
  rw [mul_div_assoc,← he]
  exact mul_le_mul_of_nonneg_left (from_scale ha hn (by norm_num)) hk

theorem DetectorEstimates.speeds_n
    (h : DetectorEstimates W φ m B J R α C θ K Z N n r v₁)
    (ha : activeStrip N n) (hn : 64 ≤ N) {p : StripPoint}
    (hp : PaperSite W φ m B J R N L (1/Real.sqrt (2*N)) n p) :
    let q := p.2.1.2.1
    let s₀ := Tangent.Radii.radius N (max N (n:ℝ)) θ 0
    |(v₁.velocity p).2.1 + Gauge.leading p.2.2*q^2| ≤
      (|Tangent.cost C+37| *4^(1/200:ℝ))*q^2*(n:ℝ)^(-1/200:ℝ) ∧
    ‖kinetic (v₁.velocity p)‖ ≤
      (|184*(1+C)+1| *4^(1/200:ℝ))*q*(n:ℝ)^(-1/200:ℝ) ∧
    s₀^2 * |(v₁.velocity p).1| ≤ (n:ℝ)^2 := by
  intro q s₀
  obtain ⟨h₁,h₂,h₃⟩ := h.speeds L p hp
  have hs (c u : ℝ) (hu : 0 ≤ u) :
      c*u*N^(-1/200:ℝ) ≤ (|c| *4^(1/200:ℝ))*u*(n:ℝ)^(-1/200:ℝ) := by
    have hc : N^(-1/200:ℝ) ≤ 4^(1/200:ℝ)*(n:ℝ)^(-1/200:ℝ) := by
      rw [show (-1/200:ℝ) = -(1/200) by norm_num]
      exact from_scale ha hn (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self c) hu) hc
      (Real.rpow_nonneg (by linarith only [hn]) _) (by positivity)).trans_eq (by ring)
  refine ⟨h₁.trans (hs _ _ (sq_nonneg _)),h₂.trans (hs _ _ hp.2.2.le),h₃.trans ?_⟩
  nlinarith only [hn,ha.1,sq_nonneg ((n:ℝ)-2)]

end Critical.Shield.Method.Vary
