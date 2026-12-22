import PaperAlignment.SpeedCoefficient

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldAnchorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)

theorem GoodSpeeds.anchor {θ : ℝ} (h : GoodSpeeds W φ m B J R N C θ r)
    (v : PaperField r N n η) (hn : N < (n:ℝ)+1)
    {p : StripPoint} (hp : PaperSite W φ m B J R N L η n p)
    (hd : fromPaper p ∈ r.domain N n) (hb : β ≤ 1) (hN : 64 ≤ N) :
    let q := p.2.1.2.1
    let s₀ := Tangent.Radii.radius N (max N (n:ℝ)) θ 0
    |(v.velocity p).2.1 + Gauge.leading p.2.2*q^2| ≤
      (Tangent.cost C+37)*q^2*N^(-1/200:ℝ) ∧
    ‖kinetic (v.velocity p)‖ ≤ (184*(1+C)+1)*q*N^(-1/200:ℝ) ∧
    s₀^2 * |(v.velocity p).1| ≤ 2*N := by
  obtain ⟨hu,hv,hm⟩ := h.paper v hn hp hd
  intro q s₀
  refine ⟨?_,hv,(mul_comm _ _).trans_le hm⟩
  have he : |Gauge.leading p.2.2 - Gauge.leading (fromPaper p).2.1| ≤
      36*N^(-1/200:ℝ) := hp.1.leading_anchor hb hN hn
  have h₀ : |(Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1)*q^2| ≤
      36*N^(-1/200:ℝ)*q^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  rw [show (v.velocity p).2.1 + Gauge.leading p.2.2*q^2 =
    ((v.velocity p).2.1+Gauge.leading (fromPaper p).2.1*q^2) +
      (Gauge.leading p.2.2-Gauge.leading (fromPaper p).2.1)*q^2 by ring]
  refine (abs_add_le _ _).trans ((add_le_add hu h₀).trans_eq ?_)
  unfold q
  ring

end Critical.Shield.Method.Vary
