import PaperAlignment.SecantLoss

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantCouplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Reset

def readCharge (N : ℝ) (x z : State) := Real.exp (-N/100)*(|x.1-z.1|+1)

theorem normalized_coupling (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ) (hr : 0 < R)
    (hu : β ≤ 1/100000000) (he : 0 < ε)
    (hd : ∀ᶠ L in atTop, AcrossMass W φ m m B (5*R+1) J L) :
    ∀ᶠ N in atTop, PowerWindow W φ m B J R N (ε/2) →
    ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      (∀ (b x z : State), x ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        x.2 = z.2 → ‖kinetic b‖ ≤ 1/16 → (∀ i j, |G x i j-G b i j| ≤ β/1024) →
        |v.frozenVar N (facePoint L x) b-v.frozenVar N (facePoint L z) b| ≤ readCharge N x z ∧
        ∀ i j, |v.frozenMatrix N (facePoint L x) b i j -
          v.frozenMatrix N (facePoint L z) b i j| ≤ readCharge N x z) →
      v.SameCoupling N J R ε (Real.exp (-(2*(1/400))*N)) := by
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hd
  filter_upwards [price_absorbed,eventually_ge_atTop (2:ℝ),eventually_ge_atTop L₀,
    eventually_ge_atTop (chordMassPrice β R)] with N hp hn h₀ hk
  intro hw L v hl ht h b x z hx hz he'
  have hN : 0 < N := by linarith only [hn]
  have hh := paid_mass (hL L (h₀.trans hl)) hu hr hx.1 hz.1 he' hx.2.1 hz.2.1
  have hc : |x.1-z.1| ≤ Real.exp (N/500) := by
    refine hh.trans ((mul_le_of_le_one_left (Real.exp_pos _).le
      ((div_le_one v.pos).mpr (hk.trans hl))).trans (Real.exp_le_exp.mpr ?_))
    linarith only [mul_le_mul_of_nonneg_right hu v.pos.le,ht,hN]
  obtain ⟨hb,hg,h₁,h₂⟩ := reading_bounds hw hu he hn hl ht hx
  obtain ⟨_,_,h₃,h₄⟩ := reading_bounds hw hu he hn hl ht hz
  obtain ⟨hv,hm⟩ := h b x z hx hz he' hb hg
  exact (normalized_lip hN h₁ h₃ h₂ h₄ hm hv).trans (hp _ hc)

end Gauge
end Critical.Shield.Method.Vary
