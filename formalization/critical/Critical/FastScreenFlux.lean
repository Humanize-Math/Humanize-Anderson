import Critical.FastMetricJet
import Critical.FastPulseTransport
import Critical.FastEnvelope

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastmetricjetFastPulseTransportSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

local instance fastScreenFluxOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {L : Coordinates.Kinetic} {σ H : ℝ} {P : Ω → Op}

def changeScreen (d : Modes.Sample Ω) (s t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (z : Ω) :=
  transport (reaction d t a z) (screen t a-screen s a) (P z)

def motion (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (z : Ω) :=
  movingPulse (reaction d t a z) (screenJet t a L) (P z) σ

def observed (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (z : Ω) :=
  differential (torusOperatorMode 1 0) (refSum t a 0) (motion d t a L P σ z)

def heatFlow (d : Modes.Sample Ω) (s t : ℝ) (a : Coordinates.Kinetic) (z : Ω) :=
  flux (torusOperatorMode 1 0) (refSum s a 0) (refSum t a 0) (screen t a-screen s a)
    (reaction d s a z) (reaction d t a z)

def heatMark (d : Modes.Sample Ω) (s t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (z : Ω) :=
  fluxMark (torusOperatorMode 1 0) (refSum s a 0) (refSum t a 0) (screen t a-screen s a)
    (screenJet t a L-screenJet s a L) (reaction d s a z) (reaction d t a z)
    (motion d s a L P σ z) (motion d t a L (changeScreen d s t a P) σ z)

def jetEnergy (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic) (z : Ω) :=
  quadratic (screenJet t a L) (vector d t a 0 z) (vector d t a 0 z)

theorem symm_diff {R S : Op} (hR : Symmetric R) (hS : Symmetric S) :
    Symmetric (R-S) := by
  intro u v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,
    inner_sub_right,hR,hS]

namespace Secure
variable (h : Secure d s a H) (g : Secure d t a M)
include h in
theorem observed_eq (L : Coordinates.Kinetic) (P : Ω → Op) (σ : ℝ) (z : Ω) :
    observed d s a L P σ z = σ⁻¹*tangentEntry d s a P a 0 z - jetEnergy d s a L z := by
  rw [observed,motion,tangentEntry,moved_self]
  exact measured_moving (h.symmetric z) (jet_symm h.positive h.small L)
    (jet_const h.positive h.small L) ((torusOperatorMode_orthonormal 1).norm_eq_one _) _ _ _

include h g

theorem reversed (z : Ω) :
    reaction d s a z-reaction d t a z =
      reaction d t a z*(screen t a-screen s a)*reaction d s a z := by
  have he := resolvent_sub (g.solve z).1 (h.solve z).1
  rw [← neg_sub (screen t a),mul_neg,neg_mul] at he
  rw [← neg_sub (reaction d t a z),he,neg_neg]

theorem difference_mode (k : I) :
    (screen t a-screen s a) (torusOperatorMode 1 k) =
        ((refSum t a k - refSum s a k : ℝ):ℂ) • torusOperatorMode 1 k := by
  rw [ContinuousLinearMap.sub_apply,screen,screen,harmonics_mode (shift_sum g.positive h.small),
    harmonics_mode (shift_sum h.positive h.small),refSum,refSum,add_sub_add_left_eq_sub,
    Complex.ofReal_sub,sub_smul]

theorem increment (z : Ω) :
    ordinary d t a 0 z = ordinary d s a 0 z + heatFlow d s t a z :=
  diagonal_add (g.symmetric z)
    (symm_diff (screen_symmetric g.positive g.small) (screen_symmetric h.positive h.small))
    (h.difference_mode g _) ((torusOperatorMode_orthonormal 1).norm_eq_one _) (h.reversed g z)

theorem marked_increment (L : Coordinates.Kinetic) (hp : Mark P) (σ : ℝ) (z : Ω) :
    observed d t a L (changeScreen d s t a P) σ z =
      observed d s a L P σ z + heatMark d s t a L P σ z := by
  have hs := symm_diff (screen_symmetric g.positive g.small) (screen_symmetric h.positive h.small)
  have hc := transport_symm (g.symmetric z) hs (hp.symmetric z)
  have hd := pulse_symm (g.symmetric z) (jet_symm g.positive g.small L) hc σ
  have he := symm_diff (jet_symm g.positive g.small L) (jet_symm h.positive h.small L)
  have hu : (screenJet t a L - screenJet s a L) (torusOperatorMode 1 0) = 0 := by
    rw [ContinuousLinearMap.sub_apply,jet_const g.positive g.small,jet_const h.positive h.small,
      sub_zero]
  exact differential_add (g.symmetric z) hd hs he (h.difference_mode g _) hu
    ((torusOperatorMode_orthonormal 1).norm_eq_one _)
    (moving_change (h.reversed g z) (resolvent_sub (h.solve z).1 (g.solve z).1) _ _ _ _)

end Secure
end Critical.LinearFlow.Meter

