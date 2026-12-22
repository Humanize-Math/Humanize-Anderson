import Critical.SpatialRestartFourthShell

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticMicroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Method Fourth
variable {v : UV} {hG : matrixCube G (1/8)}
local notation "α" => matrixHeat G hG

theorem finite_green (m : Smooth s κ C) (hs : Small s) (hk : 0 ≤ κ) (n : ℕ) :
    Fourth.Cost (green α (s^2) v)
      (8*(n*(6*C))^4*(cost s κ v)^4 +
      8*(16*(6*C*‖v‖)^2*((s^2/4^n)*‖v‖)^2)) := by
  have hp := hs.pos
  have ht := sq_pos_of_pos hp
  have hi := gauge_cost (point_slice (hG:=hG) (v:=v) m n ht le_rfl)
  have he := Fourth.green_fourth hG m (by positivity : 0 < s^2/4^n)
    (div_le_self ht.le (one_le_pow₀ (by norm_num))) (fun x => W_ceiling hs hk x v)
  have hh := hi.add he
  rwa [sub_add_cancel,←mul_assoc] at hh

def microFee (C V D R s : ℝ) (n : ℕ) :=
  8*C^4*V + 8*(8*(n*(6*C))^4*D + 8*(16*(6*C*R)^2*((s^2/4^n)*R)^2))

theorem micro (m : Smooth s κ C) (hs : Small s) (hk : 0 ≤ κ) (n : ℕ)
    (v : UnitTorusDomain) :
    Fourth.Cost (v:UV)
      (microFee C ((cost s κ v.val / s^2)^4) ((cost s κ ((α).D v))^4) ‖(α).D v‖ s n) := by
  have hp := hs.pos
  have ht := sq_pos_of_pos hp
  have h₁ : ∀ᵐ x ∂ν, ‖heat α (s^2) v x‖ ≤ C/s^2*W x s κ v := by
    filter_upwards [value_ae hG ht v] with x hx
    rw [←hx]
    exact m.observe hG ht le_rfl x v
  have hh := (gauge_cost h₁).add (finite_green (hG:=hG) (v:=(α).D v) m hs hk n)
  rw [←Fourth.fundamental α ht v] at hh
  exact hh.mono (by unfold microFee; apply le_of_eq; ring)

end Critical.Shield.Spatial.Quartic
