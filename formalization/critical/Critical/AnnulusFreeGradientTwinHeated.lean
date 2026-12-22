import Critical.AnnulusFreeGradientTwinInsert

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinHeatedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}


variable {c : ℝ}



def twinMass (κ Z : ℝ) := Real.exp (3*(2*κ))^8 * Z^4

theorem twinMass_nn (κ Z : ℝ) : 0 ≤ twinMass κ Z := by unfold twinMass; positivity

theorem ScaledEighth.twin_seed (hk : 0 < κ) (hr : 0 < r) (hc : 1 ≤ c)
    (hu : ScaledEighth u x κ r (Z*r^4)) (hv : ScaledEighth v x κ r (Z*r^4))
    (hd : c^4*‖u-v‖ ≤ C*r^2) (Q : C(UnitTorus,ℝ)) :
    c*‖⟪perturbing Q u,u⟫_ℂ - ⟪perturbing Q v,v⟫_ℂ‖ ≤
      weightedEnergy κ r x Q * (2*twinUnit hk C (twinMass κ Z))*r^2 := by
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  have he : (Z*r^4/r^3)^4 ≤ twinMass κ Z*r^4 := by
    rw [show Z*r^4/r^3 = Z*r by field_simp; ring,mul_pow,twinMass,mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)))
  exact twin_insertion hk hr hc (twinMass_nn _ _) h₁ h₃ (h₂.trans he) (h₄.trans he) hd Q

theorem ScaledEighth.twin_heat (hk : 0 < κ) (hr : 0 < r) (hc : 1 ≤ c)
    (hu : ScaledEighth u x κ r (Z*r^4)) (hv : ScaledEighth v x κ r (Z*r^4))
    (hd : c^4*‖u-v‖ ≤ C*r^2) {n : ℝ} (ht : 0 < t) (hn : 0 < n)
    (hs : Real.sqrt t ≤ 2*r) (Q : C(UnitTorus,ℝ)) :
    let T := Sync.heat ht hn
    c*‖⟪perturbing Q (T u),T u⟫_ℂ - ⟪perturbing Q (T v),T v⟫_ℂ‖ ≤
      weightedEnergy κ r x Q * (2*twinUnit hk C (twinMass κ Z))*r^2 := by
  intro T
  have hh := Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
    (show 0 < Real.sqrt t/20 by positivity) (χ_measurable t) (χ_range t) (χ_inner ht)
  have he : c^4*‖T u - T v‖ ≤ C*r^2 := by
    rw [← map_sub]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
    exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hh.contract)
  obtain ⟨hu₁,hu₂⟩ := hu
  obtain ⟨hv₁,hv₂⟩ := hv
  obtain ⟨h₁,h₂⟩ := weighted_heat_eighth ht hn (by positivity : 0 ≤ 2*κ) hr hs x u hu₁ hu₂
  obtain ⟨h₃,h₄⟩ := weighted_heat_eighth ht hn (by positivity : 0 ≤ 2*κ) hr hs x v hv₁ hv₂
  have he' : Real.exp (3*(2*κ))^8*(Z*r^4/r^3)^4 = twinMass κ Z*r^4 := by
    rw [show Z*r^4/r^3 = Z*r by field_simp; ring,mul_pow,twinMass,mul_assoc]
  exact twin_insertion hk hr hc (twinMass_nn _ _) h₁ h₃ (h₂.trans_eq he') (h₄.trans_eq he') he Q

end Gauge.Room
end Critical.Shield.Method.Vary
