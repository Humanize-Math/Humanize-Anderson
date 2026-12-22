import Critical.AnnulusFreeGradientTwinHeated

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinUpdateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Fourth Shot Spatial.Gate
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

variable {v : V}


variable {c : ℝ}




variable {j : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "r₁" => Real.sqrt (τ)
local notation "σ₀" => s.grid.t (i+1)

theorem ScaledEighth.twin_update (hj : j < s.grid.k) (hi : i < j)
    (hk : 0 < κ) (hc : 1 ≤ c)
    (hu : ScaledEighth u x κ (r₁) (Z*(r₁)^4)) (hv : ScaledEighth v x κ (r₁) (Z*(r₁)^4))
    (hd : c^4*‖u-v‖ ≤ C*τ) (Q : C(UnitTorus,ℝ)) :
    c*(‖⟪s.update i Q u,u⟫_ℂ - ⟪s.update i Q v,v⟫_ℂ‖/τ) ≤
      priceAt s i * weightedEnergy κ (r₁) x Q * (2*twinUnit hk C (twinMass κ Z)) := by
  let T := gradientHeat s i
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  have ht := s.grid.pos (j+1)
  have hr := Real.sqrt_pos.mpr ht
  have he := Real.sq_sqrt ht.le
  have hs : Real.sqrt (σ₀) ≤ 2*(r₁) := by
    refine (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj)).trans ?_
    linarith only [hr]
  have hh := hu.twin_heat hk hr hc hv (C:=C) (by rw [he];exact hd)
    (s.grid.pos (i+1)) s.rolling_good.2.1.1 hs Q
  rw [he] at hh
  change c*(‖⟪((priceAt s i:ℝ):ℂ) • T.adjoint (perturbing Q (T u)),u⟫_ℂ -
    ⟪((priceAt s i:ℝ):ℂ) • T.adjoint (perturbing Q (T v)),v⟫_ℂ‖/τ) ≤ _
  rw [inner_smul_left,inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,← mul_sub,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg hp,← mul_div_assoc,div_le_iff₀ ht,
    mul_left_comm c,mul_assoc (priceAt s i) _ (2*twinUnit hk C (twinMass κ Z)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hp

theorem twin_balance {p e H J L f : ℝ} (hf : 0 ≤ f)
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (h : e^2*L ≤ p*(2*H)) (h' : L ≤ p*(2*J*f)) :
    e*L ≤ p*(2*(H+J)*Real.sqrt f) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hn := mul_le_mul h h' hL (by positivity)
  calc
    _ = e^2*L*L := by ring
    _ ≤ _ := hn
    _ = (p^2*4*f)*(H*J) := by ring
    _ ≤ (p^2*4*f)*(H+J)^2 := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg H,sq_nonneg J,mul_nonneg hH hJ]) (by positivity)
    _ = _ := by rw [mul_pow p,mul_pow _ (Real.sqrt f),Real.sq_sqrt hf];ring

end Gauge.Room
end Critical.Shield.Method.Vary
