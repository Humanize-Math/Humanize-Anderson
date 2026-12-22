import Critical.AnnulusFreeGradientVector
import Critical.AnnulusFreeGradientTwinUpdate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H : ℝ} {h}

def layerUnit (hk : 0 < κ) (C H Z : ℝ) :=
  2*(twinUnit hk H (twinMass κ Z)+probeUnit hk C Z)

theorem layerUnit_nonneg (hk : 0 < κ) (C H : ℝ) (hz : 0 ≤ Z) :
    0 ≤ layerUnit hk C H Z := by
  have := probeUnit_nonneg hk hz C
  unfold layerUnit twinUnit
  positivity

/-- Intersect the localized difference estimate with the individual
active-volume estimates. The square root of the radius ratio is summable. -/
theorem twin_layer (hi : i < j) (hj : j < s.grid.k) (hk : 0 < κ)
    (hr : r₁ ≤ 1/2) (hb : 1 ≤ b) (hC : 0 ≤ C) (hz : 0 ≤ Z) (hc : 1 ≤ c)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) (j+1) (b+2) C)
    (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z y = 0 → Q y = 0)
    (hu : ScaledEighth u x κ (r₁) (Z*(r₁)^4)) (hv : ScaledEighth v x κ (r₁) (Z*(r₁)^4))
    (hd : c^8*‖u-v‖ ≤ H*τ) :
    c*(‖⟪s.update i Q u,u⟫_ℂ - ⟪s.update i Q v,v⟫_ℂ‖/τ) ≤
      priceAt s i * weightedEnergy κ (r₁) x Q *
        (layerUnit hk C H Z * Real.sqrt (scaleFraction s i j + 1/b)) := by
  have ht := s.grid.pos (j+1)
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hf : 0 ≤ scaleFraction s i j := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hw := Spatial.Fourth.bill_nn κ (r₁) x Q
  have h₁ := hu.twin_update hj hi hk (one_le_pow₀ (n:=2) hc) hv
    (C:=H) (by rw [← pow_mul];exact hd) Q
  have h₂ := heated_insert hi hk hr hb hC hz ha ha Q (fun y hy _ => hQ y hy) hu hj
  have h₃ := heated_insert hi hk hr hb hC hz ha ha Q (fun y hy _ => hQ y hy) hv hj
  exact twin_balance (by positivity) (by positivity) (Real.sqrt_nonneg _)
    (probeUnit_nonneg hk hz C) (by positivity) h₁ (by
      refine (div_le_div_of_nonneg_right (norm_sub_le _ _) ht.le).trans ?_
      rw [add_div]
      exact (add_le_add h₂ h₃).trans_eq (by ring))

end Gauge.Room
end Critical.Shield.Method.Vary
