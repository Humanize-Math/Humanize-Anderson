import Critical.AnnulusFreeGradientTwinLayer
import Critical.AnnulusFreeGradientSeedVector
import Critical.AnnulusFreeGradientShiftedEnergy
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientTwinFormsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H : ℝ} {y : UnitTorus} {h}

structure BothTests (u v : V) (x : UnitTorus) (κ r Z H c : ℝ) : Prop where
  left : ScaledEighth u x κ r (Z*r^4)
  right : ScaledEighth v x κ r (Z*r^4)
  near : c^8*‖u-v‖ ≤ H*r^2

def seedPairUnit (hk : 0 < κ) (H Z : ℝ) :=
  2*twinUnit hk H (twinMass κ Z) + seedUnit hk Z

theorem seedPairUnit_nonneg (hk : 0 < κ) (H : ℝ) (hz : 0 ≤ Z) :
    0 ≤ seedPairUnit hk H Z := by
  unfold seedPairUnit twinUnit seedUnit
  positivity

theorem BothTests.seed (hv : BothTests u v y κ (r₁) Z H c)
    (hj : j < s.grid.k) (hk : 0 < κ) (hz : 0 ≤ Z) (hc : 1 ≤ c)
    (hy : dist y x ≤ r₁) (Q : C(UnitTorus,ℝ)) :
    let U := (Real.exp κ * weightedEnergy κ (r₁) x Q) * seedPairUnit hk H Z
    c*(‖⟪perturbing Q u,u⟫_ℂ - ⟪perturbing Q v,v⟫_ℂ‖/τ) ≤ U ∧
      ‖⟪perturbing Q v,v⟫_ℂ‖/τ ≤ U := by
  intro U
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hQ := Spatial.Fourth.bill_nn κ (r₁) y Q
  have hs := shifted_energy hk.le he hy Q
  have hu : weightedEnergy κ (r₁) y Q * seedPairUnit hk H Z ≤ U :=
    mul_le_mul_of_nonneg_right hs (seedPairUnit_nonneg hk H hz)
  have hd : c^4*‖u-v‖ ≤ H*(r₁)^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 4 ≤ 8))
      (norm_nonneg _)).trans hv.near
  constructor
  · have hh := hv.left.twin_seed hk he hc hv.right hd Q
    rw [Real.sq_sqrt ht.le] at hh
    rw [← mul_div_assoc,div_le_iff₀ ht]
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by unfold seedUnit; positivity : 0 ≤ seedUnit hk Z)) hQ).trans hu) ht.le)
  · have hh := hv.right.heat (s:=s) (k:=j+1) hj he (by linarith only [he]) hk
    have hw := weighted_insertion hk.le he hh.1 hh.1 Q
    rw [dist_self,zero_div,mul_zero,Real.exp_zero,mul_one,seed_weight hk he hz,
      Real.sq_sqrt ht.le,← mul_assoc] at hw
    rw [div_le_iff₀ ht]
    refine hw.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hu) ht.le)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (by unfold twinUnit; positivity : 0 ≤ 2*twinUnit hk H (twinMass κ Z))) hQ

theorem BothTests.layer (hv : BothTests u v y κ (r₁) Z H c)
    (hi : i < j) (hj : j < s.grid.k) (hk : 0 < κ) (hr : r₁ ≤ 1/2)
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hz : 0 ≤ Z) (hc : 1 ≤ c)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) (j+1) (b+2) C)
    (hy : dist y x ≤ r₁) (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z y = 0 → Q y = 0) :
    let U := priceAt s i * (Real.exp κ * weightedEnergy κ (r₁) x Q) *
      (layerUnit hk C H Z * Real.sqrt (scaleFraction s i j + 1/b))
    c*(‖⟪s.update i Q u,u⟫_ℂ - ⟪s.update i Q v,v⟫_ℂ‖/τ) ≤ U ∧
      ‖⟪s.update i Q v,v⟫_ℂ‖/τ ≤ U := by
  intro U
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hf : 0 ≤ scaleFraction s i j := div_nonneg (Real.sqrt_nonneg _) he.le
  have hs := mul_le_mul_of_nonneg_left (shifted_energy hk.le he hy Q) hp
  have hm := layerUnit_nonneg hk C H hz
  have hu := mul_le_mul_of_nonneg_right hs (mul_nonneg hm
    (Real.sqrt_nonneg (scaleFraction s i j + 1/b)))
  constructor
  · have hd := hv.near
    rw [Real.sq_sqrt ht.le] at hd
    exact (twin_layer hi hj hk hr hb hC hz hc ha Q hQ hv.left hv.right hd).trans hu
  · have hw := heated_insert hi hk hr hb hC hz ha ha Q (fun y hy _ => hQ y hy) hv.right hj
    refine hw.trans (le_trans ?_ hu)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (Spatial.Fourth.bill_nn _ _ _ _))
    let f := scaleFraction s i j + 1/b
    have h₀ : 0 ≤ f := by unfold f;positivity
    have h₁ : f ≤ 2 := by
      have ha' : scaleFraction s i j ≤ 1 := (div_le_one he).mpr
        (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj))
      have hb' := (div_le_one (zero_lt_one.trans_le hb)).mpr hb
      unfold f
      linarith only [ha',hb']
    have h₂ : f ≤ 2*Real.sqrt f := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt h₀]
      nlinarith only [h₀,mul_le_mul_of_nonneg_right h₁ h₀]
    refine (mul_le_mul_of_nonneg_left h₂ (probeUnit_nonneg hk hz C)).trans ?_
    rw [← mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by norm_num)) (Real.sqrt_nonneg _)

end Gauge.Room
end Critical.Shield.Method.Vary
