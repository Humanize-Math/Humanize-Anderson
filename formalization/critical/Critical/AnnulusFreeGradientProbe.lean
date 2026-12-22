import Critical.AnnulusFreeGradientVector

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradProbeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Shot.Backheat
local notation "r₀" => Real.sqrt (σ₀)
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

variable {Z b H₀ : ℝ} {hj : j < s.grid.k} {h}

def compressionPrice (s : Gauge W φ m B A) (i : ℕ) (κ F : ℝ) :=
  layerHeat s i * Real.exp (κ * rangeFactor s) * F

theorem Panel.block_vector (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hi : i < j) (hk : 0 < κ)
    (hu : r₁ ≤ 1/2) (hb : 1 ≤ b) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) (j+1) (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) C)
    (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z y = 0 → h.frozenMask i z' y = 0 → Q y = 0)
    (x : UnitTorus) (hv : ∀ l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      κ (r₁) (Z*(r₁)^4)) :
    ‖h.frozenVectorRate j z 0 (s.update i Q) x‖ ≤
      priceAt s i * weightedEnergy κ (r₁) x Q *
        (probeUnit hk C Z * (scaleFraction s i j + 1/b) + compressionPrice s i κ F) := by
  let P := Spatial.Gate.cut x (range₀) (r₀) Q
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hs := Real.sqrt_pos.mpr (s.grid.pos (i+1))
  have he : r₀ ≤ r₁ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj)
  have hc' : (range₀) + 2*(r₀) ≤ rangeFactor s * (r₁) := by
    unfold rangeFactor
    linarith only [he,ht]
  have hm := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  have hf := p.nonneg
  have hh : 0 ≤ layerHeat s i := kernelPrice_nn _
  have hprice : 0 ≤ priceAt s i := hm
  have hw := Spatial.Fourth.bill_nn κ (r₁) x Q
  have hg := probeUnit_nonneg hk hz C
  have hv' : 0 ≤ scaleFraction s i j + 1/b := by unfold scaleFraction; positivity
  have hd : ∀ y, h.frozenMask i z y = 0 → h.frozenMask i z' y = 0 → P y = 0 := by
    intro y hy hy'
    simp [P,Spatial.Gate.cut,hQ y hy hy']
  rw [h.cut_effect (i:=i) hj hp]
  rw [pi_norm_le_iff_of_nonneg (by unfold compressionPrice; positivity)]
  intro l
  obtain ⟨ε,r,c,hf'⟩ := p.test x l
  rw [Real.norm_eq_abs]
  refine (c.compressed (s.update i P)).trans ?_
  rw [mul_add (priceAt s i * _)]
  refine add_le_add ?_ ?_
  · refine (heated_insert hi hk hu hb hc hz ha ha' P hd (hv l) hj).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weighted_cut_le Q) hprice) (mul_nonneg hg hv')
  refine (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)).trans ?_
  have hP : Spatial.Gate.energy P ≤ Real.exp (κ * rangeFactor s) * weightedEnergy κ (r₁) x Q :=
    weighted_cut_restrict Q hs hk.le ht hc'
  have hD := (layer_update_energy s i P).trans
    (mul_le_mul_of_nonneg_left hP (by positivity))
  refine (mul_le_mul_of_nonneg_right hD hf).trans_eq ?_
  unfold compressionPrice
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
