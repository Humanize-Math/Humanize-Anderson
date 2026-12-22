import Critical.AnnulusFreeGradientProbe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {Z b H₀ : ℝ} {hj : j < s.grid.k} {h}

def gatePrice (m : Method q.setup) (hk : 0 < κ) (C Z : ℝ) :=
  responseGain m*q.setup.M*Real.exp (2*κ)*
    (probeUnit (by positivity : 0 < 2*κ) C Z + 1)

theorem gatePrice_nonneg (m : Method q.setup) (hk : 0 < κ) (C : ℝ) (hz : 0 ≤ Z) :
    0 ≤ gatePrice m hk C Z := by
  have := responseGain_nonneg m
  have := q.setup.nonneg
  have := probeUnit_nonneg (by positivity : 0 < 2*κ) hz C
  unfold gatePrice
  positivity

theorem Panel.block_sensor (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hi : i < j) (hk : 0 < κ)
    (hu : r₁ ≤ 1/2) (hb : 1 ≤ b) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) (j+1) (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) C)
    (hρ : 1/b ≤ ρ) (hr : compressionPrice s i (2*κ) F ≤ ρ)
    (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z y = 0 → h.frozenMask i z' y = 0 → Q y = 0)
    (hv : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      (2*κ) (r₁) (Z*(r₁)^4)) :
    h.LinkEntry z i j Q κ (gatePrice m hk C Z) ρ := by
  intro x _
  have hk' : 0 < 2*κ := by positivity
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hg := probeUnit_nonneg hk' hz C
  have hf : 0 ≤ scaleFraction s i j := div_nonneg (Real.sqrt_nonneg _) ht.le
  have hprice : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hw := Spatial.Fourth.bill_nn (2*κ) (r₁) x Q
  have hl : 0 ≤ ρ := (show 0 ≤ 1/b by positivity).trans hρ
  let W₀ := priceAt s i * (Real.exp (2*κ) * weightedEnergy (2*κ) (r₁) x Q) *
    ((probeUnit hk' C Z + 1) * (scaleFraction s i j + ρ))
  have h₀ : 0 ≤ W₀ := by unfold W₀; positivity
  refine le_trans (h.frozen_local_sensor _ _ _ h₀ x ?_) ?_
  · intro y hy
    refine (p.block_vector hp hi hk' hu hb hc hz ha ha' Q hQ y (hv y)).trans ?_
    have he := shifted_energy hk'.le ht hy Q
    have hu' := mul_le_mul_of_nonneg_left he hprice
    refine le_trans (mul_le_mul_of_nonneg_right hu' ?_) ?_
    · have hF := p.nonneg
      have hh : 0 ≤ layerHeat s i := kernelPrice_nn _
      unfold compressionPrice
      positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hρ) hg)
      (hr.trans (le_add_of_nonneg_left hf))
  unfold W₀ priceAt gatePrice
  exact le_of_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
