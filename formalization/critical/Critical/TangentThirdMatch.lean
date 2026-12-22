import Critical.TangentThirdCombine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicMatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicMatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

variable {α ℓ : ℝ}

theorem price_rescale (L : Bloc →ₗ[ℝ] (I → ℂ)) {S C : ℝ}
    (hu : ∀ u : MatrixData, ‖u‖ ≤ 1 → Price S C (L (0,0,0,u))) (u : MatrixData) :
    Price S (C*‖u‖) (L (0,0,0,u)) := by
  let v : MatrixData := ‖u‖⁻¹ • u
  have hh : ‖u‖ • v = u := by
    by_cases hz : u = 0
    · simp [v,hz]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) u
  have hv : ‖v‖ ≤ 1 := by
    by_cases hz : u = 0
    · simp [v,hz]
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : (0,0,0,u) = ‖u‖ • ((0,0,0,v) : Bloc) := by
    simp [Prod.smul_mk,hh]
  rw [he,map_smul]
  exact ((hu v hv).scale ‖u‖).weaken (by rw [abs_of_nonneg (norm_nonneg _),mul_comm])

theorem CubicTerms.initial (r : p.CubicTerms h σ t d₀)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ht : 64 ≤ t)
    (he : Real.exp (-A) ≤ t^(-240:ℤ)) (hd : |d₀.a| + |d₀.b| + 2 ≤ t)
    (hs : Small t w.2.1.2.1 ℓ) (ho : 1 ≤ 2*w.2.1.2.1*t^50)
    (hc : 0 ≤ C) (hC : 2*C+2 ≤ t)
    (ha : |a| ≤ 2*C*(w.2.1.2.1*ℓ^2)^2) (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hα : 21+96*Outer.Start.logCost d₀ ≤ α) (hα' : 20 ≤ α) :
    let γ := w.2.1.2.1
    (p.channels h σ).Initial (ν₀) (c₀).S a b γ
      (α*γ^3*(γ*(t^2)⁻¹)) (α*γ^3) := by
  intro γ
  have hg : 0 < γ := hs.positive
  obtain ⟨L,hL⟩ := (p.channels_good h σ hw).linear
  have hp := r.length
  have hm := r.mass
  have hn := r.noise
  have hk := r.kinetic
  rw [← funext hL] at hp hm hn hk
  have hh : thirdMassCost t A ≤ α*γ^3 := by
    have hu := zpow_le_zpow_right₀ hs.unit (by decide : (-160:ℤ) ≤ -150)
    have h₁ : t^(-150:ℤ) ≤ 8*γ^3 := by
      simpa only [pow_zero,inv_one,mul_one,show (2:ℝ)^3=8 by norm_num] using
        cubic_power hs.unit hg ho 3 0 150 (by decide)
    exact (cubic_mass ht he).trans (hu.trans (h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hα']) (by positivity))))
  have h₃ : Price (c₀).S (20*γ^3) (L (0,0,γ,0)) := by
    have h₀ : (0,0,γ,0) = (2*γ)⁻¹ • ((0,0,2*γ^2,0) : Bloc) := by
      simp [Prod.smul_mk]
      field_simp
      ring
    rw [h₀,map_smul]
    refine (hn.scale _).weaken ?_
    rw [abs_of_pos (by positivity : 0 < (2*γ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (cubic_noise ht hg ho he) (by positivity)).trans_eq ?_
    field_simp
    ring
  constructor
  · rw [← hL]
    have h₀ : (1,a,b,0) = (1,0,0,0) + a • (0,1,0,0) + (b/γ) • ((0,0,γ,0) : Bloc) := by
      simp [Prod.smul_mk,hg.ne']
    rw [h₀,map_add,map_add,map_smul,map_smul]
    exact ((hp.add (hm.scale a)).add (h₃.scale (b/γ))).weaken
      (cubic_match d₀ ht he hd hs ho hc hC ha hb hα)
  · rw [← hL]
    exact hm.weaken hh
  · rw [← hL]
    exact h₃.weaken (mul_le_mul_of_nonneg_right hα' (by positivity))
  · intro u
    rw [← hL]
    exact (price_rescale L hk u).weaken (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
end Shot
end Gauge
end Critical.Shield.Method.Vary
