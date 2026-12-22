import Critical.TangentThirdSources

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thirdSafetyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Paths Shot Outer.Residual.Touch

open Outer.Start Outer.Residual.ThirdLocal
open Shield.Alarm.OffBall.Collar


open Shield.RollingNoise.Six

theorem rough_directions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    w ∈ Plate β J A → Fit N A θ → RoughAt h lengthMove ∧ RoughAt h (noiseMove w) := by
  obtain ⟨U,hU,h₀⟩ := price_envelope W φ m B J
  obtain ⟨F,hF,h₁⟩ := jet_second W φ φ m B J
  filter_upwards [h₀,h₁,eventually_ge_atTop U,eventually_ge_atTop F,
    eventually_ge_atTop (4:ℝ)] with N hu hf hN hN' h₄
  intro A θ s w h hw p
  have ha := h₄.trans p.low
  have he : Real.exp (-3*A) ≤ h.data.i.ε^2 := by
    rw [show h.data.i.ε = _ from record_scale h.pos w.2.1,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [ha,(Plate.limits hw s.pos.le).2]
  have he' (D : ℝ) (hd : D ≤ N) : D/h.data.i.ε^2 ≤ Real.exp (4*A) := by
    rw [div_le_iff₀ (sq_pos_of_pos h.data.i.positive)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [← Real.exp_add,show 4*A + -3*A=A by ring]
    linarith only [hd,p.low,Real.add_one_le_exp A]
  constructor
  · obtain ⟨Y,-,hy,hp,hm⟩ := hu h hw p
    refine ⟨Y,hp.raise (Real.exp_le_exp.mpr (by linarith only [ha])),hy,?_⟩
    filter_upwards [hm] with z hz
    refine le_trans ?_ (hz.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (he' _ hN) 2) (by norm_num)) le_rfl))
    rw [weightAt,h.length_initial]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  let Y := tailField φ (Seed.copy W 0) h.data.i h.data.g F
  have hh : 2*Real.exp (-900*A) ≤ Real.exp (-100*A) := by
    have hc : 2 ≤ Real.exp (800*A) := by linarith only [ha,Real.add_one_le_exp (800*A)]
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add];congr 1;ring)
  refine ⟨fun z => 2*(Y z)^2,
    ((hf h hw p).mul (by norm_num : (0:ℝ) ≤ 2)).raise hh,fun _ => by positivity,?_⟩
  filter_upwards with z
  have hζ : h.roughJet (noiseMove w) z = -h.fresh φ z := by
    rw [← h.rough_eq]
    simp [Room.roughJet,Room.rawJet,noiseMove,Room.roughAt,Room.raw]
  rw [hζ,norm_neg]
  have hb : ‖h.fresh φ z‖ ≤ Real.exp (4*A)+|Y z| := (h.fresh_bound _ _).trans
    ((tail_norm φ _ hF.le z).trans (add_le_add (he' _ hN') le_rfl))
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  linarith only [sq_nonneg (Real.exp (4*A)-|Y z|),sq_abs (Y z),sq_nonneg (Real.exp (4*A))]


end Room
end Gauge
end Critical.Shield.Method.Vary
