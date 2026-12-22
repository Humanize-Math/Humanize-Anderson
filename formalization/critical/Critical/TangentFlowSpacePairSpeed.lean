import Critical.TangentFlowSpacePairPatch
import Critical.AnnulusPropagate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairSpeedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open scoped ContinuousMap
open Outer.Block Outer.Start Metric
local notation "ν₁" => Seed.product P

namespace Room

variable (h : s.Room w)
local notation "r" => Real.sqrt (s.grid.t (j+1))


variable (U V : (ℕ → Ω) → Op) (c : ℝ)

def pulse (j : ℕ) (v : Input) (z : ℕ → Ω) :=
  h.maskRate j z v (h.correctedJet U c j v z)

def AlignedJets (j : ℕ) (v : Input) : Prop :=
  ∀ᵐ z ∂ν₀, z ∈ h.safe (j+1) →
    h.correctedJet V c (j+1) v z - h.correctedJet U c j v z =
      s.update j (h.pulse U c j v z)

open Tangent.Cylindrical Channel

theorem RawMotion.aligned [StandardBorelSpace Ω] [Nonempty Ω]
    {Γ ι : Type} [MeasurableSpace Γ] {h : s.Room w} {n : ℕ} (p : h.RawMotion n Γ ι)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k) (ha : 1 ≤ A)
    (hl : p.off (j+1)) (v : Input) :
    h.AlignedJets (p.response j) (p.response (j+1)) c j v := by
  filter_upwards [p.silent ha hl,h.joint_step (coord (n+1)) hj,h.physical_integrable hw v,
    h.jump_mark hw hj v,(ae_restrict_iff' (h.safe_meas hj.le)).mp (h.tangentJet_eq hw hj.le v)]
    with z he hu hf hm h₀
  intro hz
  have hh := h.safe_good hz
  obtain ⟨hu₁,hu₂⟩ := hu ((-c) • p.perturb.average (p.offset : Measure Γ) z)
    (by rw [map_smul,he,smul_zero]) (hh.2 j (Nat.lt_succ_self _))
  have hv := hf j hj hh
  have hs := hm hz
  have h₁ := h₀ (Shot.later_safe h (Nat.le_succ j) hz)
  rw [map_smul,map_smul] at hu₁
  rw [map_smul] at hu₂
  unfold pulse correctedJet RawMotion.response jointResponse
  have hr (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  simp only [hr,sub_eq_add_neg,← neg_smul,h₁]
  rw [eq_add_of_sub_eq (h.maskRate_add hj z v _ _ hv hu₂)]
  rw [h₁] at hs
  rw [map_add,hu₁,← hs]
  abel

def pulseSpeed (j : ℕ) (v : Input) (E : Set (ℕ → Ω)) (C : ℝ) : Prop :=
  ∀ x : UnitTorus, ∃ d : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ d z) ∧ Major (ν₁) E 2 d C ∧
    ∀ z, ∀ y ∈ testing (2*Real.sqrt (s.grid.t (j+1))) x, |h.pulse U c j v z y| ≤ d z

theorem mark_pulse (hj : j < s.grid.k) (ha : h.Activation (j+1) τ)
    (hp : 0 ≤ τ) (hr : 0 ≤ ρ) (hr' : 9^4*τ ≤ ρ^2)
    (hs : h.pulseSpeed U c j v E C) :
    LocalMark (ν₁) E (r) ρ (Shot.priceAt s j*C)
      (fun z => s.update j (h.pulse U c j v z)) := by
  refine ⟨?_,fun x => ?_⟩
  · obtain ⟨_,_,hd,_⟩ := hs 0
    exact mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) hd.1
  obtain ⟨d,hd,hm,hq⟩ := hs x
  let Q : (ℕ → Ω) → C(UnitTorus,ℝ) := fun z =>
    ⟨fun y => max (-d z) (min (d z) (h.pulse U c j v z y)),
      continuous_const.max (continuous_const.min (h.pulse U c j v z).continuous)⟩
  have he (z y) (hy : h.mask j z y = 0) : Q z y = 0 := by
    change max _ (min _ (h.maskRate j z v _ y)) = 0
    rw [h.inactive_rate j z v _ y hy,min_eq_right (hd z),max_eq_right (neg_nonpos.mpr (hd z))]
  have hh : Major (ν₁) E 2 (fun z => ‖Q z‖) C := by
    refine hm.mono le_rfl (.of_forall fun z => (ContinuousMap.norm_le _ (hd z)).mpr fun y => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hd z]) (min_le_left _ _)⟩
  refine ⟨_,h.mark_jump hj ha hp hr hr' Q he hh,?_⟩
  intro z f hf
  have ht : s.update j (h.pulse U c j v z-Q z) f = 0 := by
    refine (insert_support s j _ hf).2 ?_
    intro y hy
    rw [two_mul] at hq
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hq z y hy)
    change h.pulse U c j v z y - max _ (min _ (h.pulse U c j v z y)) = 0
    rw [min_eq_right h₂,max_eq_right h₁,sub_self]
  rwa [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at ht
end Room
end Gauge
end Critical.Shield.Method.Vary
