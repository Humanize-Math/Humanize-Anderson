import Critical.TangentThirdDebit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicComponentsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicComponentsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Outer.Residual.ThirdLocal
variable (p h)

def directPair (v : Input) (i j : I) (z : ℕ → Ω) :=
  -(responsePair (c₀) (kineticJet v.2.1) i j z +
    Outer.Residual.variation (c₀) ((v.2.1.1:ℂ) • 1 + h.roughJet v z) z (e i) (e j))

def pastPair (v : Input) (i j : I) (z : ℕ → Ω) :=
  Outer.Residual.variation (c₀) (h.earlierJet k₀ v z) z (e i) (e j)

theorem split_channel (σ : ℝ) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (X : Bloc)
    (hv : forward σ w.2.1.2.1 X = v) (i j : I) :
    (p.channels h σ).change i j X =ᵐ[ν₀]
      (E₀).indicator (p.directPair h v i j) - (E₀).indicator (p.pastPair h v i j) := by
  filter_upwards [(ae_restrict_iff' (h.safe_meas p.bound)).mp
    (p.tangentMap_eq h hw v)] with z hz
  rw [p.change_apply,Pi.sub_apply]
  by_cases he : z ∈ E₀
  · rw [indicator_of_mem he,indicator_of_mem he,indicator_of_mem he,forwardMap,
      LinearMap.comp_apply,hv,hz he,adjust,channel_apply]
    change ((c₀).base^2/(shortAt (c₀) i*shortAt (c₀) j)) • ⟪e i,sandwich (c₀) z v.2.1 (h.jet v s.surface k₀ z) (e j)⟫_ℂ = _
    rw [remove_green,h.split_derivative,← add_assoc,variation_add,directPair,pastPair]
    abel
  rw [indicator_of_not_mem he,indicator_of_not_mem he,indicator_of_not_mem he,sub_zero]

theorem trivial_kinetic (hv : Trajectory.Body.kinetic v.2.1 = 0) (i j : I) (z : ℕ → Ω) :
    responsePair (c₀) (kineticJet v.2.1) i j z = 0 := by
  have he := kineticJet_bound v.2.1 (waveAt (c₀) z j)
  rw [hv,norm_zero,mul_zero,zero_mul] at he
  rw [responsePair,norm_le_zero_iff.mp he,inner_zero_right]

theorem direct_mass (ht : (c₀).S = σ^2) :
    p.directPair h (scalarMove σ) = -responsePair (c₀) (unitJet (c₀)) := by
  funext i j z
  have hr : h.roughJet (scalarMove σ) z = 0 := by
    simp [Room.roughJet,Room.rawJet,scalarMove]
  rw [directPair,trivial_kinetic p h (v:=scalarMove σ) rfl,zero_add,hr,add_zero,
    Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,responsePair,shifted_state,
    Outer.Residual.variation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    unitJet,LinearMap.smul_apply,Submodule.subtype_apply,shifted_state,ht]
  simp [scalarMove]

theorem direct_matrix (u : MatrixData) :
    p.directPair h (kineticMove u) = -responsePair (c₀) (kineticJet (0,0,u)) := by
  funext i j z
  have hr : h.roughJet (kineticMove u) z = 0 := by
    simp [Room.roughJet,Room.rawJet,kineticMove]
  rw [directPair,hr,add_zero,Outer.Residual.variation]
  simp [kineticMove]

theorem fresh_mode (ψ : UnitTorusMollifier) (i j : I) (z : ℕ → Ω) :
    Outer.Residual.variation (c₀) (h.fresh ψ z) z (e i) (e j) =
      note (switched (c₀) ψ (Seed.copy W 0) h.data.i h.data.g) i j z :=
  (switched_apply (y:=c₀) (i:=h.data.i) (W:=Seed.copy W 0) (ψ:=ψ)
    (u:=e i) (v:=e j) z h.data.g).symm

theorem direct_noise :
    p.directPair h (noiseMove w) = note (switched (c₀) φ (Seed.copy W 0) h.data.i h.data.g) := by
  funext i j z
  have hr : h.roughJet (noiseMove w) z = -h.fresh φ z := by
    rw [← h.rough_eq]
    simp [Room.roughJet,Room.rawJet,noiseMove,Room.roughAt,Room.raw]
  rw [directPair,trivial_kinetic p h (v:=noiseMove w) rfl,zero_add,hr,← fresh_mode p h]
  simp [noiseMove,Outer.Residual.variation]

theorem direct_length (d : JetSplit φ) (he : Real.exp (-(A+2)) < h.data.i.ε) (i j : I) :
    p.directPair h lengthMove i j =ᵐ[ν₀]
      note (switchedLength (c₀) (Seed.copy W 0) h.data.i d h.data.g) i j := by
  filter_upwards [h.derivative_eq d he] with z hz
  rw [directPair,trivial_kinetic p h (v:=lengthMove) rfl,zero_add,hz,
    switchedLength,note_mix,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    ← fresh_mode p h,← fresh_mode p h]
  simp only [lengthMove,Prod.fst_zero,Complex.ofReal_zero,zero_smul,zero_add,
    Outer.Residual.variation,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_neg_right,neg_neg,inner_sub_right,
    ← Complex.coe_smul,inner_smul_right,smul_eq_mul]
end Shot
end Gauge
end Critical.Shield.Method.Vary
