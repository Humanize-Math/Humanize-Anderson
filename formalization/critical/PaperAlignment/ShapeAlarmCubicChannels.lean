import PaperAlignment.ShapeChordFlat
import PaperAlignment.ShapeChordChannels
import PaperAlignment.ShapeAlarmCubicAngular
import PaperAlignment.ShapeAlarmCubicLeading
import Critical.TangentThirdDebited

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicChannels : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Cubic (System)
open scoped ComplexConjugate
open Outer Outer.Start Outer.Modulation Outer.Residual Outer.Residual.ThirdLocal
open Tangent.Cubic (triple_swap triple_tail FiniteSlot Price)
open TwoLoop.Physical
open Gauge.Shot (adjust shortAt sandwich remove_green channel_apply)
local notation "ν₁" => Seed.product P
variable {σ t C : ℝ}

theorem shape_readings_eq (σ : ℝ) (X : Bloc) :
    (channels p h σ).readings (ν₀) X =
      assembled (ν₁) (c₀).field (fun i j => (channels p h σ).change i j X) := by
  ext1 k
  simp only [System.readings,Tangent.Cubic.third,Tangent.Cubic.d3,System.channels,assembled]
  rw [triple_swap (ν₀) ((channels p h σ).change 0 k X),
    triple_swap (ν₀) ((channels p h σ).change k 0 X),
    triple_tail (ν₀) _ ((channels p h σ).change k 0 X)]
  rfl

include hw in
theorem flat_readings (σ : ℝ) (X : Bloc) (hX : X.1 = 0) :
    (channels p h σ).readings (ν₀) X = (p.channels h σ).readings (ν₀) X := by
  have he (i j : I) : (channels p h σ).change i j X =ᵐ[ν₀] (p.channels h σ).change i j X := by
    filter_upwards [(ae_restrict_iff' (h.safe_meas p.bound)).mp (flat_map p h hw σ X hX)] with z hz
    rw [change_apply,p.change_apply]
    by_cases h₁ : z ∈ E₀
    · rw [indicator_of_mem h₁,indicator_of_mem (show z ∈ h.safe ((F.pinned r₀).grid.firstFace y) from h₁),hz h₁]
    rw [indicator_of_not_mem h₁,indicator_of_not_mem (show z ∉ h.safe ((F.pinned r₀).grid.firstFace y) from h₁)]
  rw [shape_readings_eq,p.readings_eq]
  funext k
  rw [assembled,assembled,triple_congr (he 0 0),triple_congr (he 0 k),triple_congr (he k 0)]

def angularPast (i j : I) (z : ℕ → Ω) :=
  Outer.Residual.variation (c₀) (angularExcess h (k₀) z) z (e i) (e j)

def angularBare :=
  note (angularSwitch (c₀) φ ψ (Seed.copy W 0) h.data.i h.data.g)

theorem angular_bare (i j : I) (z : ℕ → Ω) :
    angularBare p h i j z =
      Outer.Residual.variation (c₀) (h.fresh ψ z - h.fresh φ z) z (e i) (e j) := by
  have hh : angularBare p h i j z =
      note (switched (c₀) ψ (Seed.copy W 0) h.data.i h.data.g) i j z -
      note (switched (c₀) φ (Seed.copy W 0) h.data.i h.data.g) i j z := by
    simp only [angularBare,angularSwitch,note,Pi.sub_apply,ContinuousLinearMap.sub_apply,
      inner_sub_right]
  rw [hh,← p.fresh_mode h,← p.fresh_mode h]
  simp only [Outer.Residual.variation,ContinuousLinearMap.sub_apply,inner_sub_right]

theorem angular_split_channel (σ : ℝ) (i j : I) :
    (channels p h σ).change i j (1,0,0,0) =
      (E₀).indicator (angularBare p h i j) - (E₀).indicator (angularPast p h i j) := by
  funext z
  rw [change_apply,Pi.sub_apply]
  by_cases he : z ∈ E₀
  · rw [indicator_of_mem he,indicator_of_mem he,indicator_of_mem he,Shot.adjust,channel_apply]
    have hv : directionAt σ w.2.1.2.1 (1,0,0,0) = 0 := by simp [directionAt]
    change ((c₀).base^2/(shortAt (c₀) i*shortAt (c₀) j)) • ⟪e i,
      jointResponse p h σ z (1,0,0,0) (e j)⟫_ℂ = _
    have hj : h.shapeJet φ ψ 0 1 z = -(h.fresh ψ z - h.fresh φ z) := by
      have ha : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
      simp only [Room.shapeJet,Prod.fst_zero,Prod.snd_zero,zero_smul,sub_zero,map_zero,one_smul,
        zero_sub,Room.fresh,shapeSource,ha]
    simp only [jointResponse,hv,remove_green,p.trivial_kinetic h (v:=0) rfl,zero_add]
    rw [angular_bare,angularPast,angularExcess]
    simp only [hj,Outer.Residual.variation,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
      inner_sub_right,inner_neg_right]
    abel
  rw [indicator_of_not_mem he,indicator_of_not_mem he,indicator_of_not_mem he,sub_zero]

end ShapeGauges
end Critical.Shield.Method.Vary
end
