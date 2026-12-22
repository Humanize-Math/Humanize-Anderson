import Critical.SpatialRestartFourthPhysical
import Critical.SpatialRestartFourthJoint
import Critical.TangentQuarticTarget

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialQuarticUnionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialQuarticUnionProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic
variable {σ D : ℝ}

def bump (ζ₀ : Depth) : Depth := ⟨ζ₀.val+1,le_add_of_nonneg_left (depth_pos _).le⟩

theorem three_cost (ζ₀ : Depth) (hm : 2 ≤ M) :
    Real.exp (-8*((bump ζ₀).val*M)) +
     (Real.exp (-9*(ζ₀.val*M)) + Real.exp (-8*((bump ζ₀).val*M))) ≤
      Real.exp (-8*(ζ₀.val*M)) := by
  let c := -8*(ζ₀.val*M)-M
  have hp : 0 ≤ M := by linarith
  have h₁ : Real.exp (-8*((bump ζ₀).val*M)) ≤ Real.exp c := by
    apply Real.exp_le_exp.mpr
    dsimp only [bump,c]
    linarith
  have h₂ : Real.exp (-9*(ζ₀.val*M)) ≤ Real.exp c := by
    apply Real.exp_le_exp.mpr
    unfold c
    linarith only [mul_le_mul_of_nonneg_right ζ₀.property hp]
  have h₃ : 3 ≤ Real.exp M := le_trans (by linarith : 3 ≤ M+1) (Real.add_one_le_exp _)
  have he : Real.exp M * Real.exp c = Real.exp (-8*(ζ₀.val*M)) := by
    rw [←Real.exp_add]
    unfold c
    congr 1
    ring
  linarith only [h₁,h₂,he,mul_le_mul_of_nonneg_right h₃ (Real.exp_pos c).le]

theorem SoftJoint.power (h : SoftJoint ζ₀ W₀ φ m L B J K) :
    SoftPower ζ₀ W₀ φ m L B J K := by
  intro C ε hC hε
  filter_upwards [h hC hε zero_lt_one] with M hm
  intro a j t hM ha hf hp hn
  obtain ⟨E,hE,hp',he⟩ := hm hM ha hf hp hn
  exact ⟨E,hE,hp',fun z hz _ hG R hr f hu hf hsize => (he z hz hG R hr f hu hf hsize).1⟩

end Critical.Shield.Spatial.Deep
