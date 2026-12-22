import Critical.TangentFlowSpaceIndexed
import Critical.TangentFlowSpaceBalanced
import Critical.TangentFlowSpaceSamples
import Critical.TangentFlowWarmRoomKernel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpaceShiftedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpaceShiftedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 780000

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

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable (h : s.Room w)


variable (U : (ℕ → Ω) → Op) (c : ℝ)

def translatedTests (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input)
    (g F L : ℝ) : Prop :=
  let p := h.contact hj hy
  let R := fun z => h.tangentJet j z v
  let t := radiusTime y
  ∀ (k : I) (x : UnitTorus),
    Capped (ν₀) 2 (fun z =>
      ⟪waveTest y x,Shot.ordinaryColumn p z k⟫_ℂ) (L*g/t) ∧
    Capped (ν₀) 2 (fun z =>
      ⟪waveTest y x,Shot.adjustedColumn p z (h.safe j) v.2.1 R U c k⟫_ℂ) (L*F/t)

variable {U c} {p : Shot.MotionData s U}

theorem adjusted_read (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (v : Input) (ht : p.Transports (h.contact hj hy).G)
    (k : I) :
    let a := h.contact hj hy
    let R := fun z => h.tangentJet j z v
    AEStronglyMeasurable (fun z => Shot.adjustedColumn a z (h.safe j) v.2.1 R U c k) (ν₀) := by
  intro a R
  let f (T : Op) := (c:ℂ) • (Shot.recoil a T (e k))
  have hf : Continuous f := by unfold f Shot.recoil;fun_prop
  exact (h.measured_vectors hw hj hy v k).2.sub
    (hf.comp_aestronglyMeasurable ht.charge_measurable)

theorem translated_columns (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (v : Input) (ht : p.Transports (h.contact hj hy).G)
    (hs : ∀ᵐ z ∂ν₀, ∀ x y : H, ⟪U z x,y⟫_ℂ = ⟪x,U z y⟫_ℂ)
    {F : ℝ} (hd : h.translatedTests U c hj hy v g F L) (hp : L^2*g*F ≤ C) :
    let a := h.contact hj hy
    let R := fun z => h.tangentJet j z v
    WashedPrice (ν₀) (Shot.correctedBands a (h.safe j) v.2.1 R U c) y C := by
  intro a R k
  have hh := response_cross
    (wash_bound (h.measured_vectors hw hj hy v k).1 (fun x => (hd k x).1))
    (wash_bound (h.adjusted_read (c:=c) hw hj hy v ht k) (fun x => (hd k x).2))
  refine ⟨fun z => Shot.ordinaryColumn a z k,
    fun z => Shot.adjustedColumn a z (h.safe j) v.2.1 R U c k,?_,hh.1,
    (mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)).trans ?_⟩
  · filter_upwards [(ae_restrict_iff' (h.safe_meas hj)).mp (h.tangent_symm hw hj v),hs]
      with z hz hz'
    have he := Shot.corrected_price a z (h.safe j) v.2.1 R U c (h.observation_time hj hy) hz hz' k
    rw [show a.S = radiusTime y by
      change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at he
    exact he
  · have hn := Alarm.Mass.pos y
    refine le_trans (le_of_eq ?_) hp
    field_simp
    ring

theorem translated_signal (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (ht : p.Transports (h.contact hj hy).G)
    (hs : ∀ᵐ z ∂ν₀, ∀ x y : H, ⟪U z x,y⟫_ℂ = ⟪x,U z y⟫_ℂ)
    {F : ℝ} (hL : h.translatedTests U c hj hy (forward σ w.2.1.2.1 X) g F L)
    (hl : L^2*g*F ≤ C/4000257)
    (hB : charge₂ (ν₀) (h.heatedForm hj hy (forward σ w.2.1.2.1 X)) (radiusTime y) ≤
      radiusTime y*(C/4000257))
    (hD : let U := h.heatedForm hj hy (forward σ w.2.1.2.1 X)
          let t := radiusTime y
          2048000000*(meanWeight t (spatialValue (ν₀) U)*Cubic.Warm.amount (ν₀) U t) ≤ C/4000257)
    (hk : ∀ k, radiusTime y ≤ Cubic.weight (radiusTime y) k) :
    Cubic.Variation (Cubic.force (ν₀) (Readout.reference h.data) y (h.records σ X j y))
      (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*C)) := by
  let v := forward σ w.2.1.2.1 X
  have hh := h.observation_time hj hy
  rw [show (h.contact hj hy).S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at hh
  have he := h.records_balanced hm σ X hj hy
  have hp := h.finite_jet hw hj v
  have hv := h.active hj hy
  have hd := residual_stencil (h.form_line hw hj hy v)
    (matrixCube_of_upper h.data.symm h.data.cube) (h.form_bands hj hy σ X) hD
  let a := h.contact hj hy
  let R := fun z => h.tangentJet j z v
  have hk' : Shot.MotionData.AtBands P U a.G c (h.records σ X j y)
      (Shot.correctedBands a (h.safe j) v.2.1 R U c) := by
    intro i k
    have hu : Cubic.Admissible ν₀ (Cubic.readings a.a a.b.V v.2.1 (h.safe j) R (-a.s) i k) := by
      rw [show -a.s = y from neg_neg _]
      exact hv.admissible (h.safe_meas hj) hp i k
    have hw' := Shot.band_change a (h.safe j) v.2.1 R U c i k hu
    rw [show -a.s = y from neg_neg _] at hw'
    exact hw'
  exact hk'.force ht he (hv.sources (h.safe_meas hj) hp he)
    (h.translated_columns hw hj hy v ht hs hL hl)
    (h.form_line hw hj hy v) (h.form_bands hj hy σ X) hB hd hk hh

end Room
end Gauge
end Critical.Shield.Method.Vary
