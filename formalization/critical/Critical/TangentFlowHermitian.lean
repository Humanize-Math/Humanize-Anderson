import Critical.TangentFlowRecords

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalHermitianInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalHermitianTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Room

theorem potential_symm (s : Gauge W φ m B A) (u : Input) (j : ℕ) (z : ℕ → Ω) (x y : H) :
    ⟪s.potentialAt j u z x,y⟫_ℂ = ⟪x,s.potentialAt j u z y⟫_ℂ := by
  by_cases hu : s.Room u
  · rw [hu.potential]
    exact (hu.stage j).symm _ _ _
  simp [potentialAt,hu]

theorem tangent_symm (h : s.Room w) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (v : Input) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), ∀ x y : H,
      ⟪h.tangentJet j z v x,y⟫_ℂ = ⟪x,h.tangentJet j z v y⟫_ℂ := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n) : t n ≠ 0 := by unfold t; positivity
  let p n := (w,t n)
  have hp : Tendsto p atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ht,.of_forall hn⟩
  have he : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun r => h.jet r s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  filter_upwards [he v p hp,h.tangentJet_eq hw hj v] with z hz hv
  intro x y
  rw [hv]
  have hp (f : H) := ((ContinuousLinearMap.apply ℂ H f).continuous.tendsto _).comp hz
  refine tendsto_nhds_unique ((hp x).inner tendsto_const_nhds) ?_
  refine (tendsto_const_nhds.inner (hp y)).congr (fun n => ?_)
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply]
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,inner_sub_left,inner_sub_right,
    potential_symm,potential_symm]

theorem records_real (h : s.Room w) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (σ : ℝ) (X : Bloc) (t : ℝ) (k : I) :
    conj (Cubic.avg ν₀ (h.records σ X j t k k).tangent) =
      Cubic.avg ν₀ (h.records σ X j t k k).tangent := by
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp
    (h.tangent_symm hw hj (forward σ w.2.1.2.1 X))
  rw [Cubic.avg,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hs] with z hz
  change conj (Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) k k) =
    Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) k k
  rw [Cubic.marked,Cubic.tested]
  by_cases he : z ∈ h.safe j
  · simp only [Set.indicator_of_mem he]
    rw [inner_conj_symm,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,hz he,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem he]

end Room
end Gauge
end Critical.Shield.Method.Vary
