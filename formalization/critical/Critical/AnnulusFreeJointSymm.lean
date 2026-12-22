import Critical.AnnulusFreeJointMove
import Critical.AnnulusPointObserved
import Critical.TransitArcJetForm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplJointSymmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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


include h in
theorem symmetric_velocity (k : ℕ) (z : ℕ → Ω) (f g : UnitTorusDomain) :
    ⟪s.potentialAt k w z f,(g:UnitTorusL2)⟫_ℂ =
      ⟪(f:UnitTorusL2),s.potentialAt k w z g⟫_ℂ := by
  rw [h.potential]
  have hs := (h.stage k).symmetric (restore W z) f g
  rw [Sample.apply,Sample.apply,inner_add_left,inner_add_right,
    (h.stage k).ref.symm] at hs
  exact add_left_cancel hs

theorem symmetric_inserted (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), ∀ f g : UnitTorusDomain,
      ⟪h.tangentJet j z v f,(g:UnitTorusL2)⟫_ℂ = ⟪(f:UnitTorusL2),h.tangentJet j z v g⟫_ℂ := by
  obtain ⟨d⟩ := drive_exists hw v
  have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.good j z :=
    (ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz
  filter_upwards [path_differential v hw s.surface_coupled hj hh _ d.tends,
    h.tangentJet_eq hw hj v] with z hz ht
  intro f g
  rw [ht]
  have hl (u : UnitTorusL2) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 u).continuous.continuousAt.tendsto.comp hz
  have h₁ := (hl f).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=(g:UnitTorusL2)))
  have h₂ := (tendsto_const_nhds (x:=(f:UnitTorusL2))).inner (𝕜:=ℂ) (hl g)
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) h₂
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    inner_sub_left,inner_sub_right,h.symmetric_velocity,(d.along n).symmetric_velocity]

end Room
open scoped ComplexConjugate

namespace Shot
variable (a : Contact (ℕ → Ω) β) (z : ℕ → Ω)

theorem sandwich_symmetric (v : State) {D : UnitTorusOperator}
    (hD : ∀ f g : UnitTorusDomain,
        ⟪D f,(g:UnitTorusL2)⟫_ℂ = ⟪(f:UnitTorusL2),D g⟫_ℂ) (f g : UnitTorusL2) :
    ⟪sandwich a z v D f,g⟫_ℂ = ⟪f,sandwich a z v D g⟫_ℂ := by
  simp only [sandwich,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,inner_smul_left,Complex.conj_ofReal,inner_smul_right]
  rw [green_symm,← green_symm a z f,inner_add_left,inner_add_right]
  exact congrArg (fun x : ℂ => ((-(a.base^2)⁻¹:ℝ):ℂ)*x)
    (congrArg₂ (· + ·) (JetCut.kinetic_symm v (lift a z f) (lift a z g))
      (hD (lift a z f) (lift a z g)))

end Shot
end Gauge
end Critical.Shield.Method.Vary
