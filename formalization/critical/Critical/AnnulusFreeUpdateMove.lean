import Critical.AnnulusFreeEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance responseMoveUpdateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "Op" => UnitTorusOperator
variable {x : UnitTorus} {z z' : ℕ → Ω}

private def moveReal (x : UnitTorus) : C(UnitTorus,ℝ) →ₗᵢ[ℝ] C(UnitTorus,ℝ) where
  toFun F := F.comp ⟨(·-x),continuous_id.sub continuous_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    rw [ContinuousMap.norm_eq_iSup_norm,ContinuousMap.norm_eq_iSup_norm]
    have h : Function.Surjective (fun y : UnitTorus => y-x) :=
      fun z => ⟨z+x,add_sub_cancel_right _ _⟩
    exact h.iSup_comp fun y => ‖F y‖

theorem spread_move {r : ℝ} (hr : 0 < r) (d : Density)
    {F G : UnitTorus → ℝ} (hf : ∀ u, G (u+x) = F u) (y : UnitTorus) :
    d.spread hr G y = d.spread hr F (y-x) := by
  have he : d.spread hr G = moveReal x (d.spread hr F) := by
    rw [Density.spread,Density.spread,← LinearIsometry.integral_comp_comm,
      ← integral_add_right_eq_self (fun u => G u • d.sectionAt hr u) x]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [hf,map_smul]
    apply congrArg (fun T => F u • T)
    ext z : 1
    change d.ρ hr (z,u+x) = d.ρ hr (z-x,u)
    simp only [Density.ρ,sub_add_eq_sub_sub_swap]
  rw [he]
  rfl

variable (h : s.Room w)

include h in
theorem update_move {F G : C(UnitTorus,ℝ)}
    (hf : ∀ u, G u = F (u-x)) (j : ℕ) (f : UnitTorusL2) :
    s.update j G (torusTranslationIsometry x f) = torusTranslationIsometry x (s.update j F f) := by
  let l := ((m.rule W s.grid h.symbol ⌊A⌋₊).flow s.grid s.rolling_good.2.1.1 h.source).layer h.source j
  have hc : ∀ a b, l.χ (a-x,b-x) = l.χ (a,b) := Seed.χ_shift _ x
  have hk : Screen.multiplication G = torusTranslateOperator x (Screen.multiplication F) := by
    let T := Complex.ofRealCLM.compLeftContinuousCompact UnitTorus
    change torusMultiplication (L := 1) (T G) =
      torusTranslateOperator x (torusMultiplication (L := 1) (T F))
    rw [torusTranslateOperator_multiplication]
    apply congrArg (torusMultiplication (L := 1))
    ext y : 1
    change (G y:ℂ) = (F (y-x):ℂ)
    rw [hf]
  change Screen.correction q.setup.M (s.grid.t (j+1)) l.Φ (Screen.multiplication G)
    (torusTranslationIsometry x f) = torusTranslationIsometry x
      (Screen.correction q.setup.M (s.grid.t (j+1)) l.Φ (Screen.multiplication F) f)
  simp only [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ShortTest.ShiftLayers.heat_apply l x hc,hk,torusTranslateOperator_apply,
    LinearIsometryEquiv.symm_apply_apply,ShortTest.ShiftLayers.adjoint_apply l x hc,map_smul]

end Room
end Gauge
end Critical.Shield.Method.Vary
