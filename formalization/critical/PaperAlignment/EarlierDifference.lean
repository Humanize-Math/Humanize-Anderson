import PaperAlignment.EarlierMixed

/-! Comparison of the two leg coefficients, leaving the tensor at the earlier boundary fixed. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


variable {L : ℝ}


variable {p : PT} {U V : ℝ}


open Tangent
variable {b c : ℝ} {a d : H}

theorem ShellBill.difference (hb : 0 < b) (hc : 0 ≤ c)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    (hL : 0 < L) (hE : E ≤ 1) (hM : 0 < M) (hM' : M ≤ 1)
    (hf : ShellBill (Shot.warm_pos hb) p.1 r κ L (L*E) a)
    (hg : ShellBill (Shot.warm_pos hb) p.2 r κ L (L*E) g)
    (h₁ : ShellBill (Shot.warm_pos hb) p.1 r κ (L*M) (L*E) (f-a))
    (h₂ : ShellBill (Shot.warm_pos hb) p.2 r κ (L*M) (L*E) (g-d)) :
    let T₀ := c/b^3*(legMass hk*r^2*L)^2 * M
    ∃ V W : PT → ℂ, PriceKernel p r κ T₀ V ∧ PriceKernel p r κ T₀ W ∧
      ∀ T : Op,
      ‖(c:ℂ)*⟪f,T g⟫_ℂ - (c:ℂ)*⟪a,T d⟫_ℂ -
        ((∫ z, V z * Reading.report hb T z ∂ν₂) +
         (∫ z, W z * Reading.report hb T z ∂ν₂))‖ ≤
        2*(c*(3*L^2*E*‖T‖)) := by
  intro T₀
  have hh := mul_le_of_le_one_right hL.le hM'
  have hl := mul_pos hL hM
  obtain ⟨K,hK,hK'⟩ := mixed (p:=p) hr hu hk hl hL hh le_rfl hE h₁ hg
  obtain ⟨J,hJ,hJ'⟩ := mixed (p:=p) hr hu hk hL hl le_rfl hh hE hf h₂
  obtain ⟨V,hV,hV'⟩ := coeff_normalize hb hc hK hK'
  obtain ⟨W,hW,hW'⟩ := coeff_normalize hb hc hJ hJ'
  refine ⟨V,W,hV.raise (le_of_eq (by unfold T₀;ring)),hW.raise (le_of_eq (by unfold T₀;ring)),?_⟩
  intro T
  have he := (norm_add_le _ _).trans (add_le_add (hV' T) (hW' T))
  rw [←two_mul,sub_add_sub_comm,map_sub,inner_sub_left,inner_sub_right] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  ring

end Gauge.Board
end Critical.Shield.Method.Vary