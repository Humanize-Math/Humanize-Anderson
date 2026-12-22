import PaperAlignment.EarlierColumns
import PaperAlignment.EarlierTrueCost

/-! Physical returned columns and their two-sample differences at the true observation radius. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Shot Shot.Thermal Shot.Backheat Board RealAxis.HeatSymbol



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}



theorem true_return (q : Plan β) :
    ∃ L κ γ α : ℝ, 0 < L ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      4*b.S ≤ a.S →
      let cost := L*A^3/b.S^2
      let free := fun (y : UnitTorus) (z : ℕ → Ω) => returned a b z (normalPulse a y)
      ∀ (y : UnitTorus) (z : ℕ → Ω),
      h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ cost
        (cost*Real.exp (-(γ*A^2))) (free y z) ∧
      ∀ {x : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ z' : ℕ → Ω, h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt j w z (v:H) = s.potentialAt j w z' (v:H)) →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt i w z (v:H) = s.potentialAt i w z' (v:H)) →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ (cost*Real.exp (-(α*(R/Real.exp t))))
        (cost*Real.exp (-(γ*A^2))) (free y z - free y z') := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := compact_pulse q
  obtain ⟨D,η,hD,hη,hg⟩ := pulse_twin_columns q
  obtain ⟨F,ε,hF,hε,hw⟩ := chosen_pulse_legs q
  let L := |q.setup.loss.K*q.setup.M|
  let κ := min ε (δ/68)
  let γ := min (δ/4) (1/12800)
  let α := min (ε/3000) (min (η/2) (δ/20))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : 34*κ ≤ δ/2 := by linarith only [show κ ≤ δ/68 from min_le_right _ _]
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ ≤ δ/4 := min_le_left _ _
  have hγ₀ : γ ≤ 1/12800 := min_le_right _ _
  have hα : 0 < α := by unfold α; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let M := 1+F+9*(ShellPrice δ L C + TwinPrice δ L C D)
  have hc : 0 ≤ ShellPrice δ L C := by unfold ShellPrice; positivity
  have hd : 0 ≤ TwinPrice δ L C D := by unfold TwinPrice ShellPrice; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,κ,γ,α,hM,hk,hγ,hα,?_⟩
  intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs b a hb cost free y z hv
  have hp := b.positive
  have hba : b.S ≤ a.S := by linarith only [hp,hb]
  have hr := Real.exp_pos t
  have hR : Real.sqrt (s.grid.t j) ≤ Real.exp t := by
    have hu' := (s.grid.onArc hj ht).before
    change s.grid.t j ≤ time (-t) at hu'
    rw [time,neg_neg] at hu'
    exact Real.sqrt_le_iff.mpr ⟨hr.le,hu'⟩
  have leg (z : ℕ → Ω) (hV : h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j) :
      PatchLeg (warm_pos b.positive) y (Real.exp t) A (L*A/b.S) (a.b.V z-b.b.V z) := by
    have hh := h.exact_patch (warm_pos b.positive) hi hj hR hV (patch_price h (hi.trans hj) hu hj)
    rw [h.potential,h.potential] at hh
    exact hh
  have input := hf h hj ht hs hp hba
  have hw' := hw h (hi.trans hj) hj hu ht hs hb
  constructor
  · have hh := (leg z hv).total hr hs.1 hk.le (by linarith only [hk',hδ] : 34*κ ≤ δ)
      (input z y) ha (by linarith only [hγ',hδ] : γ ≤ δ/2) hγ₀
      (h:=0) (fun hh => (lt_irrefl _ hh).elim)
    rw [show ShellGain δ 0 = 1 by simp [ShellGain],mul_one,mul_assoc 9 (A^2),
      ShellPrice.scale] at hh
    change ShellBill _ _ _ _ _ _ (returned a b z (normalPulse a y))
    rw [returned_chilled]
    exact ShellBill.merge_base ha hF hc (show F+9*ShellPrice δ L C ≤ M by unfold M; linarith only [hd])
      (Real.exp_pos _).le (trim_leg hr hs.1 (show κ ≤ ε from min_le_left _ _) le_rfl (hw'.1 y z)) hh
  intro x R hR₀ hx z' hv' hj' hi'
  have hg' := hg h hj ht hs hR₀ hx hj'
  have h₀ : D*(Real.exp t)⁻¹^2 ≤ D/b.S := by
    have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hD.le hp (hba.trans_eq hy)
  have h₁ := hg'.trans (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
  have h₃ : α ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : α ≤ δ/20 := (min_le_right _ _).trans (min_le_right _ _)
  have hrr : 0 ≤ R/Real.exp t := by positivity
  have hh := (leg z hv).pair (leg z' hv') hr hs.1 hk.le hk' (input z y) (input z' y)
    ha hγ' hγ₀ (div_nonneg hD.le hp.le) hrr hη.le h₃ h₄ h₁ (by
      intro v hV
      have hh := testing_shift hr hR₀ hx hV
      have hh₀ := hj' v hh
      have hh₁ := hi' v hh
      rw [h.potential,h.potential] at hh₀ hh₁
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
      exact congrArg₂ (·-·) hh₀ hh₁)
  rw [mul_assoc 9 (A^2),TwinPrice.scale] at hh
  have he : Real.exp (-(ε/3000*(R/Real.exp t))) ≤ Real.exp (-(α*(R/Real.exp t))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hrr))
  have hw₀ := trim_leg hr hs.1 (show κ ≤ ε from min_le_left _ _)
    (mul_le_mul_of_nonneg_left he (div_nonneg hF (sq_nonneg b.S))) (hw'.2 hR₀ hx hj')
  change ShellBill _ _ _ _ _ _ (returned a b z (normalPulse a y) - returned a b z' (normalPulse a y))
  rw [returned_chilled,returned_chilled,sub_sub_sub_comm]
  exact ShellBill.merge ha hF hd (show F+9*TwinPrice δ L C D ≤ M by unfold M;linarith only [hc])
    (Real.exp_pos _).le (Real.exp_pos _).le hw₀ hh

#print axioms true_return
end Gauge.Room
end Critical.Shield.Method.Vary