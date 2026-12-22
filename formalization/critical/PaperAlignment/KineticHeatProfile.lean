import PaperAlignment.KineticSpectral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionProfileUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}



abbrev Time := Set.Ioi (0 : ℝ)

def toHeat (q : Time × RareHeatInterval) : RareHeatInterval :=
  let v := Real.exp q.1.val * expNegInvGlue (q.2.val/q.1.val)
  ⟨min v 1,le_min (mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)) zero_le_one,
    min_le_right _ _⟩

theorem toHeat_cont : Continuous toHeat := by
  have hh : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  have hn : ∀ q : Time × RareHeatInterval, q.1.val ≠ 0 := fun q =>
    ne_of_gt (show 0 < q.1.val from q.1.property)
  exact Continuous.subtype_mk ((Real.continuous_exp.comp (continuous_subtype_val.comp
    continuous_fst) |>.mul (hh.comp ((continuous_subtype_val.comp continuous_snd).div
      (continuous_subtype_val.comp continuous_fst) hn))).min continuous_const) _

theorem toHeat_eval (t : Time) (b : Window) (hg : matrixCube G (1/8)) (k : Grid 4) :
    (toHeat (t,point b hg k)).val = freeHeatSymbol t.val (rate b G k) := by
  have ht : 0 < t.val := t.property
  have hr := rate_pos b hg k
  have hp : 0 < (1 + rate b G k)⁻¹ / t.val := by positivity
  change min (Real.exp t.val * expNegInvGlue ((1+rate b G k)⁻¹/t.val)) 1 = _
  rw [expNegInvGlue,if_neg (not_le_of_gt hp),← Real.exp_add,inv_div,div_inv_eq_mul]
  rw [show t.val + -(t.val * (1+rate b G k)) = -t.val * rate b G k by ring]
  exact min_eq_left (freeHeatSymbol_le_one ht.le hr.le)

def curve (F : C(RareHeatInterval,ℝ)) : C(Time,C(RareHeatInterval,ℝ)) :=
  (F.comp ⟨toHeat,toHeat_cont⟩).curry

def correctionProfile : C(Time,C(RareHeatInterval,ℝ)) :=
  (show C(Time × RareHeatInterval,ℝ) from
    ⟨fun p => p.1.val⁻¹ * rareFreeCorrectionContinuous (toHeat p),
      ((show Continuous (fun p : Time × RareHeatInterval => p.1.val) from
        continuous_subtype_val.comp continuous_fst).inv₀ (fun p => ne_of_gt
        (show 0 < p.1.val from p.1.property))).mul
          (rareFreeCorrectionContinuous.continuous.comp toHeat_cont)⟩).curry

theorem correction_eval (t : Time) (b : Window) (hg : matrixCube G (1/8)) (k : Grid 4) :
    correctionProfile t (point b hg k) = correctionSymbol t.val (rate b G k) := by
  change t.val⁻¹ * rareFreeCorrectionProfile (toHeat (t,point b hg k)).val = _
  rw [toHeat_eval,correctionSymbol_eq_rareFreeCorrectionProfile t.property (rate_pos b hg k)]

end Transfer
end Critical.Modes.Anisotropic
