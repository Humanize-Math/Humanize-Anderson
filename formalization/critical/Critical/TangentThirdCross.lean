import Critical.TangentThirdAngle

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3CrossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3CrossTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


def amplified (U Q : Ω → Op) (a : I → I → ℝ) (b : I → I → ℂ) (i j : I) :=
  a i j • note U i j + note Q i j + (fun _ => b i j)

variable {a : I → I → ℝ} {b : I → I → ℂ}

theorem mixed_finite (hv : Wipe P S p U V K A L κ) (hx : Pieces P S p Q B L ρ)
    (i j : I) : InFourth P (amplified U Q a b i j) :=
  (((hv.finite i j).smul (a i j)).add (hx i j).finite).add (InFourth.constant _)

def mixCost (C L κ : ℝ) := 3*(C*(3*tree L κ)+tree L (κ/2))

theorem mixCost_nn (h : 0 ≤ C) : 0 ≤ mixCost C L κ :=
  mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg h (mul_nonneg (by norm_num) (tree_nonneg _ _))) (tree_nonneg _ _))

theorem Network.cross (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (ho : Odd P V V) (hx : Pieces P S p Q (A^2) L (κ/2))
    (ha : ∀ i j, |a i j| ≤ C) (i j c d r u : I) :
    ‖τ₃ μ (amplified U Q a b i j) (note U c d) (note U r u)‖ ≤
      (C*(3*tree L κ)+tree L (κ/2))*A^4*w^2 := by
  have hh := (hv.finite i j).smul (a i j)
  have hc := (hx i j).finite
  rw [amplified,(hh.add hc).constant_change (hv.finite c d) (hv.finite r u),
    hh.triple_add hc (hv.finite c d) (hv.finite r u),triple_smul]
  refine (norm_add_le _ _).trans ((add_le_add (b:=C*(3*tree L κ*A^4*w^2)) ?_
    (h.second hv (hx i j) (half_pos h.rate) (half_le_self h.rate.le) c d r u)).trans_eq ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (ha i j) (h.cumulant hv ho i j c d r u) (norm_nonneg _) ((abs_nonneg _).trans (ha i j))
  ring

theorem Network.price_amplified (h : Network P S p L κ) (hv : Wipe P S p U V K A L κ)
    (ho : Odd P V V) (hx : Pieces P S p Q (A^2) L (κ/2))
    (ha : ∀ i j, |a i j| ≤ C) :
    Price (w^2) (mixCost C L κ*A^4) (assembled P U (amplified U Q a b)) := by
  have hc := mixCost_nn (L:=L) (κ:=κ) ((abs_nonneg _).trans (ha 0 0))
  refine ⟨sq_pos_of_pos h.pos,by positivity,fun k => ?_⟩
  have hh := h.cross (b:=b) hv ho hx ha
  have hw : w^2 ≤ Tangent.Cubic.weight (w^2) k :=
    Tangent.Cubic.warm_small (sq_nonneg _) k
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hh 0 0 0 k k 0) (hh 0 k 0 0 k 0)))
    (hh k 0 0 0 0 k)).trans (le_trans (le_of_eq (by unfold mixCost;ring))
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hc (by positivity)))))

end Residual
end Critical.Trajectory.FirstContact.Outer
