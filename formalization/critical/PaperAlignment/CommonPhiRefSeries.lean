import PaperAlignment.CommonPhiKernel
import Critical.TransitFreezeShift

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiRefSeriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {G H : KineticMatrix} {σ t n ε : ℝ}

private theorem scalar_ref {x y u : ℝ} (he : 0 ≤ ε) (hs : 0 < σ)
    (hu : 0 ≤ u) (hx : u ≤ 2*x) (hxy : x ≤ y) (hd : y-x ≤ 4*ε*u) :
    Real.exp (-σ*(x-1)) - Real.exp (-σ*(y-1)) ≤
      16*Real.exp σ*ε*Real.exp (-(σ/4)*u) := by
  let z := Real.exp (-σ*u/2)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have ha : Real.exp (-σ*(x-1)) - Real.exp (-σ*(y-1)) ≤
      Real.exp (-σ*(x-1))*(σ*(y-x)) := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-σ*(y-x)))
      (Real.exp_pos (-σ*(x-1))).le
    rw [← Real.exp_add,show -σ*(x-1)+ -σ*(y-x) = -σ*(y-1) by ring] at hh
    linarith only [hh]
  have hb : Real.exp (-σ*(x-1)) ≤ Real.exp σ*z := by
    rw [show z = Real.exp (-σ*u/2) by rfl,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hx hs.le]
  have hc : z*(σ*u/4) ≤ Real.exp (-(σ/4)*u) := by
    have hh : σ*u/4 ≤ Real.exp (σ*u/4) := by linarith only [Real.add_one_le_exp (σ*u/4)]
    refine (mul_le_mul_of_nonneg_left hh hz).trans_eq ?_
    unfold z
    rw [← Real.exp_add]
    congr 1
    ring
  refine ha.trans ((mul_le_mul hb (mul_le_mul_of_nonneg_left hd hs.le)
    (mul_nonneg hs.le (sub_nonneg.mpr hxy)) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16*Real.exp σ*ε))

theorem symbol_ref (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
    (hs : 0 < σ) (he : 0 ≤ ε) (he' : ∀ i j, |G i j - H i j| ≤ ε) (k : Grid 4) :
    ‖symbol G σ k - symbol H σ k‖ ≤
      16*Real.exp σ*ε*freeHeatSymbol (σ/4) (massiveFrequency 1 k) := by
  have hd := abs_le.mp (matrixSymbol_change he he' k)
  have h₁ : 1+frequency k ≤ 2*matrixSymbol G k := (matrixHeat G hG).lower k
  have h₂ : 1+frequency k ≤ 2*matrixSymbol H k := (matrixHeat H hH).lower k
  have hu : 0 ≤ 1 + frequency k := by unfold frequency; positivity
  rw [symbol,symbol,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |Real.exp (-σ*(matrixSymbol G k-1)) - Real.exp (-σ*(matrixSymbol H k-1))| ≤
    16*Real.exp σ*ε*Real.exp (-(σ/4)*(1+frequency k))
  rcases le_total (matrixSymbol G k) (matrixSymbol H k) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hh hs.le])))]
    exact scalar_ref he hs hu h₁ hh (by linarith only [hd.1,he])
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hh hs.le])))]
  exact scalar_ref he hs hu h₂ hh (by linarith only [hd.2,he])

end Critical.Shield.Prescribed.Phi
