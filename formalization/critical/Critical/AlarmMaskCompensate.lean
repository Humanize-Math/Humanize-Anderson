import Critical.AlarmMaskHeatLift

/-! Factor the full anisotropic heat as the isotropic testing
heat followed by the remaining anisotropic heat. In the limit
the remainder differs from isotropic heat by a vanishing amount. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Compensate

variable {G : KineticMatrix} {s α ε x y : ℝ}

private theorem one_sided (hx : 0 ≤ x) (hs : 0 ≤ s) (he : 0 ≤ ε)
    (h : y-x ≤ s+ε*x) : Real.exp (-x) - Real.exp (-y) ≤ s+ε := by
  have ha : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hb : Real.exp (-x)*x ≤ 1 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh : 1-Real.exp (x-y) ≤ s+ε*x := by linarith only [Real.add_one_le_exp (x-y),h]
  have hw := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-x)).le
  rw [mul_sub,mul_one,← Real.exp_add,show -x+(x-y) = -y by ring] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hb he]

def exponent (G : KineticMatrix) (s α : ℝ) (k : Grid 4) :=
  s*(matrixSymbol G k-α*frequency k)

private theorem lower (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4)
    (k : Grid 4) : s*frequency k/4 ≤ exponent G s α k := by
  rw [exponent,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  have hi : massiveFrequency 1 k = 1+frequency k := rfl
  have h : 0 ≤ frequency k := squareSum_nonneg _
  linarith only [hi,(abs_le.mp (hg.bound (by norm_num) k)).1,
    mul_le_mul_of_nonneg_right ha h]

theorem compare (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4)
    (he : 0 ≤ ε) (hh : matrixCube G ε) (k : Grid 4) :
    |Real.exp (-exponent G s α k)-Real.exp (-((1-α)*s*frequency k))| ≤ s+16*ε := by
  let x := exponent G s α k
  let y := (1-α)*s*frequency k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : s*frequency k/4 ≤ x := lower hg hs ha k
  have hy : s*frequency k/4 ≤ y := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hs.le hf),mul_nonneg hs.le hf]
  have hp : 0 ≤ s*frequency k/4 := by positivity
  have hd : x-y ≤ s+16*ε*y ∧ y-x ≤ s+16*ε*x := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hh.bound he k)
    rw [show massiveFrequency 1 k = 1+frequency k from rfl] at hl hu
    have hu' := mul_le_mul_of_nonneg_left hu hs.le
    have hl' := mul_le_mul_of_nonneg_left hl hs.le
    have h₁ := mul_le_mul_of_nonneg_left hx he
    have h₂ := mul_le_mul_of_nonneg_left hy he
    dsimp only [x,y,exponent] at h₁ h₂ ⊢
    constructor <;> linarith only [hu',hl',h₁,h₂,hs]
  exact abs_sub_le_iff.mpr ⟨one_sided (hp.trans hx) hs.le (by positivity) hd.2,
    one_sided (hp.trans hy) hs.le (by positivity) hd.1⟩

private theorem contract (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4)
    (k : Grid 4) : ‖(Real.exp (-exponent G s α k):ℂ)‖ ≤ 1 := by
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((show 0 ≤ s*frequency k/4 by positivity).trans
    (lower hg hs ha k)))

def op (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4) : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one (contract hg hs ha)

theorem factor (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4)
    (hα : 0 ≤ α) (u : UnitTorusL2) :
    Mass.heat (matrixHeat G hg) s u =
      terminalSmoothing α s hα hs (op hg hs ha u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Mass.heat_repr _ hs,terminalSmoothing_repr,op,torusFourierMultiplier_repr,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  change ((Real.exp (-s*matrixSymbol G k)):ℂ) * _ =
    ((Real.exp (-(α*s*frequency k) + -exponent G s α k)):ℂ) * _
  rw [show -(α*s*frequency k) + -exponent G s α k = -s*matrixSymbol G k by
    unfold exponent; ring]

theorem op_bound (hg : matrixCube G (1/8)) (hs : 0 < s) (ha : α ≤ 1/4)
    (he : 0 ≤ ε) (hh : matrixCube G ε) :
    ‖op hg hs ha - terminalSmoothing (1-α) s (by linarith) hs‖ ≤ s+16*ε := by
  let c (k : Grid 4) : ℂ := ↑(Real.exp (-exponent G s α k) -
    Real.exp (-((1-α)*s*frequency k)))
  have hb : 0 ≤ s+16*ε := by positivity
  have hc (k) : ‖c k‖ ≤ s+16*ε := by
    simpa only [c,Complex.norm_real,Real.norm_eq_abs] using compare hg hs ha he hh k
  have h : op hg hs ha - terminalSmoothing (1-α) s (by linarith) hs =
      torusFourierMultiplier c hb hc := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,op,
      torusFourierMultiplier_repr,terminalSmoothing_repr,c,Complex.ofReal_sub,sub_mul]
    rfl
  rw [h]
  exact torusFourierMultiplier_norm_le _ _ _

end Compensate
end Critical.Shield.Alarm

