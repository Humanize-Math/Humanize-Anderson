import Critical.ShortQuarter
/-! Construction and bounds for the two factors surrounding the
localized potential. B is multiplication by a truncated weight.
All the input and output operators are in the same w units. -/
noncomputable section
namespace Critical.ShortTest.Sides
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 120000



variable (Q B G J R O : UnitTorusOperator)

def A := Q * (Q * B)
def T := Q * A Q B

def X := (A Q B).adjoint * G + (T Q B).adjoint * R * O * G
def Y := G * A Q B + G * O * J * T Q B

private theorem left_adj (hq : Q.adjoint = Q) :
    (T Q B).adjoint = (A Q B).adjoint * Q := by
  have he : (T Q B).adjoint = (A Q B).adjoint * Q.adjoint :=
    ContinuousLinearMap.adjoint_comp Q (A Q B)
  rw [he,hq]

theorem left {D : UnitTorusOperator} (hq : Q.adjoint = Q) (hc : Q*G = G*Q)
    (hd : O*Q = D) :
    (T Q B).adjoint * (1 + R*D) * G = X Q B G R O * Q := by
  rw [X,mul_add,mul_one,add_mul,add_mul,← hd]
  congr 1
  · rw [left_adj Q B hq,mul_assoc,hc,mul_assoc]
  · simp only [mul_assoc,hc]

theorem right {D : UnitTorusOperator} (hc : Q*G = G*Q) (hd : Q*O = D) :
    G * (1 + D*J) * T Q B = Q * Y Q B G J O := by
  rw [Y,mul_add,mul_one,add_mul,mul_add,← hd]
  congr 1
  · rw [T,← mul_assoc,← hc,mul_assoc]
  · simp only [← mul_assoc,hc]

variable {Q B G J R O} {K δ M : ℝ}

private theorem contract {V W : UnitTorusOperator} (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    ‖V*W‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul hv hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem A_norm (hq : ‖Q‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A Q B‖ ≤ 1 :=
  contract hq (contract hq hb)

theorem T_norm (hq : ‖Q‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖T Q B‖ ≤ 1 :=
  contract hq (A_norm hq hb)

private theorem adj_norm {U : UnitTorusOperator} (hu : ‖U‖ ≤ 1) : ‖U.adjoint‖ ≤ 1 := by
  rwa [LinearIsometryEquiv.norm_map]

theorem smallLeft (hq : ‖Q‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hg : ‖G‖ ≤ 1)
    (ho : ‖O‖ ≤ 4) (hr : ‖R‖ ≤ M^2/(10*δ)) (hd : 0 < δ)
    (hk : 4 ≤ K) (hk' : 4/(10*δ) ≤ K) :
    ‖X Q B G R O‖ ≤ K*(1+M^2) := by
  have ht := adj_norm (T_norm hq hb)
  have he := contract (adj_norm (A_norm hq hb)) hg
  rw [X,mul_add K,mul_one]
  refine (norm_add_le _ _).trans (add_le_add (he.trans (by linarith only [hk])) ?_)
  have ha := (norm_mul_le _ _).trans (mul_le_mul ht hr (norm_nonneg _) zero_le_one)
  have h₀ : 0 ≤ 1 * (M^2/(10*δ)) := by positivity
  have hh := (norm_mul_le _ _).trans (mul_le_mul ha ho (norm_nonneg _) h₀)
  refine ((norm_mul_le _ _).trans (mul_le_mul hh hg (norm_nonneg _) (by positivity))).trans ?_
  rw [one_mul,mul_one,show M^2/(10*δ)*4 = 4/(10*δ)*M^2 by ring]
  exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)

theorem smallRight (hq : ‖Q‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hg : ‖G‖ ≤ 1)
    (ho : ‖O‖ ≤ 4) (hj : ‖J‖ ≤ M^2) (hk : 4 ≤ K) :
    ‖Y Q B G J O‖ ≤ K*(1+M^2) := by
  have ht := T_norm hq hb
  have he := contract hg (A_norm hq hb)
  rw [Y,mul_add K,mul_one]
  refine (norm_add_le _ _).trans (add_le_add (he.trans (by linarith only [hk])) ?_)
  have ha := (norm_mul_le _ _).trans (mul_le_mul hg ho (norm_nonneg _) zero_le_one)
  have hh := (norm_mul_le _ _).trans (mul_le_mul ha hj (norm_nonneg _) (by norm_num))
  refine ((norm_mul_le _ _).trans (mul_le_mul hh ht (norm_nonneg _) (by positivity))).trans ?_
  rw [one_mul,mul_one]
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

end Critical.ShortTest.Sides
