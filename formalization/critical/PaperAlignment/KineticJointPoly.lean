import PaperAlignment.KineticSpectral

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionPolyUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}


def poly (p : Polynomial ℝ) := p.toContinuousMapOn (Icc (0:ℝ) 1)

theorem constant (b : Window) (hg : matrixCube G (1/8)) (c : ℝ) (u : UnitTorusL2) :
    spectral b hg (poly (Polynomial.C c)) u = c • u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [spectral_repr,show c • u = (c:ℂ) • u by rfl,map_smul]
  change (((Polynomial.C c).eval (point b hg k):ℝ) : ℂ) * _ = _
  rw [Polynomial.eval_C]
  rfl

theorem plus (b : Window) (hg : matrixCube G (1/8)) (p q : Polynomial ℝ) (u : UnitTorusL2) :
    spectral b hg (poly (p+q)) u = spectral b hg (poly p) u + spectral b hg (poly q) u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [spectral_repr,map_add,lp.coeFn_add,Pi.add_apply,spectral_repr,spectral_repr]
  change ((((p+q).eval (point b hg k)) : ℝ) : ℂ) * _ = _
  rw [Polynomial.eval_add,Complex.ofReal_add,add_mul]
  rfl

theorem times_x (b : Window) (hg : matrixCube G (1/8)) (p : Polynomial ℝ) (u : UnitTorusL2) :
    spectral b hg (poly (p*Polynomial.X)) u = spectral b hg coordinate (spectral b hg (poly p) u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [spectral_repr,spectral_repr,spectral_repr]
  change ((((p*Polynomial.X).eval (point b hg k)) : ℝ) : ℂ) * _ = _
  rw [Polynomial.eval_mul,Polynomial.eval_X,Complex.ofReal_mul,mul_comm
    ((p.eval (point b hg k) : ℝ):ℂ),mul_assoc]
  rfl

theorem joint_poly {A : ℕ → KineticMatrix} (ha : ∀ n, matrixCube (A n) (1/8))
    (hf : Preserves h w (fun n => joint (w n) (ha n) coordinate)) (p : Polynomial ℝ) :
    Preserves h w (fun n => joint (w n) (ha n) (poly p)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    intro x hx
    have he (n : ℕ) : joint (w n) (ha n) (poly (Polynomial.C c)) (x n) = c • x n :=
      Prod.ext (constant _ _ _ _) (constant _ _ _ _)
    simp_rw [he]
    exact hx.smul c
  | add p q hp hq =>
    intro x hx
    have he (n : ℕ) : joint (w n) (ha n) (poly (p+q)) (x n) =
        joint (w n) (ha n) (poly p) (x n) + joint (w n) (ha n) (poly q) (x n) :=
      Prod.ext (plus _ _ _ _ _) (plus _ _ _ _ _)
    simp_rw [he]
    exact (hp _ hx).add (hq _ hx)
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    intro x hx
    have he (k : ℕ) (p : Polynomial ℝ) : joint (w k) (ha k) (poly (p*Polynomial.X)) (x k) =
        joint (w k) (ha k) coordinate (joint (w k) (ha k) (poly p) (x k)) :=
      Prod.ext (times_x _ _ _ _) (times_x _ _ _ _)
    simp_rw [he]
    exact hf _ (ih _ hx)

end Transfer
end Critical.Modes.Anisotropic
