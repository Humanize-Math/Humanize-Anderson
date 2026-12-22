import PaperAlignment.KineticJointCore

/-! Resolvent multipliers for the physical and isotropic charts. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionResolventUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


namespace Transfer
variable {B : KineticMatrix} (h : B.det ≠ 0) (w : ℕ → Window)



variable {G : KineticMatrix}
theorem cube_one : matrixCube 1 (1/8) := by
  intro i j
  rw [sub_self,abs_zero]
  norm_num

def rate (b : Window) (G : KineticMatrix) (k : Grid 4) :=
  b.t * matrixSymbol G k

theorem rate_pos (b : Window) (hg : matrixCube G (1/8)) (k : Grid 4) :
    0 < rate b G k := mul_pos b.pos ((matrixHeat G hg).pos k)

theorem rate_eq (b : Window) (G : KineticMatrix) (k : Grid 4) :
    rate b G k = b.t + matrixForm G (periodicFrequency b.L k) := by
  rw [rate,matrixSymbol,mul_add,mul_one]
  congr 1
  simp only [matrixForm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [periodicFrequency,gridPoint,div_one,← b.inv_sq]
  field_simp [b.lpos.ne']
  all_goals ring_nf
  all_goals simp

def point (b : Window) (hg : matrixCube G (1/8)) (k : Grid 4) : RareHeatInterval :=
  ⟨(1 + rate b G k)⁻¹, inv_nonneg.mpr (add_nonneg zero_le_one (rate_pos b hg k).le),
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (rate_pos b hg k).le)⟩

def spectral (b : Window) (hg : matrixCube G (1/8)) (F : C(RareHeatInterval,ℝ)) :
    UnitTorusOperator :=
  torusFourierMultiplier (fun k => (F (point b hg k) : ℂ))
    (norm_nonneg F) (fun k => by rw [Complex.norm_real]; exact F.norm_coe_le_norm _)

theorem spectral_repr (b : Window) (hg : matrixCube G (1/8)) (F : C(RareHeatInterval,ℝ))
    (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (spectral b hg F u) k =
      (F (point b hg k) : ℂ)*(torusOperatorFourierBasis 1).repr u k :=
  torusFourierMultiplier_repr _ _ _ _ _

def coordinate : C(RareHeatInterval,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

theorem resolvent_bound (b : Window) (hg : matrixCube G (1/8)) (u : UnitTorusL2) :
    ‖spectral b hg coordinate u‖ ≤ ‖u‖ := by
  have hc : ‖coordinate‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun p => ?_
    exact (Real.norm_of_nonneg p.property.1).trans_le p.property.2
  have he : ‖spectral b hg coordinate‖ ≤ ‖coordinate‖ := torusFourierMultiplier_norm_le _ _ _
  exact ((spectral b hg coordinate).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (he.trans hc))

def both (P Q : UnitTorusOperator) : Action :=
  (P.restrictScalars ℝ).prodMap (Q.restrictScalars ℝ)

def joint (b : Window) (hg : matrixCube G (1/8)) (F : C(RareHeatInterval,ℝ)) : Action :=
  both (spectral b hg F) (spectral b cube_one F)

theorem joint_bound (b : Window) (hg : matrixCube G (1/8)) (z : Pair) :
    ‖joint b hg coordinate z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (resolvent_bound b hg z.1) (resolvent_bound b cube_one z.2)

end Transfer
end Critical.Modes.Anisotropic
