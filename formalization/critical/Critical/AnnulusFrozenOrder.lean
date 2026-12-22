import Critical.AnnulusFrozenChange
import Critical.MaskScores

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenOrderInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

/-- A fixed reference matrix for all physical matrices within δ/256 of I. -/
def matrix (δ : ℝ) : KineticMatrix := (1-δ/64) • (1 : KineticMatrix)

theorem cube (hd : 0 < δ) (hu : δ ≤ 1/8) : matrixCube (matrix δ) (1/8) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [matrix,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [abs_le]
    constructor <;> linarith
  simp [matrix,Matrix.one_apply_ne h]

def fixed (hd : 0 < δ) (hu : δ ≤ 1/8) : HeatSymbol := matrixHeat (matrix δ) (cube hd hu)

theorem freq (hd : 0 < δ) (hu : δ ≤ 1/8) (k : Grid 4) :
    (fixed hd hu).ω k = 1 + (1-δ/64)*frequency k := by
  change 1 + matrixForm (matrix δ) (periodicFrequency 1 k) =
    1 + (1-δ/64)*squareSum (periodicFrequency 1 k)
  rw [← matrixForm_one]
  simp only [matrixForm,matrix,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def Close (δ : ℝ) (a : HeatSymbol) : Prop :=
  ∀ k, |a.ω k - (1+frequency k)| ≤ δ/64 * frequency k

theorem close_matrix {G : KineticMatrix} (hG : matrixCube G (1/8)) (hd : 0 < δ)
    (h : matrixCube G (δ/256)) : Close δ (matrixHeat G hG) := by
  intro k
  rw [show δ/64 = 4*(δ/256) by ring]
  exact h.bound (by positivity) k

/-- A common scalar weight for all frequencies keeps quadratic inputs
quadratic, even outside the neighborhood where the reference is fixed. -/
def pick (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) := Blend.choose hd hu a

theorem pinned (hd : 0 < δ) (hu : δ ≤ 1/8) (h : Close δ a) :
    pick hd hu a = fixed hd hu := by
  suffices hh : (pick hd hu a).ω = (fixed hd hu).ω by
    generalize he : pick hd hu a = u at *
    generalize hj : fixed hd hu = v at *
    cases u; cases v
    simp only at hh
    cases hh
    rfl
  funext k
  rw [freq]
  exact Blend.locked hd hu h k

theorem sector (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) (k : Grid 4) :
    (1-δ/32)*a.ω k ≤ (pick hd hu a).ω k ∧ (pick hd hu a).ω k ≤ a.ω k :=
  Blend.sector hd hu a k

theorem realization (hd : 0 < δ) (hu : δ ≤ 1/8)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) :
    ∃ H, ∃ hH : matrixCube H (1/8), pick hd hu (matrixHeat G hG) = matrixHeat H hH :=
  Blend.matrix hd hu hG

def Above (a b : HeatSymbol) : Prop := ∀ k, b.ω k ≤ a.ω k

theorem above (hd : 0 < δ) (hu : δ ≤ 1/8) (a : HeatSymbol) :
    Above a (pick hd hu a) := fun k => (sector hd hu a k).2

theorem Above.level (h : Above a b) (ht : 0 < t) (F : Screen.Form) (u : UnitTorusDomain) :
    Screen.level a F t u ≤ Screen.level b F t u := by
  refine add_le_add le_rfl (hasSum_le (fun k => ?_)
    (Screen.corr_sum a ht u) (Screen.corr_sum b ht u))
  exact mul_le_mul_of_nonneg_right (Screen.corr_antitone ht (b.pos k) (h k)) (sq_nonneg _)

theorem Above.lower (h : Above a b) (ht : 0 < t) {F : Screen.Form}
    (hg : Screen.Lower a F t δ) : Screen.Lower b F t δ :=
  fun u => (hg u).trans (h.level ht F u)

end Critical.Shield.Frozen

