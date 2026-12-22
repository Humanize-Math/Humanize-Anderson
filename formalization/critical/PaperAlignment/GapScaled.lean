import PaperAlignment.GapPhysical

/-! Coordinate directions at scale w and the dimensionless
versions of both differentiated kernels in T:defR and T:gap. -/
noncomputable section
namespace Critical.Shield.Endpoint
open MeasureTheory Filter Set FixedMass PAM4D
open scoped NNReal Topology FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {w δ B : ℝ} {k : ℕ} {A : ℝ → UnitTorusOperator → Prop}

def coord (w : ℝ) (i : Fin 4) : ℝ →+ UnitTorus where
  toFun t j := if j = i then ((w*t : ℝ) : AddCircle (1:ℝ)) else 0
  map_zero' := by
    funext j
    simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, mul_add]
    by_cases h : j = i
    · simp only [if_pos h]
      rfl
    simp only [if_neg h,zero_add]

theorem coord_le (hw : 0 < w) (i : Fin 4) (t : ℝ) :
    dist (coord w i t) 0 ≤ w*|t| := by
  rw [dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ w*|t|)).mpr
  intro j
  change ‖if j = i then ((w*t:ℝ) : AddCircle (1:ℝ)) else 0‖ ≤ _
  by_cases hh : j = i
  · rw [if_pos hh,show w*|t| = |w*t| by rw [abs_mul,abs_of_pos hw]]
    rcases le_total |w*t| (|(1:ℝ)|/2) with h|h
    · exact ((AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 h).le
    exact (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero).trans h
  rw [if_neg hh,norm_zero]
  positivity

def xAxis (hw : 0 < w) (i : Fin 4) : Axis w where
  shift := (coord w i).prod 0
  fst := coord_le hw i
  snd := fun t => by
    change dist (0 : UnitTorus) 0 ≤ _
    rw [dist_self]
    positivity

def yAxis (hw : 0 < w) (i : Fin 4) : Axis w where
  shift := (0 : ℝ →+ UnitTorus).prod (coord w i)
  fst := fun t => by
    change dist (0 : UnitTorus) 0 ≤ _
    rw [dist_self]
    positivity
  snd := coord_le hw i

theorem mixed_smul (c : ℝ) (u : ℕ → Axis w) (F : Pair → ℂ) (n : ℕ) :
    mixed u (c • F) n = c • mixed u F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mixed,ih,mixed]
    funext p
    exact deriv_const_smul' c (f := line (u n) (mixed u F n) p) (x := 0)

def Dimensionless (A : ℝ → UnitTorusOperator → Prop) (k : ℕ) : Prop :=
  ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1/8 → ∀ n : ℕ, ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ V, A w V → ∀ u : ℕ → Axis w,
    let F := w^k • physicalHeatSmoothedKernel (mul_pos hσ (sq_pos_of_pos hw)) V
    Decays w (mixed u F n) D b ∧
    ∀ (p : Pair) (x : ℝ), HasDerivAt (line (u n) (mixed u F n) p)
      (mixed u F (n+1) ((u n).shift x+p)) x

theorem Estimates.scaled (h : Estimates A k) : Dimensionless A k := by
  intro σ hσ hu n
  obtain ⟨C,b,hC,hb,hh⟩ := h hσ hu n
  refine ⟨C,b,hC,hb,?_⟩
  intro w hw hw' V hV u F
  have he := hh hw hw' V hV u
  unfold F
  rw [mixed_smul,mixed_smul]
  constructor
  · intro p
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hw k)]
    exact (mul_le_mul_of_nonneg_left (he.1 p) (pow_nonneg hw.le k)).trans_eq (by field_simp)
  · intro p x
    exact (he.2 p x).const_smul (w^k)

theorem gap_endpoints (hd : 0 < δ) (hb : 0 ≤ B) :
    Dimensionless (Admissible δ B false) 6 ∧ Dimensionless (Admissible δ B true) 4 :=
  ⟨Estimates.scaled (kernel_derivatives hd hb).1,Estimates.scaled (kernel_derivatives hd hb).2⟩

#print axioms gap_endpoints

end Critical.Shield.Endpoint