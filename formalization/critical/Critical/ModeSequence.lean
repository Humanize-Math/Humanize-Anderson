import Critical.ModePick
import Critical.Deflation

/-! Successive measurable choices in decreasing order of the positive
eigenvalues of a compact injective inverse. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped InnerProductSpace FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def deflate (T : Operator) : ℕ → Operator
  | 0 => T
  | i+1 => dropMode (deflate T i) (pick (deflate T i))

def vector (T : Operator) (i : ℕ) := pick (deflate T i)
def value (T : Operator) (i : ℕ) := ‖deflate T i‖

structure Source (T : Operator) : Prop where
  positive : T.IsPositive
  compact : IsCompactOperator T
  injective : Function.Injective T

variable {T : Operator}

theorem agrees (T : Operator) (i : ℕ) (u : UnitTorusL2)
    (hu : ∀ j < i, ⟪vector T j,u⟫_ℂ = 0) : deflate T i u = T u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (dropMode_orthogonal (deflate T i) (hu i (Nat.lt_succ_self _))).trans
      (ih fun j hj => hu j (Nat.lt_succ_of_lt hj))

namespace Source
variable (h : Source T)
include h

theorem good (i : ℕ) : Good (deflate T i) := by
  have hn := nonzero_of_finite_aux h.injective (vector T) i (agrees T i)
  induction i with
  | zero => exact ⟨h.positive,h.compact,hn⟩
  | succ i ih =>
    have hh := ih (nonzero_of_finite_aux h.injective (vector T) i (agrees T i))
    exact ⟨dropMode_positive hh.positive hh.unit hh.eigen,dropMode_compact hh.compact _,hn⟩

theorem pos (i : ℕ) : 0 < value T i := norm_pos_iff.mpr (h.good i).ne

theorem unit (i : ℕ) : ‖vector T i‖ = 1 := (h.good i).unit

theorem perpendicular (i : ℕ) (u : UnitTorusL2) (hu : deflate T i u = 0) :
    ⟪u,vector T i⟫_ℂ = 0 := by
  have he := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (h.good i).positive.isSelfAdjoint).apply_clm u (vector T i)
  have he' : deflate T i (vector T i) = (value T i:ℂ) • vector T i := (h.good i).eigen
  rw [hu,inner_zero_left,he',inner_smul_right] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Complex.ofReal_ne_zero.mpr (h.pos i).ne')

theorem removed (i j : ℕ) (hj : j < i) : deflate T i (vector T j) = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with he | he
    · subst j
      exact dropMode_kill (h.unit i) (h.good i).eigen
    have hu := ih he
    have hp : ⟪vector T i,vector T j⟫_ℂ = 0 := by
      rw [← inner_conj_symm,h.perpendicular _ _ hu,map_zero]
    exact (dropMode_orthogonal _ hp).trans hu

theorem orthogonal {j i : ℕ} (hj : j < i) : ⟪vector T j,vector T i⟫_ℂ = 0 :=
  h.perpendicular i _ (h.removed i j hj)

theorem ortho : Orthonormal ℂ (vector T) := by
  refine ⟨h.unit,fun {i j} hij => ?_⟩
  rcases lt_or_gt_of_ne hij with he|he
  · exact h.orthogonal he
  · rw [← inner_conj_symm,h.orthogonal he,map_zero]

theorem eigen (i : ℕ) : T (vector T i) = (value T i:ℂ) • vector T i :=
  (agrees T i _ (fun _ hj => h.orthogonal hj)).symm.trans (h.good i).eigen

omit h in
theorem bound (T : Operator) (i : ℕ) (u : UnitTorusL2)
    (hu : ∀ j < i, ⟪vector T j,u⟫_ℂ = 0) : ‖T u‖ ≤ value T i * ‖u‖ :=
  (congrArg norm (agrees T i u hu)).symm.trans_le ((deflate T i).le_opNorm _)

theorem decreasing : Antitone (value T) := by
  intro i j hij
  have he := bound T i (vector T j) (fun k hk => h.orthogonal (hk.trans_le hij))
  rwa [h.eigen j,norm_smul,Complex.norm_real,Real.norm_of_nonneg (h.pos j).le,
    h.unit j,mul_one,mul_one] at he

end Source

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Operator}

theorem measurable_deflate (ha : Measurable A) (h : ∀ ω, Source (A ω)) (i : ℕ) :
    Measurable (fun ω => deflate (A ω) i) := by
  induction i with
  | zero => exact ha
  | succ i ih => exact dropMode_measurable ih (measurable_pick ih fun ω => (h ω).good i)

theorem measurable_vector (ha : Measurable A) (h : ∀ ω, Source (A ω)) (i : ℕ) :
    Measurable (fun ω => vector (A ω) i) :=
  measurable_pick (measurable_deflate ha h i) fun ω => (h ω).good i

theorem measurable_value (ha : Measurable A) (h : ∀ ω, Source (A ω)) (i : ℕ) :
    Measurable (fun ω => value (A ω) i) := (measurable_deflate ha h i).norm

end Critical.Modes
