import Critical.TensorMatrix

/-! No smallness hypothesis. The Rayleigh quotient on the real unit
sphere controls both the symbol ratio and its reciprocal. -/
noncomputable section
namespace Critical.VaryPositive
open PAM4D FixedMass Modes
open scoped FixedMass
local instance positiveFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

/-- Strict positivity of the real quadratic form and symmetry.
The condition does not prescribe an ellipticity constant. -/
def Positive (G : KineticMatrix) : Prop :=
  (∀ i j, G i j = G j i) ∧ ∀ x : PAM4D.Coordinates 4, x ≠ 0 → 0 < matrixForm G x

theorem form_positive {G : KineticMatrix} (h : Positive G)
    {x : PAM4D.Coordinates 4} (hx : x ≠ 0) : 0 < matrixForm G x := h.2 x hx

theorem form_smul (G : KineticMatrix) (r : ℝ) (x : PAM4D.Coordinates 4) :
    matrixForm G (r • x) = r^2 * matrixForm G x := by
  simp only [matrixForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_comparable {G : KineticMatrix} (h : Positive G) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ ∀ x : PAM4D.Coordinates 4,
      a * squareSum x ≤ matrixForm G x ∧ matrixForm G x ≤ b * squareSum x := by
  let S := Metric.sphere (0 : PAM4D.Coordinates 4) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have normalize (x : PAM4D.Coordinates 4) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have he : S.Nonempty := ⟨_, normalize 1 one_ne_zero⟩
  have hn {x : PAM4D.Coordinates 4} (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at hx
  have hs {x : PAM4D.Coordinates 4} (hx : x ≠ 0) : 0 < squareSum x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hh : 0 < (x i)^2 := sq_pos_of_ne_zero hi
    exact hh.trans_le (Finset.single_le_sum (f := fun j => (x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _))
  let r (x : PAM4D.Coordinates 4) := matrixForm G x / squareSum x
  have hr : ContinuousOn r S := by
    apply ContinuousOn.div
    · unfold matrixForm; fun_prop
    · unfold squareSum; fun_prop
    · exact fun _ hx => (hs (hn hx)).ne'
  obtain ⟨x₀,h₀,hm⟩ := hS.exists_isMinOn he hr
  obtain ⟨x₁,h₁,hM⟩ := hS.exists_isMaxOn he hr
  have hp := div_pos (form_positive h (hn h₀)) (hs (hn h₀))
  refine ⟨min (r x₀) 1,max (r x₁) 1,lt_min hp zero_lt_one,min_le_right _ _,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,matrixForm,squareSum]
  have hq : r (‖x‖⁻¹ • x) = r x := by
    unfold r
    rw [form_smul,squareSum_smul,mul_div_mul_left _ _ (by have := norm_pos_iff.mpr hx; positivity)]
  have hh : r x₀ ≤ r x := (hm (normalize x hx)).trans_eq hq
  have hu : r x ≤ r x₁ := hq.ge.trans (hM (normalize x hx))
  exact ⟨(le_div_iff₀ (hs hx)).mp ((min_le_left _ _).trans hh),
    (div_le_iff₀ (hs hx)).mp (hu.trans (le_max_left _ _))⟩

structure Bounds (ω : Grid 4 → ℝ) where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 1 ≤ b
  low : ∀ k, 1 ≤ ω k
  ratio : ∀ k, a ≤ ω k / massiveFrequency 1 k ∧ ω k / massiveFrequency 1 k ≤ b

theorem symbol_bounds {G : KineticMatrix} (h : Positive G) :
    Nonempty (Bounds (matrixSymbol G)) := by
  obtain ⟨a,b,ha,ha',hb,hq⟩ := form_comparable h
  refine ⟨⟨a,b,ha,hb,?_,?_⟩⟩
  · intro k
    exact le_add_of_nonneg_right ((mul_nonneg ha.le (squareSum_nonneg _)).trans (hq _).1)
  · intro k
    obtain ⟨hl,hu⟩ := hq (periodicFrequency 1 k)
    rw [le_div_iff₀ (massiveFrequency_pos zero_lt_one k),div_le_iff₀ (massiveFrequency_pos zero_lt_one k)]
    unfold matrixSymbol massiveFrequency
    constructor <;> linarith only [hl,hu,ha',hb]

end Critical.VaryPositive
