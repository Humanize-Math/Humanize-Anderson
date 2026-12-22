import Critical.AlarmColumnFubini
import Critical.AlarmColumnIsolate

/-! Local point moments for the difference between two screened
columns. The small parameter is the first absolute moment of the
change, without a uniform smallness assumption on each sample. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate
local instance colNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {M K A B : ℝ} {X Y U V : Z → ℂ}

structure ChangeBound (μ : Measure Z) (X U : Z → ℂ) (M A : ℝ) : Prop where
  x : CBound X M
  u : CBound U M
  small : (∫ z, ‖X z-U z‖ ∂μ) ≤ A

namespace ChangeBound
variable (h : ChangeBound μ X U M A) (g : ChangeBound μ Y V K B)

include h

omit [IsProbabilityMeasure μ] in
theorem conjugate : ChangeBound μ (fun z => conj (X z)) (fun z => conj (U z)) M A := by
  refine ⟨h.x.conjugate,h.u.conjugate,?_⟩
  simp_rw [← map_sub,Complex.norm_conj]
  exact h.small

theorem integral_le : ‖(∫ z, X z ∂μ) - ∫ z, U z ∂μ‖ ≤ A := by
  rw [← integral_sub h.x.integrable h.u.integrable]
  exact (norm_integral_le_integral_norm _).trans h.small

include g in
theorem product : ChangeBound μ (fun z => X z * Y z) (fun z => U z * V z)
    (M*K) (A*K+M*B) := by
  refine ⟨h.x.product g.x,h.u.product g.u,?_⟩
  have hi := ((h.x.integrable (μ := μ)).sub h.u.integrable).norm.mul_const K
  have hj := ((g.x.integrable (μ := μ)).sub g.u.integrable).norm.const_mul M
  have hu := (h.x.product g.x).integrable (μ := μ)
  have hv := (h.u.product g.u).integrable (μ := μ)
  refine (integral_mono (hu.sub hv).norm (hi.add hj) ?_).trans ?_
  · intro z
    change ‖X z * Y z - U z * V z‖ ≤ _
    rw [show X z * Y z - U z * V z = (X z - U z) * Y z + U z * (Y z - V z) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.x.size _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.u.size _) (norm_nonneg _)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_mul_const,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h.small g.x.nonneg)
      (mul_le_mul_of_nonneg_left g.small h.x.nonneg)

end ChangeBound

variable {F G : Z → UnitTorus → ℂ}

structure ColumnMix (μ : Measure Z) (F : Z → UnitTorus → ℂ) (M E D α w : ℝ) : Prop where
  size : ∀ p, CBound (fun z => F z p) M
  data : ∀ p q r : UnitTorus, ∀ R : ℝ, D*w ≤ R → R ≤ dist p q → R ≤ dist p r →
    SeparatedPoint μ (fun z => F z p) (fun z => F z q) (fun z => F z r)
      M (E * Real.exp (-(α * (R/w))))

namespace ColumnMix
variable {E D α w : ℝ} (h : ColumnMix μ F M E D α w)
include h

theorem pair_far (p q : UnitTorus) (hD : D*w ≤ dist p q) :
    ‖pairValue μ F p q‖ ≤ 3*M*(E * Real.exp (-(α * (dist p q/w)))) :=
  (h.data p q q _ hD le_rfl le_rfl).pair

theorem cubic_far (p q r : UnitTorus) {R : ℝ} (hD : D*w ≤ R) (he : 4*R ≤ dist p q + dist r p) :
    ‖tripleValue μ F p q r‖ ≤ 4*M^2*(E * Real.exp (-(α * (R/w)))) := by
  rcases isolate_three p q r he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hh := (h.data p q r R hD h₁ h₂).right
    simpa only [tripleValue,mul_comm,mul_left_comm,mul_assoc] using hh
  · have hh := (h.data q p r R hD h₁ h₂).left
    simpa only [tripleValue,mul_comm,mul_left_comm,mul_assoc] using hh
  · have hh := (h.data r q p R hD h₂ h₁).right
    simpa only [tripleValue,mul_comm,mul_left_comm,mul_assoc] using hh

variable (g : ColumnMix μ G M E D α w) (hs : ∀ p, (∫ z, ‖F z p-G z p‖ ∂μ) ≤ A)
include g hs

omit [IsProbabilityMeasure μ] in
theorem change (p : UnitTorus) : ChangeBound μ (fun z => F z p) (fun z => G z p) M A :=
  ⟨h.size p,g.size p,hs p⟩

theorem pair_near (p q : UnitTorus) :
    ‖pairValue μ F p q - pairValue μ G p q‖ ≤ 2*M*A :=
  (((h.change g hs p).product (h.change g hs q).conjugate).integral_le).trans_eq (by ring)

theorem cubic_near (p q r : UnitTorus) :
    ‖tripleValue μ F p q r - tripleValue μ G p q r‖ ≤ 3*M^2*A :=
  (((h.change g hs r).product ((h.change g hs p).product
    (h.change g hs q).conjugate)).integral_le).trans_eq (by ring)

end ColumnMix
end Critical.Shield.Alarm.Mass
