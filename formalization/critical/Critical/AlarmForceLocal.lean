import Critical.AlarmForceCharge
import Critical.AlarmForceMoment

/-! The local cumulant envelopes needed on an actual retained sample.
Every argument is a single matrix element rather than a time derivative. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x b A B κ : ℝ}

def entry (V : Z → UnitTorusOperator) (x : ℝ) (p r : UnitTorus) (z : Z) :=
  ⟪V z (H x p),H x r⟫_ℂ

def col (V : Z → UnitTorusOperator) (x : ℝ) (s : UnitTorus) (z : Z) :=
  ⟪H x s,V z unitVector⟫_ℂ

def row (V : Z → UnitTorusOperator) (x : ℝ) (r : UnitTorus) (z : Z) :=
  ⟪V z unitVector,H x r⟫_ℂ

def probe (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (p : UnitTorus) (z : Z) :=
  evaluation μ V x z p

def mark (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Z) : ℂ :=
  centeredMode μ V z

def ideal (x b : ℝ) (p q : UnitTorus) := (b:ℂ)*bare x p q

def joint (x b : ℝ) (p q r : UnitTorus) := (b:ℂ)*⟪product x p q,H x r⟫_ℂ

structure Local (μ : Measure Z) (V : Z → UnitTorusOperator) (x b A B κ : ℝ) : Prop where
  third : ∀ p q r s, ThirdCharge μ (entry V x p r) (col V x s) (conj ∘ probe μ V x q)
    (A / Real.exp x^10 * loss κ (Real.exp x) p q (r,s))
  outer : ∀ p q r s, FourthCharge μ (entry V x p r) (col V x s) (mark μ V) (conj ∘ probe μ V x q)
    (ideal x b p r) (ideal x b s q) (joint x b p q r) b
    (B / Real.exp x^8 * loss κ (Real.exp x) p q (r,s))
  inner : ∀ p q r s, FourthCharge μ (row V x r) (col V x s) (probe μ V x p) (conj ∘ probe μ V x q)
    (ideal x b p r) (ideal x b s q) (ideal x b q r) (ideal x b s p)
    (B / Real.exp x^8 * loss κ (Real.exp x) p q (r,s))

theorem Inputs.test (h : Inputs V D a x) (u v : UnitTorusL2) :
    ∃ B, CBound (fun z => ⟪V z u,v⟫_ℂ) B := by
  obtain ⟨B,hB⟩ := h.field.bound
  have hm : Measurable (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    (continuous_fst.inner continuous_snd).measurable
  refine ⟨|B| * ‖u‖*‖v‖,hm.comp ((h.measurable u).prodMk measurable_const),by positivity,?_⟩
  intro z
  exact (norm_inner_le_norm (V z u) v).trans (mul_le_mul_of_nonneg_right
    (((V z).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hB z).trans (le_abs_self _))
      (norm_nonneg _))) (norm_nonneg _))

theorem Inputs.column (h : Inputs V D a x) (s : UnitTorus) :
    ∃ B, CBound (col V x s) B := by
  obtain ⟨B,hB⟩ := h.test unitVector (H x s)
  have he : col V x s = fun z => conj ⟪V z unitVector,H x s⟫_ℂ :=
    funext fun _ => (inner_conj_symm _ _).symm
  rw [he]
  exact ⟨B,hB.conjugate⟩

theorem Local.bound (d : Local μ V x b A B κ) (h : Inputs V D a x)
    (h₀ : ∀ p, (∫ z, evaluation μ V x z p ∂μ) = 0)
    {A' B' : ℝ} (hA : 3*A ≤ A') (hB : 5*B ≤ B') :
    Pointwise μ V x b A' B' κ := by
  have hm : (∫ z, mark μ V z ∂μ) = 0 := by
    have he : mark μ V = projected μ V unitVector := funext fun z => (h.field.center_mode μ z).symm
    rw [he,scalar_zero μ h.field]
  have hc (q) : (∫ z, conj (evaluation μ V x z q) ∂μ) = 0 := by
    rw [integral_conj,h₀,map_zero]
  have ht (p q y) : 5*(B / Real.exp x^8 * loss κ (Real.exp x) p q y) ≤
      B' / Real.exp x^8 * loss κ (Real.exp x) p q y := by
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB (by positivity)) (Real.exp_pos _).le
  constructor
  · rintro p q ⟨r,s⟩
    obtain ⟨_,hl⟩ := h.test (H x p) (H x r)
    obtain ⟨_,hr⟩ := h.column s
    obtain ⟨_,hq⟩ := h.point μ q
    refine ((d.third p q r s).bound hl hr hq.conjugate).trans ?_
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) (Real.exp_pos _).le
  · rintro p q ⟨r,s⟩
    obtain ⟨_,hl⟩ := h.test (H x p) (H x r)
    obtain ⟨_,hr⟩ := h.column s
    obtain ⟨_,hq⟩ := h.point μ q
    obtain ⟨_,hu⟩ := h.scalar μ
    have he : edgeWick x b p q (r,s) =
        ideal x b p r * ideal x b s q + joint x b p q r * b := by
      simp only [edgeWick,ideal,joint,line,junction,Complex.ofReal_pow]
      ring
    rw [outerError,he]
    exact ((d.outer p q r s).bound hl hr hu hq.conjugate hm (hc q)).trans (ht _ _ _)
  · rintro p q ⟨r,s⟩
    obtain ⟨_,hl⟩ := h.test unitVector (H x r)
    obtain ⟨_,hr⟩ := h.column s
    obtain ⟨_,hp⟩ := h.point μ p
    obtain ⟨_,hq⟩ := h.point μ q
    have he : both x b p q (r,s) =
        ideal x b p r * ideal x b s q + ideal x b q r * ideal x b s p := by
      simp only [both,ideal,line,Complex.ofReal_pow]
      ring
    rw [midError,he]
    exact ((d.inner p q r s).bound hl hr hp hq.conjugate (h₀ p) (hc q)).trans (ht _ _ _)

end Critical.Shield.Alarm.Mass.Force
