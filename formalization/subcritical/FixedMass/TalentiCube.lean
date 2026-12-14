import FixedMass.TalentiCore

/-! Slicing Lebesgue measure on the box for triangular rearrangement. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

def talentiBox (n : ℕ) (R : ℝ) : Set (Coordinates n) :=
  univ.pi (fun _ ↦ talentiSeg R)

def talentiCube (n : ℕ) (R : ℝ) : Measure (Coordinates n) :=
  volume.restrict (talentiBox n R)

theorem talentiBox_compact (n : ℕ) (R : ℝ) : IsCompact (talentiBox n R) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

instance talentiCube_finite (n : ℕ) (R : ℝ) : IsFiniteMeasure (talentiCube n R) :=
  ⟨by rw [talentiCube, Measure.restrict_apply_univ]; exact (talentiBox_compact n R).measure_lt_top⟩

theorem talentiCube_integrable {n : ℕ} (R : ℝ) {f : Coordinates n → ℝ} (hf : Continuous f) :
    Integrable f (talentiCube n R) :=
  hf.continuousOn.integrableOn_compact (talentiBox_compact n R)

theorem talentiCube_pi (n : ℕ) (R : ℝ) :
    talentiCube n R = Measure.pi (fun _ : Fin n ↦ talentiLineMeasure R) := by
  rw [talentiCube,talentiBox,volume_pi,Measure.restrict_pi_pi]
  rfl

theorem talentiCube_integral_pos {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : Coordinates n → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂talentiCube n R := by
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le)
    (talentiCube_integrable R hf)).mpr
  rw [show Function.support f = univ from eq_univ_of_forall (fun x ↦ (hp x).ne'),
    talentiCube,Measure.restrict_apply_univ,talentiBox,volume_pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  apply ne_of_gt
  rw [talentiSeg, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

theorem talentiCube_slice {n : ℕ} (R : ℝ) (i : Fin (n+1))
    (f : Coordinates (n+1) → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂talentiCube (n+1) R) =
      ∫ y, ∫ t, f (i.insertNth (α := fun _ ↦ ℝ) t y) ∂talentiLineMeasure R ∂talentiCube n R := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm
  letI : IsFiniteMeasure (talentiLineMeasure R) := by
    unfold talentiLineMeasure talentiSeg
    infer_instance
  have he : MeasurePreserving e ((talentiLineMeasure R).prod (talentiCube n R)) (talentiCube (n+1) R) := by
    rw [talentiCube_pi,talentiCube_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ talentiLineMeasure R) i).symm
  have hInt : Integrable (fun z ↦ f (e z)) ((talentiLineMeasure R).prod (talentiCube n R)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (talentiCube_integrable R hf)
  rw [← he.integral_comp' f,integral_prod_symm _ hInt]
  rfl

def talentiV (u : Coordinates 4 → ℝ) (a : ℝ) (x : Coordinates 4) : ℝ :=
  Real.sqrt ((u x)^2 + a^2)

def talentiPartial (u : Coordinates 4 → ℝ) (i : Fin 4) (x : Coordinates 4) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

structure TalentiDiagonal {n : ℕ} (R S : ℝ) (i : Fin n)
    (T D : Coordinates n → ℝ) : Prop where
  cont : Continuous T
  contD : Continuous D
  pos : ∀ x, 0 < D x
  left : ∀ x, T (update x i (-R)) = -S
  right : ∀ x, T (update x i R) = S
  deriv : ∀ x t, t ∈ Ioo (-R) R → HasDerivAt (fun z ↦ T (update x i z)) (D (update x i t)) t

def TalentiBoxBound : Prop :=
  ∀ {R S a : ℝ}, 0 < R → 0 < S → 0 < a → ∀ {u : Coordinates 4 → ℝ},
    ContDiff ℝ (⊤ : ℕ∞) u → (∀ x, R ≤ ‖x‖ → u x = 0) →
    let A := ∫ x, talentiV u a x ^ 4 ∂talentiCube 4 R
    let B := ∫ y, (talentiWeight y ^ 4)⁻¹ ∂talentiCube 4 S
    let J := ∫ y, (talentiWeight y ^ 3)⁻¹ ∂talentiCube 4 S
    let r := Real.sqrt (Real.sqrt (B / A))
    4 * r^2 * (A/B * (J + 3*B)) ≤
      32*r*S*a^3*(∫ _ : Coordinates 3, (1:ℝ) ∂talentiCube 3 R) + 3 * gradientEnergy4 (talentiPartial u)

end FixedMass
