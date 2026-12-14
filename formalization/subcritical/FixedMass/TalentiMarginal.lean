import FixedMass.TalentiCube
import FixedMass.TalentiLine

/-! Marginals of positive continuous densities on compact boxes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

variable {n : ℕ} {R S : ℝ}

def talCons (t : ℝ) (x : Coordinates n) : Coordinates (n+1) :=
  Fin.cons (α := fun _ ↦ ℝ) t x

def talTail (x : Coordinates (n+1)) : Coordinates n := fun i ↦ x i.succ

@[simp] theorem talCons_zero (t : ℝ) (x : Coordinates n) : talCons t x 0 = t := by
  simp [talCons]

@[simp] theorem talCons_succ (t : ℝ) (x : Coordinates n) (i : Fin n) :
    talCons t x i.succ = x i := by simp [talCons]

@[simp] theorem talTail_cons (t : ℝ) (x : Coordinates n) : talTail (talCons t x) = x :=
  funext fun _ ↦ talCons_succ ..

@[simp] theorem talCons_tail (x : Coordinates (n+1)) : talCons (x 0) (talTail x) = x := by
  funext j
  cases j using Fin.cases <;> simp [talTail]

@[simp] theorem talTail_update_zero (x : Coordinates (n+1)) (t : ℝ) :
    talTail (update x 0 t) = talTail x := by
  funext j
  simp [talTail]

@[simp] theorem talTail_update_succ (x : Coordinates (n+1)) (i : Fin n) (t : ℝ) :
    talTail (update x i.succ t) = update (talTail x) i t := by
  funext j
  by_cases h : j = i
  · subst j; simp [talTail]
  · simp [talTail,h]

theorem continuous_talTail : Continuous (talTail (n := n)) :=
  continuous_pi fun i ↦ continuous_apply i.succ

theorem continuous_talCons {X : Type*} [TopologicalSpace X] {t : X → ℝ} {x : X → Coordinates n}
    (ht : Continuous t) (hx : Continuous x) : Continuous (fun p ↦ talCons (t p) (x p)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [talCons_zero] using ht
  | succ j => simpa only [talCons_succ] using (continuous_apply j).comp hx

def talMarg (R : ℝ) (f : Coordinates (n+1) → ℝ) (x : Coordinates n) : ℝ :=
  ∫ t, f (talCons t x) ∂talentiLineMeasure R

theorem continuous_talMarg (hR : 0 < R) {f : Coordinates (n+1) → ℝ} (hf : Continuous f) :
    Continuous (talMarg R f) :=
  talentiLineIntegral_continuous hR (fun p : Coordinates n × ℝ ↦ f (talCons p.2 p.1))
    (hf.comp (continuous_talCons continuous_snd continuous_fst))

theorem talMarg_pos (hR : 0 < R) {f : Coordinates (n+1) → ℝ} (hf : Continuous f)
    (hf' : ∀ x, 0 < f x) (x : Coordinates n) : 0 < talMarg R f x :=
  talentiLineIntegral_pos hR (fun p : Coordinates n × ℝ ↦ f (talCons p.2 p.1))
    (hf.comp (continuous_talCons continuous_snd continuous_fst)) (fun _ ↦ hf' _) x

theorem talentiCube_marginal (R : ℝ) {f : Coordinates (n+1) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂talentiCube (n+1) R) = ∫ y, talMarg R f y ∂talentiCube n R := by
  simpa only [Fin.insertNth_zero',talCons,talMarg] using talentiCube_slice R 0 f hf

/-- Both transformation laws are kept. The product involves only the
diagonal derivatives. There is no assumption of transverse differentiability. -/
structure TalentiTransport (R S : ℝ) (f g : Coordinates n → ℝ) where
  T : Coordinates n → Coordinates n
  D : Fin n → Coordinates n → ℝ
  cont : Continuous T
  diag : ∀ i, TalentiDiagonal R S i (fun x ↦ T x i) (D i)
  jac : ∀ x, (∏ i, D i x) =
    ((∫ y, g y ∂talentiCube n S) / (∫ z, f z ∂talentiCube n R)) * f x / g (T x)
  transport : ∀ H : Coordinates n → ℝ, Continuous H →
    (∫ x, H (T x) * f x ∂talentiCube n R) =
      ((∫ x, f x ∂talentiCube n R) / (∫ y, g y ∂talentiCube n S)) *
        ∫ y, H y * g y ∂talentiCube n S

end FixedMass
