import Critical.ResetRolling
import Critical.RollingGate

/-! On an incoming strip use a cap on the left faces only up to the
current point. There is slack for a one-sided physical approximation. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

variable {A R t : ℝ} {b : Course (Space Ω) m}

def PrefixCap (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (i : ℕ) (t R : ℝ) :=
  ∀ j ≤ i, ∀ u ∈ a.r.arc j, u ≤ t →
    |heightAt a P j u| ≤ (11*R/2)*a.i.variance

def StrictPrefix (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (i : ℕ) (t A : ℝ) :=
  ∀ j ≤ i, ∀ u ∈ a.r.arc j, u ≤ t →
    |heightAt a P j u| < A*a.i.variance

theorem PrefixCap.strict (h : PrefixCap a P i t R) (hr : 0 < R) (ha : 6*R ≤ A) :
    StrictPrefix a P i t A :=
  fun j hj u hu ht => (h j hj u hu ht).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hr,ha]) a.i.variance_pos)

theorem StrictPrefix.near (h : StrictPrefix a P i t A) (hf : Face a t i) :
    nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) i t := by
  refine ⟨?_,fun u hu ht => h i le_rfl u hu ht.le,
    (h i le_rfl t hf.inside le_rfl).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  intro l hl u hu
  exact h l hl.le u hu (hu.2.trans ((a.r.logPoint_mono hl).trans hf.inside.1))

theorem StrictPrefix.transfer (h : StrictPrefix a P i t A) (he : Sync a b)
    (ha : Face a t i) (hb : Face b t i) (ht : ∀ l ≤ i, a.r.t l = b.r.t l) : StrictPrefix b P i t A := by
  intro j hj v hv hv'
  have ee : ∀ l ≤ j, a.r.t l = b.r.t l := fun l hl => ht l (hl.trans hj)
  have heq : heightAt a P j v = heightAt b P j v := by
    unfold heightAt courseField
    rw [he.symbol,he.phase j ee]
  rw [← heq,← he.input]
  have hh (l) (hl : l ≤ i) : a.r.logPoint l = b.r.logPoint l := by
    rw [Mesh.logPoint,Mesh.logPoint,min_eq_left (hl.trans ha.bound),
      min_eq_left (hl.trans hb.bound),ht l hl]
  refine h j hj v ⟨(hh j hj).le.trans hv.1,?_⟩ hv'
  rcases hj.eq_or_lt with rfl|hl
  · exact hv'.trans ha.inside.2
  exact hv.2.trans_eq (hh _ hl).symm

end Critical.Shield.Reset
