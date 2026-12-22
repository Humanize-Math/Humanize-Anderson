import Critical.StripCompared

/-! A closed cap up to an intermediate radius, tested on both copies
of every face. The strict cap required by the stopping rule is larger. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

def Through (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (y R : ℝ) :=
  ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, t ≤ y → |heightAt a P i t| ≤ 5*R*a.i.variance

structure Face (a : Course (Space Ω) m) (y : ℝ) (i : ℕ) : Prop where
  bound : i ≤ a.r.k
  inside : y ∈ a.r.arc i

theorem Through.near (h : Through a P y R) (hR : 0 < R) (hA : 6*R ≤ A)
    (hj : Face a y j) :
    nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j y := by
  have he (l) (hl : l ≤ a.r.k) (t) (ht : t ∈ a.r.arc l) (hy : t ≤ y) :=
    (h l hl t ht hy).trans_lt
      (mul_lt_mul_of_pos_right (show 5*R < A by linarith) a.i.variance_pos)
  refine ⟨?_,fun t ht hx => he j hj.bound t ht hx.le,
    (he j hj.bound y hj.inside le_rfl).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  intro l hl t ht
  exact he l (hl.le.trans hj.bound) t ht (ht.2.trans ((a.r.logPoint_mono hl).trans hj.inside.1))

def Reliable (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (A : ℝ) :=
  Tie a P ∧ ∀ j ≤ a.r.k, withinCap a P (A*a.i.variance) j → priorSafe a P j

theorem Reliable.shift (h : Reliable a P A) (hs : Through a P y R)
    (hR : 0 < R) (hA : 6*R ≤ A) (hi : Face a y i) (hj : Face a y j) :
    |heightAt a P i y - heightAt a P j y| ≤ a.i.variance := by
  rcases le_total j i with he|he
  · exact h.1 i hi.bound (h.2 i hi.bound (hs.near hR hA hi).1) j he y hj.inside hi.inside
  rw [abs_sub_comm]
  exact h.1 j hj.bound (h.2 j hj.bound (hs.near hR hA hj).1) i he y hi.inside hj.inside

theorem Through.later (h : Through a P y R) (hR : 0 < R) (hA : 6*R ≤ A)
    (he : y < a.r.logPoint a.r.k) (hs : Stop a P (A*a.i.variance) j x) : y < x := by
  rcases hs.bound.eq_or_lt with rfl|hj
  · exact he.trans_le hs.inside.1
  by_contra! hle
  have hh := (hs.exit hj).trans (h j hs.bound x hs.inside hle)
  exact (not_lt.mpr hh) (mul_lt_mul_of_pos_right (by linarith) a.i.variance_pos)

theorem Reliable.transfer (h : Reliable a P A) (hs : Through a P y R)
    (hR : 40 ≤ R) (hA : 6*R ≤ A) (he : y < a.r.logPoint a.r.k)
    (hi : Face a y i) (u : ℝ) (d : Cap.Hold R u (heightAt a P i y) a.i.variance)
    (hd : d.a₁ = heightAt a P i y) :
    Nonempty (Transfer a P R A u y) := by
  have hp : 0 < R := by linarith
  refine ⟨⟨_,d,hd,?_,?_⟩⟩
  · intro j x ht _ hx
    exact (not_lt.mpr hx (hs.later hp hA he ht)).elim
  intro j x ht _ l hl hy _
  exact (h.shift hs hp hA ⟨hl.trans ht.bound,hy⟩ hi).trans
    (le_mul_of_one_le_left a.i.variance_pos.le (by linarith))

end Critical.Shield.Method.MeanPath
