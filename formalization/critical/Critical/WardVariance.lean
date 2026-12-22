import Critical.WardCorr

/-! The covariance calculation leaves a single square of the
cubic correction, with a bound independent of its cross term. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B C D : Ω → ℂ} {a b c d e g q r : ℝ}

def linearPair (q r : ℝ) (A B : Ω → ℂ) (x : Ω) := (q:ℂ)*A x+(r:ℂ)*B x

theorem Corr.combine (h : Corr μ C A a) (k : Corr μ C B b) (q r : ℝ) :
    Corr μ C (linearPair q r A B) (q*a+r*b) := (h.scale q).plus (k.scale r)

theorem Corr.square (h : Corr μ A A a) (k : Corr μ B B b) (j : Corr μ A B c) (q r : ℝ) :
    Corr μ (linearPair q r A B) (linearPair q r A B) (q^2*a+r^2*b+2*q*r*c) := by
  convert ((h.combine j q r).flip.combine (j.flip.combine k q r).flip q r) using 1
  ring

theorem Corr.positive (h : Corr μ A A a) : 0 ≤ a := by
  rw [← h.diag]
  exact integral_nonneg fun _ => sq_nonneg _

theorem Corr.square_bound (h : Corr μ A A a) (k : Corr μ B B b) (j : Corr μ A B c) (q r : ℝ) :
    ∃ E, 0 ≤ E ∧ E ≤ 2*q^2*a+2*r^2*b ∧
      Corr μ (linearPair q r A B) (linearPair q r A B) E := by
  have hh := h.square k j q r
  exact ⟨_,hh.positive,by linarith only [(h.square k j q (-r)).positive],hh⟩

def centeredCubic (g q r : ℝ) (A B C : Ω → ℂ) :=
  linearPair g q (linearPair 1 1 A (linearPair q r C A)) B

theorem variance_expansion (h : Corr μ A A 1) (k : Corr μ B B b) (l : Corr μ C C c)
    (hj : Corr μ A C d) (hb : Corr μ A B 0) (hc : Corr μ C B 0)
    (hg : g^2 = q) (r : ℝ) :
    ∃ E, 0 ≤ E ∧ E ≤ 2*q^2*c+2*r^2 ∧
      Corr μ (centeredCubic g q r A B C) (centeredCubic g q r A B C)
        (q+q^2*(b+2*d)+2*q*r+q*E) := by
  obtain ⟨E,he,hu,hh⟩ := l.square_bound h hj.flip q r
  have ha := h.square hh (hj.combine h q r) 1 1
  have hz := (hb.flip.combine (hc.flip.combine hb.flip q r) 1 1).flip
  refine ⟨E,he,by linarith only [hu],?_⟩
  convert ha.square k hz g q using 1
  rw [hg]
  ring

end Critical.Trajectory.FirstContact.Outer.Wick
