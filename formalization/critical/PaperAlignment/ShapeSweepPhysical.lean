import PaperAlignment.ShapeSweepComplete

/-! Reset the reference matrix at each of finitely many prescribed
shape coordinates. There is no cost for changing the smoothing scheme
at the common physical state. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
variable {X : Type*} [MetricSpace X]

structure Experiment (X : Type*) where
  time : X → ℝ
  f : X → Frame
  mass : X → ℝ

namespace Experiment
variable (p : Experiment X)
  {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def law (x : X) := (p.f x).law (mix φ ψ (p.time x)) W (p.mass x)

def move (C : ℝ) (x y : X) (s : ℝ) : Prop :=
  (p.f y).i.ε = (p.f x).i.ε ∧
  |clock (p.f y).i (p.f y).G - clock (p.f x).i (p.f x).G| ≤ C*s ∧
  ∀ i j, |(p.f y).G i j - (p.f x).G i j| ≤ C/(p.f x).i.length*s

omit [MetricSpace X] in
theorem move_self (C : ℝ) (x : X) : p.move C x x 0 := by simp [move]

omit [MetricSpace X] in
theorem move_add {x y z : X} {C a b : ℝ} (h : p.move C x y a) (g : p.move C y z b) :
    p.move C x z (a+b) := by
  obtain ⟨he,hc,hG⟩ := h
  obtain ⟨he',hc',hG'⟩ := g
  have hh : (p.f y).i.length = (p.f x).i.length := by rw [Cutoff.length,he,Cutoff.length]
  refine ⟨he'.trans he,?_,?_⟩
  · rw [mul_add,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add hc' hc)
  intro i j
  rw [mul_add,add_comm]
  rw [hh] at hG'
  exact (abs_sub_le _ _ _).trans (add_le_add (hG' i j) (hG i j))

def ready (x : X) (C e : ℝ) (l : ℕ) (r : ℝ) (y : X) : Prop :=
  p.time y = (l:ℝ)/r ∧ p.move C x y (l/r) ∧
  Paper.BL.ld (p.law φ ψ W x) (p.law φ ψ W y) ≤ l*(3*e)

def segment (x : X) (C e b : ℝ) : Prop :=
  ∃ q : Piece X, q.time = p.time ∧ q.law = p.law φ ψ W ∧ q.travel = p.move C ∧
    q.e = e ∧ x ∈ q.K ∧ IsCompact (q.region x b) ∧ q.localResponse x b

def advance (x : X) (C e : ℝ) (r : ℕ) : Prop :=
  ∀ l < r, ∀ y, p.ready φ ψ W x C e l r y →
    p.segment φ ψ W y C e (((l+1:ℕ):ℝ)/r)

theorem finish {x : X} {C e : ℝ} {r : ℕ}
    (ht : p.time x = 0) (hr : 0 < r) (ha : p.advance φ ψ W x C e r) :
    ∃ y, p.time y = 1 ∧ p.move C x y 1 ∧
      Paper.BL.ld (p.law φ ψ W x) (p.law φ ψ W y) ≤ r*(3*e) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have go (l : ℕ) (hl : l ≤ r) : ∃ y, p.ready φ ψ W x C e l r y := by
    induction l with
    | zero => exact ⟨x,by simpa [ready,ht,Paper.BL.self] using p.move_self C x⟩
    | succ l ih =>
      obtain ⟨y,hy⟩ := ih (by omega)
      obtain ⟨q,hqt,hql,hqv,hqe,hk,hc,hs⟩ := ha l hl y hy
      obtain ⟨hty,hv,hd⟩ := hy
      let b := ((l+1:ℕ):ℝ)/r
      have hb : q.time y < b := by
        rw [hqt,hty]
        exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self l) hr'
      have hsum : (l:ℝ)/r+(b-q.time y) = b := by rw [hqt,hty,add_sub_cancel]
      have hle : b ≤ q.time y+1 := by
        rw [hqt,hty]
        unfold b
        rw [Nat.cast_succ,add_div]
        exact add_le_add le_rfl ((div_le_iff₀ hr').mpr (by rw [one_mul]; exact_mod_cast hr))
      obtain ⟨z,hz,hz',hzv,hzd⟩ := Piece.complete hk hb hle hc hs
      rw [hql,hqe] at hzd
      rw [hqv] at hzv
      rw [hqt] at hz'
      refine ⟨z,hz',?_,?_⟩
      · have hv' := p.move_add hv hzv
        rwa [hsum] at hv'
      refine (Paper.BL.triangle _ (p.law φ ψ W y) _).trans ((add_le_add hd hzd).trans_eq ?_)
      rw [Nat.cast_succ,add_mul,one_mul]
  obtain ⟨y,hy⟩ := go r le_rfl
  unfold ready at hy
  rw [div_self hr'.ne'] at hy
  exact ⟨y,hy⟩

end Experiment
end Sweep
end Critical.Shape
