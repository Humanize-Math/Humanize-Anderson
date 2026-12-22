import Critical.PivotBasis

/-! Block data before shooting. Mass, covariance and the ten signed
kinetic coordinates are measured on uncorrected velocities. The
point estimates need only be bounds and can depend nonlinearly
on the velocity. -/
noncomputable section
namespace Critical.Tangent.Match
open Filter Set Topology
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c d N g Q e l a w t u v : ℝ}

structure Readings (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  m : ℕ → Row E
  b : ℕ → Row E
  z : ℕ → Velocity E →ₗ[ℝ] E
  D : ℕ → Velocity E → ℝ
  U : ℕ → Velocity E → ℝ
  F : ℕ → Velocity E → ℝ

namespace Readings
variable (r : Readings E) (p : Budget) (M : ℝ)

def series (v : Velocity E) : Series where
  m i := r.m i v
  v i := r.b i v
  z i := ‖r.z i v‖
  D i := r.D i v
  U i := r.U i v
  F i := r.F i v

def matrix (i : ℕ) := (r.m i).prod ((r.b i).prod (r.z i))

def size (M : ℝ) (x : Velocity E) := |x.1| * M + expense x.2.1 x.2.2.1 ‖x.2.2.2‖

structure Initial (a w : ℝ) : Prop where
  positive : 0 ≤ M
  partials : Partials (r.m 0) (r.b 0) p.C p.g p.ε
  point : ∀ x, r.D 0 (trial a w p.g x) ≤ p.C * size M x
  mean : ∀ x, let v := trial a w p.g x
    ‖r.z 0 v - x.2.2.2‖ + r.F 0 v ≤
      p.A*p.g*(|x.1| * M) + p.ε*expense x.2.1 x.2.2.1 ‖x.2.2.2‖
  cubic : ∀ x, r.U 0 (trial a w p.g x) ≤ p.A*p.g^3 * size M x

structure Step (x : Velocity E) (H : ℝ) (i : ℕ) : Prop where
  mass : |r.m i x - p.d i*r.m (i+1) x| ≤ p.a*p.g*H
  kinetic : ‖r.z i x - r.z (i+1) x‖ ≤ p.a*p.g*H
  mean : r.F (i+1) x ≤ p.C*p.d i*r.F i x + p.a*p.g*H
  cubic : r.U (i+1) x ≤ p.C*p.d i*r.U i x + p.a*p.g^3*H
  covariance : |r.b i x - r.b (i+1) x| ≤
    p.a*(r.U i x + p.g^3*H + p.g^2*(|r.m i x|+‖r.z i x‖+r.F i x))
  point : r.D (i+1) x ≤ p.R*(p.b*r.D i x + |r.b i x|/p.g) +
    p.C*(|r.m (i+1) x|+‖r.z (i+1) x‖+p.d i*r.F i x) + p.a*p.ζ*H

structure Iteration (a w : ℝ) : Prop where
  bounds : ∀ v, ∀ i ≤ p.J, 0 ≤ r.D i v ∧ 0 ≤ r.U i v ∧ 0 ≤ r.F i v
  steps : ∀ x, let v := trial a w p.g x
    ∀ i < p.J, r.Step p v (p.W i*(size M x + peak p (r.series v))) i

variable {r p M}

theorem Iteration.chain (h : r.Iteration p M a w) (h₀ : r.Initial p M a w)
    (hm : r.m 0 (1,a,w,0) = 0) (hb : r.b 0 (1,a,w,0) = 0)
    (l : ℝ) (x : Data E) :
    Blocks p (r.series (trial a w p.g (l,x))) (|l| * M) x.1 x.2.1 ‖x.2.2‖ := by
  let v := trial a w p.g (l,x)
  have he := h.steps (l,x)
  refine ⟨mul_nonneg (abs_nonneg _) h₀.positive,h.bounds _,
    h₀.point (l,x),h₀.partials.initial_mass hm l x,?_,h₀.cubic (l,x),
    h₀.partials.initial_variance hb l x,?_,?_,?_,?_⟩
  · exact (add_le_add (abs_norm_sub_norm_le (r.z 0 v) x.2.2) le_rfl).trans (h₀.mean (l,x))
  · intro i hi
    have hu := he i hi
    constructor
    · have hh := abs_sub_abs_le_abs_sub (r.m i v) (p.d i*r.m (i+1) v)
      rw [abs_mul,abs_of_nonneg (p.scale i hi).1] at hh
      exact sub_le_iff_le_add'.mp (hh.trans hu.mass)
    · simp only [series,abs_norm]
      exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hu.kinetic)
  · exact fun i hi => ⟨(he i hi).mean,(he i hi).cubic⟩
  · simp only [series,abs_norm]
    exact fun i hi => (he i hi).covariance
  · simp only [series,abs_norm]
    exact fun i hi => (he i hi).point

def shoot (h : r.Iteration p M a w) (h₀ : r.Initial p M a w)
    (hm : r.m 0 (1,a,w,0) = 0) (hb : r.b 0 (1,a,w,0) = 0) : MatrixTrial E p M where
  series l x := r.series (trial a w p.g (l,x))
  endpoint := (r.matrix p.J).comp (trial a w p.g)
  mass _ _ := rfl
  variance _ _ := rfl
  kinetic _ _ := rfl
  chain := h.chain h₀ hm hb

end Readings
end Critical.Tangent.Match
