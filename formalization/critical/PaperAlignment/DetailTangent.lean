import Critical.TangentDecay
import Critical.TransitArcScalarCap
import Critical.TransitArcScalarClose

/-! Quantitative estimates on the actual block and clock data of Appendix C. -/
noncomputable section
namespace Critical
namespace Tangent
set_option maxHeartbeats 550000

variable {p : Budget} {s : Critical.Tangent.Series} {L μ t u : ℝ}

/-- The initial excess is halved in each step in the weighted norm. -/
theorem Budget.advance_decay (p : Budget) (f : ℕ → ℝ) {K E : ℝ}
    (hk : 0 ≤ K) (he : 0 ≤ E) (hstart : f 0 ≤ p.A*K+E)
    (h : ∀ i < p.J, f (i+1) ≤ p.C*p.d i*f i + p.a*p.W i*K) :
    ∀ i ≤ p.J, f i / p.W i ≤ 2*p.A*K + (1/2:ℝ)^i*E := by
  intro i hi
  apply (div_le_iff₀ (p.weight i hi)).mpr
  induction i with
  | zero =>
    rw [p.origin,mul_one,pow_zero,one_mul]
    linarith only [hstart,mul_nonneg p.positive.le hk]
  | succ i ih =>
    have h₁ := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi))
      (mul_nonneg p.constant (p.scale i hi).1)
    have ha := p.positive
    have h₂ := mul_le_mul_of_nonneg_right (p.forward i hi)
      (show 0 ≤ 2*p.A*K + (1/2:ℝ)^i*E by positivity)
    rw [pow_succ]
    linarith only [h i hi,h₁,h₂,mul_le_mul_of_nonneg_right (p.force i hi) hk]

namespace Blocks
variable (h : Blocks p s L μ t u)
include h

/-- C.1, with the original initial reading and no terminal condition. -/
theorem f_decay (i : ℕ) (hi : i ≤ p.J) :
    s.F i / p.W i ≤ 2*p.A*p.g*height p s L μ t u +
      (1/2:ℝ)^i*p.ε*expense μ t u := by
  have h₀ : s.F 0 ≤ p.A*(p.g*height p s L μ t u)+p.ε*expense μ t u := by
    rw [← mul_assoc]
    exact ((le_add_of_nonneg_left (abs_nonneg _)).trans h.field).trans
      (add_le_add (mul_le_mul_of_nonneg_left h.base (mul_pos p.positive p.coupling).le) le_rfl)
  rw [mul_assoc (2*p.A),mul_assoc ((1/2:ℝ)^i)]
  apply p.advance_decay _ (mul_nonneg p.coupling.le h.positive)
    (mul_nonneg p.initial (expense_nonneg _ _ _)) h₀ _ i hi
  intro k hk
  exact (h.forth k hk).1.trans_eq (by ring)

/-- Each backward reading obeys its own bound, also when the height is zero. -/
theorem mz_separate (z : Terminal p s) (i : ℕ) (hi : i ≤ p.J) :
    |s.m i| ≤ 2*p.A*p.g*height p s L μ t u*p.W i ∧
    |s.z i| ≤ 2*p.A*p.g*height p s L μ t u*p.W i := by
  have hk := mul_nonneg (mul_pos p.positive p.coupling).le h.positive
  have hf (k : ℕ) (hk : k < p.J) :=
    mul_le_mul_of_nonneg_right p.enlarge
      (mul_nonneg p.coupling.le (mul_nonneg (p.weight k hk.le).le h.positive))
  constructor
  · have hm := p.backward (fun j => |s.m j|) hk (by simp [z.m]) (by
      intro k hn
      have hd := mul_le_of_le_one_left (abs_nonneg (s.m (k+1))) (p.scale k hn).2
      dsimp only
      linarith only [(h.back k hn).1,hd,hf k hn]) i hi
    exact hm.trans_eq (by ring)
  · have hz := p.backward (fun j => |s.z j|) hk (by simp [z.z]) (by
      intro k hn
      dsimp only
      linarith only [(h.back k hn).2,hf k hn]) i hi
    exact hz.trans_eq (by ring)

theorem signed_clock_bound (z : Terminal p s) :
    (1-p.ε)*|t| ≤ 110*p.A^2*p.g^2*height p s L μ t u +
      46*p.C*p.A*p.g^2*height p s L μ t u := by
  have hv := h.v_tight z 0 (Nat.zero_le _)
  rw [p.origin] at hv
  have ht : p.g*|t| ≤ |s.v 0| + |s.v 0-p.g*t| := by
    simpa only [sub_sub_cancel,abs_mul,abs_of_pos p.coupling] using abs_sub
      (s.v 0) (s.v 0-p.g*t)
  have hu : |μ|+|u| ≤ expense μ t u :=
    add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_rfl
  have hc := mul_le_mul_of_nonneg_left (hu.trans (h.budget z))
    (mul_nonneg p.constant (sq_nonneg p.g))
  apply le_of_mul_le_mul_left _ p.coupling
  linarith only [hv,ht,h.variance,hc]

end Blocks

namespace Cubic.Feed.Scalar
variable {N H d e b v : ℝ}

/-- The inversion is algebraic. In particular it uses no lower bound for N*b. -/
theorem clock_solve (hn : 0 < N) (hd : 0 < d) (hb : 0 < b) :
    v = -b*(clock N d e b v*d*(N*b)+e/d) := by
  unfold clock LinearFlow.variation
  field_simp
  ring

theorem capacity_without_floor (hn : 0 < N) (hd : 0 < d) (hb : 0 < b)
    (hd' : d ≤ H) (hi : 1/d ≤ H) (he : |e| ≤ H) (ht : N*b ≤ H)
    (hv : |clock N d e b v| ≤ 3) : |N*v| ≤ 4*H^3 := by
  have hk := hd.trans_le hd'
  have hp := mul_pos hn hb
  have hu : |clock N d e b v*d*(N*b) + e/d| ≤ 3*H*H+H*H := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos hp,div_eq_mul_one_div e d,
      abs_mul,abs_of_pos (by positivity : 0 < 1/d)]
    gcongr
  rw [clock_solve (e:=e) (v:=v) hn hd hb]
  rw [← mul_assoc,mul_neg,abs_mul,abs_neg,abs_of_pos hp]
  exact (mul_le_mul ht hu (abs_nonneg _) hk.le).trans_eq (by ring)

end Cubic.Feed.Scalar
end Tangent

namespace LinearFlow.Meter
open Coordinates

/-- C.2, keeping the three constants when comparing to the prescribed pair. -/
theorem Close.endpoint_cost {N W D C H A b v b₀ v₀ z : ℝ}
    {a L : Kinetic} {x u : Fast}
    (h : Close x u a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) (hb : 0 < b)
    (h₀ : |scalarClock N a L b₀ v₀ * W - z| ≤ A*W)
    (ht : |scalarClock N a L b v - scalarClock N a L b₀ v₀| ≤ A/64) :
    ‖N • tangent x u - (z,W • L)‖ ≤ (C*(1+H)+1+1/64)*A*W := by
  have hz : |scalarClock N a L b v * W - z| ≤ A/64*W+A*W := by
    refine (abs_sub_le _ (scalarClock N a L b₀ v₀ * W) _).trans (add_le_add ?_ h₀)
    rw [← sub_mul,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right ht hw
  have hp := (abs_nonneg _).trans hz
  have hu : ‖(scalarClock N a L b v * W,W • L) - (z,W • L)‖ ≤ A/64*W+A*W := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le hz hp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h.project hc hn hw hb) hu).trans_eq (by ring))

end LinearFlow.Meter
end Critical
