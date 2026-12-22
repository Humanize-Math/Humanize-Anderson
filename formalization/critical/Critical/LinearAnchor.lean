import Critical.LinearClock
import Critical.LinearMixed

/-!
§8. Pass back from the moving computation to the fixed anchor and
then integrate the mixed derivative over a segment of measurement
matrices. Scalar velocities here are the variations of reciprocal
couplings, so normalization uses the same N on both sides.
-/
noncomputable section
namespace Critical.LinearFlow
open Set Filter MeasureTheory Secant
open scoped Interval NNReal
set_option maxHeartbeats 440000

abbrev Fast := ℝ × Coordinates.Kinetic

/-- U = W/N is the size of the physical tangent. Its normalized
flow is needed only for a nonzero direction. The errors in the
determinant and in removing the moving reference are separate. -/
def Scalar (x y W K N a : ℝ) : Prop :=
  (W = 0 ∧ x = y) ∨ ∃ (p : Path) (z : ℝ),
    p.Bounds K N a ∧
    |p.Y 0 * (W/N) - y| ≤ K*a*W ∧
    |z - p.Y p.n * (W/N)| ≤ K*a*W ∧
    |x - z| ≤ K*a*W

def factor (K : ℝ) := 5*K + loss K

variable {K N a W x y : ℝ}

theorem Scalar.bound (h : Scalar x y W K N a) (hn : 0 < N) (ha : a ≤ 1)
    (ha' : 0 ≤ a) (hw : 0 ≤ W) : |x-y| ≤ (3*K+loss K)*a*W := by
  rcases h with ⟨rfl,rfl⟩ | ⟨p,z,hp,hi,hd,hm⟩
  · simp
  have he : |p.Y p.n * (W/N) - p.Y 0 * (W/N)| ≤ loss K*a*W := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (div_nonneg hw hn.le)]
    exact (mul_le_mul_of_nonneg_right (hp.normalized ha ha')
      (div_nonneg hw hn.le)).trans_eq (by field_simp; ring)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hi,abs_le.mp hd,abs_le.mp hm,abs_le.mp he]

/-- Matrix velocity at the anchor, with the contribution of
changing the reference subtracted after the kinetic extraction. -/
def AtAnchor (u v : Fast) (W K N a : ℝ) : Prop :=
  Scalar u.1 v.1 W K N a ∧ ∃ z : Coordinates.Kinetic,
    ‖z-v.2‖ ≤ K*a*W ∧ ‖u.2-z‖ ≤ K*a*W

theorem AtAnchor.bound {u v : Fast} (h : AtAnchor u v W K N a) (hk : 0 < K)
    (hn : 0 < N) (ha : a ≤ 1) (ha' : 0 ≤ a) (hw : 0 ≤ W) :
    ‖u-v‖ ≤ (3*K+loss K)*a*W := by
  obtain ⟨hs,z,h₁,h₂⟩ := h
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  refine max_le (hs.bound hn ha ha' hw) ?_
  have hi := dist_triangle u.2 z v.2
  simp only [dist_eq_norm] at hi
  have hl : 0 ≤ loss K*a*W := by unfold loss; positivity
  linarith only [hi,h₁,h₂,hl,mul_nonneg (mul_nonneg hk.le ha') hw]

structure Tangents (f : ℝ → Fast) (v : Fast) (y : Coordinates.Kinetic) (W K N δ : ℝ) : Prop where
  cont : Continuous f
  lip : ∃ L : ℝ≥0, LipschitzOnWith L f (Icc (0-1) (1+1))
  diff : ∃ (ξ ε : ℝ) (f' : ℝ → Fast), 2*ξ+δ ≤ ε ∧
    (∀ᵐ t : ℝ, HasDerivAt f (f' t) t) ∧
    ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
      ∃ (g : Coordinates.Kinetic → Fast) (x : Coordinates.Kinetic),
        AtAnchor (g x) v W K N (N^(-δ)) ∧ g y = f' t ∧
        ‖y-x‖ ≤ 2*N^(-ε) ∧ DifferentiableOn ℝ g (segment ℝ x y) ∧
        (∀ z ∈ segment ℝ x y, ‖fderivWithin ℝ g (segment ℝ x y) z‖ ≤ K*N^(2*ξ)*W)

theorem Tangents.piece {f : ℝ → Fast} {v : Fast} {δ : ℝ}
    {m : Coordinates.Kinetic} (h : Tangents f v m W K N δ) (hk : 0 < K) (hn : 1 ≤ N) (hd : 0 < δ)
    (hw : 0 ≤ W) : Piece f v (factor K*N^(-δ)*W) := by
  obtain ⟨ξ,ε,f',hs,hf,hm⟩ := h.diff
  have hp := zero_lt_one.trans_le hn
  have ha := (Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr hd.le)).trans_eq
    (Real.rpow_zero N)
  rw [show factor K*N^(-δ)*W = (3*K+loss K)*N^(-δ)*W + 2*K*N^(-δ)*W by
    unfold factor; ring]
  refine Piece.of_anchor_scale hn hs h.cont h.lip hf ?_
  filter_upwards [hm] with t ht
  intro hi
  obtain ⟨g,x,hg,hy,hr,hc,hd⟩ := ht hi
  exact ⟨g,x,m,_,_,hg.bound hk hp ha (Real.rpow_nonneg hp.le _) hw,
    hy,hr,le_rfl,le_rfl,hc,hd⟩

end Critical.LinearFlow
