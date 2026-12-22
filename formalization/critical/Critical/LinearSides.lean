import Critical.LinearAnchor
import Critical.LinearHeld

/-!
§§8,11. Integrate along both affine lines in the fast coordinates
and on the two paths with fixed measurements. The two line segments
use the same measurement matrix. All partitions may be different.
-/
noncomputable section
namespace Critical.LinearFlow
open Filter Topology Secant Coordinates
set_option maxHeartbeats 480000

/-- Each starting and ending measurement may be replaced at an
exponentially small cost. The derivative data is on the lift. -/
def Joined (x z : Fast) (m : Kinetic) (y : ℝ) (G : Kinetic) (K N δ κ : ℝ) : Prop :=
  ∃ (k : ℕ) (u : ℕ → Fast) (f : ℕ → ℝ → Fast) (θ : ℕ → ℝ),
    u 0 = x ∧ u k = z ∧ (k : ℝ) ≤ K*N^5 ∧ (∑ i ∈ Finset.range k, θ i) = 1 ∧
    ∀ i < k, 0 ≤ θ i ∧
      Tangents (f i) (θ i • normalize N y G) m (θ i * weight N y G) K N δ ∧
      ‖u (i+1)-f i 1‖ + ‖f i 0-u i‖ ≤ Real.exp (-(8*κ)*N)

def Sides (y y' : ℝ) (G G' : Kinetic) (K N δ κ : ℝ) : Prop :=
  ∃ (x x' z z' : Fast) (m : Kinetic),
    Joined x z m y G K N δ κ ∧ Joined x' z' m y' G' K N δ κ ∧
    Held x x' K N κ ∧ Held z z' K N κ

variable {K δ κ : ℝ}

theorem Joined.estimate (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ (x z : Fast) (m : Kinetic) (y : ℝ) (G : Kinetic),
      Joined x z m y G K (scale j) δ κ →
      Chain x z (normalize (scale j) y G)
        (factor K * scale j ^ (-δ) * weight (scale j) y G)
        (2 * Real.exp (-(4*κ)*scale j)) := by
  filter_upwards [switching (show 4*κ < 8*κ by linarith only [hk]) 5 K,
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j hj hn
  rintro x z m y G ⟨k,u,f,θ,hx,hz,hl,hs,h⟩
  refine ⟨k,u,f,θ,fun _ => Real.exp (-(8*κ)*scale j),hx,hz,hs,?_,?_⟩
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linarith only [hj k hl,Real.exp_pos (-(4*κ)*scale j)]
  · intro i hi
    obtain ⟨hθ,hf,he⟩ := h i hi
    have hw : 0 ≤ weight (scale j) y G := by
      have hp := scale_pos j
      unfold weight
      positivity
    refine ⟨hθ,?_,he⟩
    rw [show θ i * (factor K * scale j ^ (-δ) * weight (scale j) y G) =
      factor K * scale j ^ (-δ) * (θ i * weight (scale j) y G) by ring]
    exact hf.piece (zero_lt_one.trans_le hK) hn hδ (mul_nonneg hθ hw)

/-- The polynomial number of re-anchoring points is absorbed by
the exponential slack, before either cutoff is sent to its limit. -/
theorem Sides.rectangle (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ y y' : ℝ, ∀ G G' : Kinetic, Sides y y' G G' K (scale j) δ κ →
      Rectangle (scale j) (factor K * scale j ^ (-δ)) (2*Real.exp (-(4*κ)*scale j))
        y y' G G' := by
  filter_upwards [Joined.estimate hK hδ hk,held_eventually (F := Fast) hK hk] with j hl hp
  rintro y y' G G' ⟨x,x',z,z',m,h₁,h₂,h₃,h₄⟩
  refine ⟨x,x',z,z',_,_,?_,hl _ _ m _ _ h₁,hl _ _ m _ _ h₂,hp _ _ h₃,hp _ _ h₄⟩
  exact le_of_eq (two_mul _).symm

end Critical.LinearFlow
