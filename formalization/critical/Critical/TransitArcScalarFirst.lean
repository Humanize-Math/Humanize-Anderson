import Critical.TransitArcScalarClose

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 320000

variable {N W D C H A b v b₀ v₀ K δ d e : ℝ} {a L : Kinetic} {x y u w z : Fast}

/-- The smooth evolution has already been estimated by the reciprocal
clock. Only its initial data are needed in the scalar comparison. -/
def initialPath (hd : 0 < d) (hb : 0 < b) (e v : ℝ) : Path where
  n := 0
  time _ := 0
  b _ _ := b
  v _ _ := v
  R _ _ := 0
  S _ _ := 0
  q := b
  d := d
  e := e
  B := b
  positive := hb
  drift := hd
  large := hb
  last := hb
  order j hj := (Nat.not_lt_zero j hj).elim
  variance j hj := (Nat.not_lt_zero j hj).elim
  regular j hj := (Nat.not_lt_zero j hj).elim
  ordinary j hj := (Nat.not_lt_zero j hj).elim
  tangent j hj := (Nat.not_lt_zero j hj).elim

theorem initial_bound (hh : Tangent.Cubic.Feed.Scalar.Range H N d e b)
    (hn : 0 < N) (ha : 0 ≤ A) (hk : H ≤ K)
    (hd : d ≤ K) (hv : |v| ≤ K*b) :
    (initialPath hh.positive hh.regular e v).Bounds K N A := by
  have he := hh.large.trans hk
  have hp := zero_lt_one.trans_le he
  have hb := hh.regular
  refine ⟨he,hd,hh.inverse.trans hk,hh.slope.trans hk,le_mul_of_one_le_left hb.le he,
    fun j hj => (Nat.not_lt_zero j hj).elim,?_,?_,hv,?_,hh.floor.trans
      (mul_le_mul_of_nonneg_right hk hn.le)⟩
  · exact div_le_div_of_nonneg_right he hb.le
  · change b*((0:ℝ)-0) ≤ K
    simpa using hp.le
  change (∑ j ∈ Finset.range 0, (initialPath hh.positive hh.regular e v).cost j) ≤ K*b*A
  rw [Finset.range_zero,Finset.sum_empty]
  positivity

theorem step_anchor (hg : Tangent.Cubic.Feed.Scalar.Range H N
    (leading a) (leadingMark a L) b₀)
    (he : Close y u a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) (hb : 0 < b) (hk : H ≤ K) (hd : leading a ≤ K)
    (hv : |v₀| ≤ K*b₀) (hK : C*(1+H)*A ≤ K*N^(-δ))
    (ht : |scalarClock N a L b v - scalarClock N a L b₀ v₀| ≤ K*N^(-δ))
    (h₀ : |scalarClock N a L b₀ v₀ * W - z.1| ≤ K*N^(-δ)*W)
    (hz : z.2 = W • L) : AtAnchor (N • tangent y u) z W K N (N^(-δ)) := by
  let p := initialPath hg.positive hg.regular (leadingMark a L) v₀
  have h₁ := initial_bound hg hn (show 0 ≤ N^(-δ) by positivity) hk hd hv
  have h₂ : p.Y 0*(W/N) = scalarClock N a L b₀ v₀ * W := by
    change variation (leading a) (leadingMark a L) b₀ v₀ * (W/N) = _
    rw [scalarClock,Tangent.Cubic.Feed.Scalar.clock,div_mul_eq_mul_div,mul_div_assoc]
  have h₃ := (he.project hc hn hw hb).trans (mul_le_mul_of_nonneg_right hK hw)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at h₃
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₃
  refine ⟨Or.inr ⟨p,scalarClock N a L b v*W,h₁,?_,?_,h₄⟩,W • L,?_,h₅⟩
  · rw [h₂];exact h₀
  · change |scalarClock N a L b v*W - p.Y 0*(W/N)| ≤ _
    rw [h₂,← sub_mul,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right ht hw
  rw [hz,sub_self,norm_zero]
  have hp := zero_lt_one.trans_le (hg.large.trans hk)
  positivity

end Critical.LinearFlow.Meter
