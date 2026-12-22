import Critical.FastBare

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 400000

variable {N W D C J δ K ε r b v : ℝ} {a L : Kinetic} {x y u w : Fast} {p : Path}

variable {f g : Fast}

/-- The two endpoint errors of (linode) are estimated before
inverting the covariance. In particular `close` does not assume a
bound for the reciprocal velocity or its change along the grid. -/
structure Linearized (f g x u : Fast) (a : Kinetic) (W K N ε : ℝ) where
  path : Path
  direction : Kinetic
  drift : path.d = leading a
  derivative : path.e = leadingMark a direction
  bounds : path.Bounds K N ε
  D : ℝ
  C : ℝ
  H : ℝ
  A : ℝ
  control : Control D C
  input : Close f g a direction (path.X 0) (path.V 0) W N D A H
  close : Close x u a direction (path.X path.n) (path.V path.n) W N D A H
  price : C*(1+H)*A ≤ K*ε

theorem Linearized.anchor (h : Linearized f g x u a W K N ε) (hn : 0 < N) (hw : 0 ≤ W)
    (ht : N • tangent f g = w) :
    AtAnchor (N • tangent x u) w W K N ε := by
  obtain ⟨hb,hm⟩ := h.input.transfer h.control hn hw
    (h.path.positive_X (Nat.zero_le _)) h.price
  obtain ⟨he,hd⟩ := h.close.transfer h.control hn hw (h.path.positive_X le_rfl) h.price
  rw [← h.drift,← h.derivative,ht,abs_sub_comm] at hb
  rw [← h.drift,← h.derivative] at he
  rw [ht,norm_sub_rev] at hm
  refine ⟨Or.inr ⟨h.path,h.path.Y h.path.n*(W/N),h.bounds,hb,?_,he⟩,
    W • h.direction,hm,hd⟩
  rw [sub_self,abs_zero]
  exact (abs_nonneg _).trans he

open GridLine
variable {β D₀ M t : ℝ} {j k i : ℕ} {l z : Record.Box}

theorem Linearized.measured (h : Linearized (bare N j l z k i t)
    (deriv (bare N j l z k i) t) x u a W K N ε) (hn : 0 < N) (hw : 0 ≤ W)
    (e : Ends β D₀ j l z) (m : Window D₀ M (scale j))
    (hb : β ≤ 1) (hi : i < k) (ht : t ∈ Ioo (0:ℝ) 1) :
    AtAnchor (N • tangent x u)
      (part k • Secant.normalize N (Record.Box.clock j z - Record.Box.clock j l)
        (z.coordinates-l.coordinates)) W K N ε :=
  h.anchor hn hw (bare_response hn h.control.positive e m hb hi ht h.input.measured)

/-- If the two endpoints have identical fast coordinates, the mixed
bound already shows that the anchor velocity vanishes. -/
theorem degenerate {ξ : ℝ} {q : Fast} {r : ℝ}
    (h : Change D N W ξ a y x q u) (hn : 0 < N)
    (hw : W = r * Secant.weight N b L) (hz : W = 0) :
    AtAnchor (N • tangent x u) (r • Secant.normalize N b L) W K N ε := by
  have hu := h.size
  rw [hz,zero_div,mul_zero] at hu
  have h₀ : u = 0 := norm_le_zero_iff.mp hu
  have ht : r • Secant.normalize N b L = 0 := by
    rw [Secant.weight] at hw
    rcases mul_eq_zero.mp (hw.symm.trans hz) with h' | h'
    · rw [h',zero_smul]
    have hb' : b = 0 := abs_nonpos_iff.mp
      ((le_add_of_nonneg_right (mul_nonneg hn.le (norm_nonneg L))).trans_eq h')
    rw [hb',abs_zero,zero_add] at h'
    have hL : L = 0 := norm_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hn.ne')
    simp [Secant.normalize,hb',hL]
  rw [ht,h₀,map_zero,smul_zero,hz]
  exact ⟨Or.inl ⟨rfl,rfl⟩,0,by simp,by simp⟩

end Critical.LinearFlow.Meter

