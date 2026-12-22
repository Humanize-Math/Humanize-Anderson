import PaperAlignment.ShapeSolveSpeed

/-! A single-cutoff direction at unit shape speed. -/
noncomputable section
namespace Critical.Tangent.Match.ShapeSolve
open Filter Set Topology
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {r : Readings E} {N a b n L K σ : ℝ} {H : E} {p : Budget} {x : Data E}


/-- The state velocity at shape speed one.  The last three bounds are
uniform after rescaling in the physical logarithmic length L. -/
structure Motion (r : Readings E) (p : Budget) (n L σ K : ℝ) (u : Data E) : Prop where
  mass : r.m p.J (vector σ p.g u) = 0
  noise : r.b p.J (vector σ p.g u) = 0
  kinetic : r.z p.J (vector σ p.g u) = 0
  decay : ∀ i ≤ p.J, r.D i (vector σ p.g u) ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W i
  scalar : Real.exp (-6*L)*|u.1| ≤ 1/100
  variance : L^2*|2*p.g*u.2.1| ≤ price p.C K
  matrix : L*‖u.2.2‖ ≤ price p.C K

theorem Corrected.motion (h : Corrected r p n a b H x)
    (hn : 1 ≤ n) (hL : 200 ≤ L) (hs : Real.exp (-2*L) ≤ σ)
    (hg : p.g^2*L ≤ 64) (hK : 0 ≤ K) (ha : |a| ≤ Real.exp L)
    (hb : |b| ≤ K*(p.g^2)^2) (hH : ‖H‖ ≤ K*p.g^2) :
    Motion r p n L σ K (physical p σ a b H x) := by
  have he := vector_physical p ((Real.exp_pos _).trans_le hs) a b H x
  obtain ⟨hc,hv,hk⟩ := h.prices hn hL hg hb hH hK
  refine ⟨?_,?_,?_,?_,scalar_price hL hs ha hc,?_,hk⟩
  · rw [he]
    exact congrArg Prod.fst h.endpoint
  · rw [he]
    exact congrArg (fun y : Data E => y.2.1) h.endpoint
  · rw [he]
    exact congrArg (fun y : Data E => y.2.2) h.endpoint
  · rw [he]
    exact h.decay
  have hp := p.coupling
  simp only [physical,mul_div_cancel₀ _ (by positivity : 2*p.g ≠ 0)]
  exact hv

theorem Entry.direction [FiniteDimensional ℝ E]
    (h : Entry r N (K*(p.g^2)^2) (K*p.g^2))
    (hstep : ∀ a b H, Centered r N (K*(p.g^2)^2) (K*p.g^2) a b H →
      Compression r p (p.g*n^(-1/50:ℝ)) a b H)
    (hn : 1 ≤ n) (hA : p.A^10 ≤ n^(1/200:ℝ))
    (hL : 200 ≤ L) (hs : Real.exp (-2*L) ≤ σ) (hg : p.g^2*L ≤ 64)
    (hK : 0 ≤ K) (hN : N ≤ Real.exp L) :
    ∃ u : Data E, Motion r p n L σ K u := by
  obtain ⟨a,b,H,ha⟩ := h.solve
  obtain ⟨x,hx,_⟩ := (hstep a b H ha).correct ha.mass ha.noise hn hA
  exact ⟨_,hx.motion hn hL hs hg hK (ha.scalar.trans hN) ha.variance ha.kinetic⟩

end Critical.Tangent.Match.ShapeSolve
