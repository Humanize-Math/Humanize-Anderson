import Critical.MassSurface

/-! A change of local anchor only reparametrizes the same physical
sweep. In particular the terminal mass at a common vertex is unique. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology Cap
open scoped NNReal
set_option maxHeartbeats 230000

variable {l r R : ℝ} {F : ℝ → ℝ → ℝ}
    (p : Sweep R (Function.uncurry F) (rectangle l r))
    {g : ℝ → ℝ} (hc : Continuous g) (hs : MapsTo g (Icc 0 1) (Icc 0 1))

def pull (p : Sweep R (Function.uncurry F) (rectangle l r))
    (hc : Continuous g) (hs : MapsTo g (Icc 0 1) (Icc 0 1)) :
    Sweep R (Function.uncurry (F ∘ g)) (rectangle l r) where
  I := p.I
  compact := p.compact
  first := p.first
  last := p.last
  time := p.time
  start := p.start
  finish := p.finish
  stop z := p.stop (g z.1,z.2)
  stops z hz := p.stops (g z.1,z.2) ⟨hs hz.1,hz.2⟩
  q z := p.q (g z.1,z.2)
  positive z hz := p.positive (g z.1,z.2) ⟨hs hz.1,hz.2⟩
  variance := p.variance.comp ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨hs hz.1,hz.2⟩)
  a z := p.a ((g z.1.1,z.1.2),z.2)
  visible := p.visible.comp (f := fun z : (ℝ × ℝ) × ℝ => ((g z.1.1,z.1.2),z.2))
    (by fun_prop) (fun z hz => ⟨⟨hs hz.1.1,hz.1.2⟩,hz.2⟩)
  exit z hz := p.exit (g z.1,z.2) ⟨hs hz.1,hz.2⟩
  output z hz := p.output (g z.1,z.2) ⟨hs hz.1,hz.2⟩
  radial z hz := p.radial (g z.1,z.2) ⟨hs hz.1,hz.2⟩

def Surface.pullback (h : Surface F l r) (hc : Continuous g)
    (hs : MapsTo g (Icc 0 1) (Icc 0 1)) (hl : ∀ t u, |g t - g u| ≤ |t-u|) :
    Surface (F ∘ g) l r where
  B := h.B
  pos := h.pos
  order := h.order
  p := pull h.p hc hs
  left t ht := h.left _ (hs ht)
  right t ht := h.right _ (hs ht)
  local_estimate t ht x hx hz := by
    obtain ⟨δ,κ,C,hδ,hκ,hC,h₁,h₂⟩ := h.local_estimate _ (hs ht) x hx hz
    refine ⟨δ,κ,C,hδ,hκ,hC,fun u hu hu' => h₁ _ (hs hu) ((hl u t).trans_lt hu'),?_⟩
    intro s hS hst u hu hut y hy hyx
    exact (h₂ _ (hs hS) ((hl s t).trans_lt hst) _ (hs hu) ((hl u t).trans_lt hut)
      _ hy hyx).trans (mul_le_mul_of_nonneg_left (hl s u) hC)

theorem reached_zero {x t : ℝ} (hR : 0 < R)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc l r) (hz : Reaches p t x) : F t x = 0 := by
  change Function.uncurry F (t,x) = 0
  rw [p.output _ ⟨ht,hx⟩,hz.1,hz.2.1,zero_div,clip,
    min_eq_right (by linarith),max_eq_right (by linarith)]

theorem Surface.unique (h : Surface F l r) {x y t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hx' : Reaches h.p t x) (hy' : Reaches h.p t y) :
    x = y := by
  obtain ⟨_,_,_,hu⟩ := h.strip.root ht
  exact (hu _ hx (reached_zero h.p h.pos ht hx hx')).trans
    (hu _ hy (reached_zero h.p h.pos ht hy hy')).symm

end Critical.Secant.Mass

