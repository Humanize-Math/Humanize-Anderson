import Critical.MassInteriorLevel

/-! Displacement of two masses for a stopped trajectory.
No derivative at an exit is needed. -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000
variable {l r R κ C t x y : ℝ} {F : ℝ → ℝ → ℝ}
  {p : Sweep R (Function.uncurry F) (rectangle l r)}
  (h : TerminalEstimate p κ C)
  (hl : ∀ s ∈ Icc (0:ℝ) 1, R < F s l)
  (hr : ∀ s ∈ Icc (0:ℝ) 1, F s r < -R) (ht : t ∈ Icc 0 1)

include h hl hr ht

theorem TerminalEstimate.no_exit (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hu : |F t x| < R) (hv : |F t y| < R) {z : ℝ} (hz : z ∈ Icc x y) :
    z ∈ Ioo l r ∧ |F t z| < R := by
  have hR := (abs_nonneg _).trans_lt hu
  have hc : ContinuousOn (F t) (Icc l r) :=
    (p.joint hR).comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  have he {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (he : |F t a| < R)
      (hf : F t b = F t a) : b = a := by
    obtain ⟨m,_,hm⟩ := h.level_graph he (ha.1.trans ha.2)
      (fun s hs => (abs_lt.mp he).2.trans (hl s hs))
      (fun s hs => (hr s hs).trans (abs_lt.mp he).1)
    exact ((hm t ht).2.2 b hb hf).trans ((hm t ht).2.2 a ha rfl).symm
  have hz' : z ∈ Ioo l r := ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
  refine ⟨hz',abs_lt.mpr ⟨?_,?_⟩⟩
  · by_contra! hlow
    have hzy : z < y := hz.2.lt_of_ne (by
      intro hzy; subst z; exact (not_lt.mpr hlow) (abs_lt.mp hv).1)
    obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hz'.1.le
      (hc.mono (Icc_subset_Icc le_rfl hz'.2.le))
      (show F t y ∈ Icc (F t z) (F t l) from
        ⟨hlow.trans (abs_lt.mp hv).1.le,(abs_lt.mp hv).2.le.trans (hl t ht).le⟩)
    exact (hb.2.trans_lt hzy).ne
      (he (Ioo_subset_Icc_self hy) ⟨hb.1,hb.2.trans hz'.2.le⟩ hv hb')
  · by_contra! hhigh
    have hxz : x < z := hz.1.lt_of_ne (by
      intro hxz; subst z; exact (not_lt.mpr hhigh) (abs_lt.mp hu).2)
    obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hz'.2.le
      (hc.mono (Icc_subset_Icc hz'.1.le le_rfl))
      (show F t x ∈ Icc (F t r) (F t z) from
        ⟨(hr t ht).le.trans (abs_lt.mp hu).1.le,(abs_lt.mp hu).2.le.trans hhigh⟩)
    exact (hxz.trans_le hb.1).ne'
      (he (Ioo_subset_Icc_self hx) ⟨hz'.1.le.trans hb.1,hb.2⟩ hu hb')

theorem TerminalEstimate.ordered (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hu : |F t x| < R) (hv : |F t y| < R) (hxy : x ≤ y) :
    κ * (y-x) ≤ F t x - F t y := by
  have hR := (abs_nonneg _).trans_lt hu
  have hn := fun z hz => h.no_exit hl hr ht hx hy hu hv (z := z) hz
  obtain ⟨K,hK⟩ := h.mass t ht
  have hs := stretch_lip p ht hR (hx.1.trans hx.2).le hK
  have hc : ContinuousOn (F t) (Icc l r) :=
    (p.joint hR).comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  have hh : Slope (stretch F l r t) κ x y := by
    refine slope_from_terminal (G := final p t) hs ?_ ?_
    · intro z hz
      have hi := (hn z hz).1
      have ha := (hc.continuousAt (Icc_mem_nhds hi.1 hi.2)).abs
      filter_upwards [isOpen_Ioo.mem_nhds hi,ha.eventually (gt_mem_nhds (hn z hz).2)]
        with b hb hb'
      rw [stretch,clamp_id (Ioo_subset_Icc_self hb)]
      exact final_eq p ht (Ioo_subset_Icc_self hb) (hb'.trans (by linarith only [hR]))
    filter_upwards [h.bound t ht] with b hb
    exact fun h => hb (hn b h).1 (hn b h).2
  have hg := hh.bound hxy
  rw [stretch,stretch,clamp_id (Ioo_subset_Icc_self hy),clamp_id (Ioo_subset_Icc_self hx)] at hg
  linarith only [hg]

theorem TerminalEstimate.terminal_displacement (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hu : |F t x| < R) (hv : |F t y| < R) :
    κ * |x-y| ≤ |F t x - F t y| := by
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (h.ordered hl hr ht hx hy hu hv hxy).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_sub_comm]
  exact (h.ordered hl hr ht hy hx hv hu hyx).trans (le_abs_self _)

end Critical.Secant.Mass
