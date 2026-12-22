import Critical.MassLift

/-! Lemma 10.4 with a separately chosen extension for every mass segment.
The local derivative is used only via its integrated bound at the two
endpoints. After that step the compactness argument uses the original
function throughout. -/
noncomputable section
namespace Critical.Secant.Mass
open Set Filter Topology
open scoped NNReal
set_option maxHeartbeats 410000

/-- No compatibility between extensions on different segments is required. -/
def SegmentSlope (f : ℝ → ℝ) (κ a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, EqOn g f (Icc a b) ∧ Slope g κ a b

theorem SegmentSlope.bound {f : ℝ → ℝ} {κ a b : ℝ}
    (h : SegmentSlope f κ a b) (hab : a ≤ b) :
    f b - f a ≤ -κ * (b-a) := by
  obtain ⟨g,hg,hs⟩ := h
  have hd := hs.bound hab
  rw [hg (right_mem_Icc.mpr hab),hg (left_mem_Icc.mpr hab)] at hd
  exact hd

/-- Only rectangles around zeros require the quantitative estimates.
The radius and both constants may vary with the zero. -/
structure LocalStrip (f : ℝ → ℝ → ℝ) (l r : ℝ) : Prop where
  order : l ≤ r
  cont : ContinuousOn (Function.uncurry f) (Icc 0 1 ×ˢ Icc l r)
  left : ∀ t ∈ Icc 0 1, 0 < f t l
  right : ∀ t ∈ Icc 0 1, f t r < 0
  local_estimate : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, f t x = 0 →
    ∃ δ κ C : ℝ, 0 < δ ∧ 0 < κ ∧ 0 ≤ C ∧
      (∀ s ∈ Icc 0 1, |s-t| < δ → ∀ y ∈ Icc l r, |y-x| < δ →
        ∀ z ∈ Icc l r, |z-x| < δ → y ≤ z → SegmentSlope (f s) κ y z) ∧
      (∀ s ∈ Icc 0 1, |s-t| < δ → ∀ u ∈ Icc 0 1, |u-t| < δ →
        ∀ y ∈ Icc l r, |y-x| < δ → |f s y - f u y| ≤ C * |s-u|)

namespace LocalStrip
variable {f : ℝ → ℝ → ℝ} {l r : ℝ}

theorem root (h : LocalStrip f l r) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ x ∈ Ioo l r, f t x = 0 ∧ ∀ y ∈ Icc l r, f t y = 0 → y = x := by
  have hc : ContinuousOn (f t) (Icc l r) :=
    h.cont.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht,hx⟩)
  have hd : Coordinates.Down (f t) l r 0 := by
    refine Coordinates.Down.of_slope ?_
    intro x hx hfx
    obtain ⟨δ,κ,C,hδ,hκ,-,hs,-⟩ := h.local_estimate t ht x hx hfx
    have H := hs t ht (by simpa only [sub_self,abs_zero] using hδ)
    have hxx : |x-x| < δ := by simpa only [sub_self,abs_zero] using hδ
    refine ⟨δ,κ,hδ,hκ,?_⟩
    intro z hz hzx
    rcases le_total x z with he | he
    · have hsec := (H x hx hxx z hz hzx he).bound he
      linarith only [mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr he)]
    · have hsec := (H z hz hzx x hx hxx he).bound he
      linarith only [mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr he)]
  obtain ⟨x,⟨hx,hfx⟩,hu⟩ := Coordinates.mass_unique h.order hc
    (h.left t ht).le (h.right t ht).le hd
  refine ⟨x,⟨?_,?_⟩,hfx,fun y hy hfy => hu y ⟨hy,hfy⟩⟩
  · exact hx.1.lt_of_ne (fun he => (h.left t ht).ne' (he.symm ▸ hfx))
  · exact hx.2.lt_of_ne (fun he => (h.right t ht).ne (he ▸ hfx))

private def graph (f : ℝ → ℝ → ℝ) (l r : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ Icc l r) ∩ Function.uncurry f ⁻¹' {0}

private theorem compact (h : LocalStrip f l r) : IsCompact (graph f l r) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (h.cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      isClosed_singleton) inter_subset_left

private theorem local_pair (h : LocalStrip f l r) {p : ℝ × ℝ} (hp : p ∈ graph f l r) :
    ∃ (L : ℝ≥0) (U : Set (ℝ × ℝ)), IsOpen U ∧ p ∈ U ∧
      ∀ a ∈ U, a ∈ graph f l r → ∀ b ∈ U, b ∈ graph f l r →
        |a.2-b.2| ≤ L * |a.1-b.1| := by
  obtain ⟨δ,κ,C,hδ,hκ,hC,hs,hm⟩ := h.local_estimate _ hp.1.1 _ hp.1.2 hp.2
  refine ⟨⟨C/κ,div_nonneg hC hκ.le⟩,Metric.ball p δ,Metric.isOpen_ball,
    Metric.mem_ball_self hδ,?_⟩
  intro a ha hfa b hb hfb
  have ha' : |a.1-p.1| < δ ∧ |a.2-p.2| < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using ha
  have hb' : |b.1-p.1| < δ ∧ |b.2-p.2| < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using hb
  have h₁ : f a.1 a.2 = 0 := hfa.2
  have h₂ : f b.1 b.2 = 0 := hfb.2
  have hparam := hm a.1 hfa.1.1 ha'.1 b.1 hfb.1.1 hb'.1 b.2 hfb.1.2 hb'.2
  have hsl := hs a.1 hfa.1.1 ha'.1
  change |a.2-b.2| ≤ C/κ * |a.1-b.1|
  rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
  rcases le_total a.2 b.2 with he | he
  · have hh := (hsl a.2 hfa.1.2 ha'.2 b.2 hfb.1.2 hb'.2 he).bound he
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [hh,h₁,h₂,(abs_le.mp hparam).1]
  · have hh := (hsl b.2 hfb.1.2 hb'.2 a.2 hfa.1.2 ha'.2 he).bound he
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [hh,h₁,h₂,(abs_le.mp hparam).2]

private theorem uniform (h : LocalStrip f l r) :
    ∃ K : ℝ≥0, ∀ z ∈ graph f l r ×ˢ graph f l r,
      |z.1.2-z.2.2| ≤ K * |z.1.1-z.2.1| := by
  let G := graph f l r
  let P (u : Set ((ℝ × ℝ) × (ℝ × ℝ))) := ∃ K : ℝ≥0,
    ∀ z ∈ u, |z.1.2-z.2.2| ≤ K * |z.1.1-z.2.1|
  change P (G ×ˢ G)
  refine (h.compact.prod h.compact).induction_on (p := P) ⟨0,fun _ hz => hz.elim⟩ ?_ ?_ ?_
  · rintro u v huv ⟨K,hK⟩
    exact ⟨K,fun z hz => hK z (huv hz)⟩
  · rintro u v ⟨K,hK⟩ ⟨L,hL⟩
    refine ⟨max K L,?_⟩
    rintro z (hz | hz)
    · exact (hK z hz).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_left _ _)) (abs_nonneg _))
    · exact (hL z hz).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right _ _)) (abs_nonneg _))
  · rintro ⟨⟨t,x⟩,⟨s,y⟩⟩ ⟨ha,hb⟩
    by_cases he : t = s
    · subst s
      obtain ⟨m,-,-,hu⟩ := h.root (t := t) ha.1.1
      have hy : y = x := (hu y hb.1.2 hb.2).trans (hu x ha.1.2 ha.2).symm
      subst y
      obtain ⟨K,U,ho,hm,hK⟩ := h.local_pair ha
      have hh := ho.mem_nhds hm
      refine ⟨(U ×ˢ U) ∩ (G ×ˢ G),inter_mem
        (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hh hh)) self_mem_nhdsWithin,K,?_⟩
      intro z hz
      exact hK _ hz.1.1 hz.2.1 _ hz.1.2 hz.2.2
    · obtain ⟨n,hn⟩ := exists_nat_gt (|x-y| / |t-s|)
      let U := {z : (ℝ × ℝ) × (ℝ × ℝ) | |z.1.2-z.2.2| < n * |z.1.1-z.2.1|}
      have hu : IsOpen U := by
        apply isOpen_lt <;> fun_prop
      have hm : ((t,x),(s,y)) ∈ U := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mp hn
      refine ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hm),(n:ℝ≥0),?_⟩
      intro z hz
      rw [NNReal.coe_natCast]
      exact le_of_lt hz

theorem lift (h : LocalStrip f l r) :
    ∃ m : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzOnWith L m (Icc 0 1)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, m t ∈ Ioo l r ∧ f t (m t) = 0 ∧
        ∀ y ∈ Icc l r, f t y = 0 → y = m t := by
  have hex (t : ℝ) : ∃ x : ℝ, t ∈ Icc 0 1 →
      x ∈ Ioo l r ∧ f t x = 0 ∧ ∀ y ∈ Icc l r, f t y = 0 → y = x := by
    by_cases ht : t ∈ Icc 0 1
    · obtain ⟨x,hx⟩ := h.root ht
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun ht' => (ht ht').elim⟩
  choose m hm using hex
  have hm' (t : ℝ) (ht : t ∈ Icc 0 1) : (t,m t) ∈ graph f l r :=
    ⟨⟨ht,Ioo_subset_Icc_self (hm t ht).1⟩,(hm t ht).2.1⟩
  obtain ⟨L,hL⟩ := h.uniform
  refine ⟨m,⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩,hm⟩
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq]
  exact hL ((t,m t),(s,m s)) ⟨hm' t ht,hm' s hs⟩

/-- The extension is constant on both exterior rays and preserves
the Lipschitz constant of the segment. -/
theorem global_lift (h : LocalStrip f l r) :
    ∃ m : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L m) ∧
      ∀ t ∈ Icc (0:ℝ) 1, m t ∈ Ioo l r ∧ f t (m t) = 0 ∧
        ∀ y ∈ Icc l r, f t y = 0 → y = m t := by
  obtain ⟨m,⟨L,hL⟩,hm⟩ := h.lift
  let c : ℝ → ℝ := fun t => min (max t 0) 1
  have hc : LipschitzWith 1 c := (LipschitzWith.id.max_const 0).min_const 1
  have hr (t : ℝ) : c t ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  refine ⟨m ∘ c,⟨L,LipschitzWith.of_dist_le_mul ?_⟩,?_⟩
  · intro x y
    have hd := hc.dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at hd
    exact (hL.dist_le_mul _ (hr x) _ (hr y)).trans (mul_le_mul_of_nonneg_left hd L.property)
  · intro t ht
    have he : c t = t := by rw [show c t = min (max t 0) 1 by rfl,
      max_eq_left ht.1,min_eq_left ht.2]
    rw [Function.comp_apply,he]
    exact hm t ht

end LocalStrip
end Critical.Secant.Mass
