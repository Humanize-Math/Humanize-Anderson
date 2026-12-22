import Critical.Center

/-!
# Centers from escape along moving masses

Individual bounded physical profiles need not be known to decay at infinity.
Cut them down by a positive envelope which is at least one on the growing
normalized interval. Escape forces every change to occur below half height
eventually, so the center and both integrals are preserved exactly.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace Critical

private def taper (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) + 1) / (1 + |x|)

private theorem taper_profile (n : ℕ) : Profile (taper n) := by
  refine ⟨continuous_const.div (continuous_const.add continuous_id.abs)
    (fun x => ne_of_gt (by positivity)), fun x => by unfold taper; positivity, ?_⟩
  have ht : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using
      (tendsto_norm_cocompact_atTop : Tendsto norm (cocompact ℝ) atTop)
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (fun x => le_add_of_nonneg_left zero_le_one) ht)

private theorem escape_outside {Q : ℕ → ℝ → ℝ}
    (he : ∀ a : ℕ → ℝ, Tendsto (fun n => |a n|) atTop atTop →
      Tendsto (fun n => Q n (a n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n : ℝ) < |x| → Q n x ≤ ε := by
  by_contra ht
  have hb : ∃ᶠ n : ℕ in atTop, ¬∀ x : ℝ, (n : ℝ) < |x| → Q n x ≤ ε := by
    simpa only [Filter.Frequently, not_not] using ht
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hb
  push_neg at hbad
  choose a ha hu using hbad
  have habs : Tendsto (fun n => |a n|) atTop atTop := tendsto_atTop_mono
    (fun n => (ha n).le) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hl : Tendsto (fun n => Q (φ n) (a n)) atTop (𝓝 0) :=
    reindex_moving (u := Q) (l := comap abs atTop)
      (fun m h => he m (tendsto_comap_iff.mp h)) hφ (tendsto_comap_iff.mpr habs)
  exact (not_le_of_gt hε) (ge_of_tendsto hl (Eventually.of_forall fun n => (hu n).le))

private theorem weight_of_cut {F G : ℝ → ℝ} (hG : Profile G)
    (hGF : ∀ y, G y ≤ F y) (h : ∀ y, G y = F y ∨ F y ≤ height G / 2) :
    weight F = weight G := by
  have hF (y : ℝ) : F y ≤ height G := by
    rcases h y with hy | hy
    · exact hy ▸ hG.le_height y
    · exact hy.trans (half_le_self hG.height_pos.le)
  obtain ⟨x, hx, _⟩ := hG.maximum
  have he : IsGreatest (Set.range F) (height G) := by
    refine ⟨⟨x, le_antisymm (hF x) (hx ▸ hGF x)⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hF y
  have heq : height F = height G := he.csSup_eq
  funext y
  rw [weight, weight, heq]
  rcases h y with hy | hy
  · rw [hy]
  · rw [max_eq_right (sub_nonpos.mpr hy), max_eq_right (sub_nonpos.mpr ((hGF y).trans hy))]

/-- Center convergence and eventual well-definedness of both integrals
require only escape along sequences and bounded continuous profiles. -/
theorem center_moving_bounded {P : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {b s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hf : ∀ n, Continuous (F n))
    (hl : ∀ n x, 0 < F n x) (hu : ∀ n x, F n x ≤ 1) (hp : ∀ x, 0 < P x)
    (hm : ∀ (a : ℕ → ℝ) (m : ℝ), Tendsto a atTop (𝓝 m) →
      Tendsto (fun n => F n (b n + s n * a n)) atTop (𝓝 (P m)))
    (he : ∀ a : ℕ → ℝ, Tendsto (fun n => |a n|) atTop atTop →
      Tendsto (fun n => F n (b n + s n * a n)) atTop (𝓝 0)) :
    Profile P ∧ Tendsto (fun n => (center (F n) - b n) / s n) atTop (𝓝 (center P)) ∧
      ∀ᶠ n in atTop, Integrable (weight (F n)) ∧ Integrable (fun x => x * weight (F n) x) ∧
        0 < ∫ x, weight (F n) x := by
  let G (n : ℕ) (y : ℝ) := min (F n y) (taper n ((y - b n) / s n))
  have hGF (n : ℕ) (y : ℝ) : G n y ≤ F n y := min_le_left _ _
  have hG (n : ℕ) : Profile (G n) := by
    have ht : Profile (fun y => taper n ((y - b n) / s n)) := by
      convert (taper_profile n).affine (-(b n) / s n) (inv_pos.mpr (hs n)) using 1
      funext y
      congr 1
      ring
    exact ⟨(hf n).min ht.1, fun y => lt_min (hl n y) (ht.2.1 y),
      squeeze_zero (fun y => (lt_min (hl n y) (ht.2.1 y)).le)
        (fun _ => min_le_right _ _) ht.2.2⟩
  let Q (n : ℕ) (x : ℝ) := G n (b n + s n * x)
  have hQ (n : ℕ) : Profile (Q n) := (hG n).affine _ (hs n)
  have agree (n : ℕ) (x : ℝ) (hx : |x| ≤ (n : ℝ)) :
      Q n x = F n (b n + s n * x) := by
    apply min_eq_left
    refine (hu _ _).trans ?_
    unfold taper
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hs n).ne',
      le_div_iff₀ (by positivity)]
    linarith
  have hmQ (a : ℕ → ℝ) (m : ℝ) (ha : Tendsto a atTop (𝓝 m)) :
      Tendsto (fun n => Q n (a n)) atTop (𝓝 (P m)) := by
    apply (hm a m ha).congr'
    filter_upwards [ha.abs.eventually (ge_mem_nhds (show |m| < |m| + 1 by linarith)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|m| + 1))] with n hn hn'
    exact (agree n (a n) (hn.trans hn')).symm
  have heQ (a : ℕ → ℝ) (ha : Tendsto (fun n => |a n|) atTop atTop) :
      Tendsto (fun n => Q n (a n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => ((hQ n).2.1 _).le) (fun n => hGF n _) (he a ha)
  obtain ⟨hP, hc⟩ := tendsto_center_moving hQ hp hmQ heQ
  have hw : ∀ᶠ n in atTop, weight (F n) = weight (G n) := by
    have htail := escape_outside (Q := fun n x => F n (b n + s n * x)) he
      (show 0 < P 0 / 4 by linarith [hp 0])
    filter_upwards [htail, (hmQ (fun _ => 0) 0 tendsto_const_nhds).eventually
      (le_mem_nhds (half_lt_self (hp 0)))] with n hn hn0
    have hheight : P 0 / 2 ≤ height (G n) :=
      (show P 0 / 2 ≤ Q n 0 from hn0).trans ((hG n).le_height _)
    apply weight_of_cut (hG n) (hGF n)
    intro y
    have hy : b n + s n * ((y - b n) / s n) = y := by
      rw [mul_div_cancel₀ _ (hs n).ne', add_sub_cancel]
    rcases le_or_gt |(y - b n) / s n| (n : ℝ) with h | h
    · left
      simpa only [Q, hy] using agree n _ h
    · right
      have hy' := hn _ h
      rw [hy] at hy'
      linarith
  refine ⟨hP, hc.congr' ?_, ?_⟩
  · filter_upwards [hw] with n hn
    change center (fun x => G n (b n + s n * x)) = (center (F n) - b n) / s n
    rw [center_affine (hG n) _ (hs n)]
    unfold center
    rw [hn]
  · filter_upwards [hw] with n hn
    rw [hn]
    exact ⟨(hG n).integrable_weight, (hG n).integrable_moment, (hG n).mass_pos⟩


end Critical
