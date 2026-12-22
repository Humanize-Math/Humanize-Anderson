import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical coordinates

The terminal mean need only decrease *near* each interior crossing.
-/

noncomputable section
namespace Critical.Coordinates
open Set

variable {l r b : ℝ} {f : ℝ → ℝ}

/-- The two strict signs supplied by the local mass slope in §7. -/
def Down (f : ℝ → ℝ) (l r b : ℝ) : Prop :=
  ∀ x ∈ Icc l r, f x = b → ∃ δ > 0, ∀ z ∈ Icc l r, |z-x| < δ →
    (x < z → f z < b) ∧ (z < x → b < f z)

theorem Down.of_slope
    (hs : ∀ x ∈ Icc l r, f x = b → ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
      ∀ z ∈ Icc l r, |z-x| < δ → (f z - f x) * (z-x) ≤ -κ * (z-x)^2) :
    Down f l r b := by
  intro x hx hfx
  obtain ⟨δ,κ,hδ,hκ,h⟩ := hs x hx hfx
  refine ⟨δ,hδ,fun z hz hzx => ?_⟩
  have hh := h z hz hzx
  rw [hfx] at hh
  constructor
  · intro hlt
    have hu := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ) (sq_pos_of_pos (sub_pos.mpr hlt))
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hbad)
      (sub_nonneg.mpr hlt.le))) (hh.trans_lt hu)
  · intro hlt
    have hu := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbad)
      (sub_nonpos.mpr hlt.le))) (hh.trans_lt hu)

/-- If two distinct crossings existed, take the first return to the
target after the value became strictly smaller. A point just to its left
forces a still earlier return. -/
theorem Down.no_return (hd : Down f l r b) (hc : ContinuousOn f (Icc l r))
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hfx : f x = b) (hfy : f y = b)
    (hxy : x < y) : False := by
  obtain ⟨δ,hδ,hx'⟩ := hd x hx hfx
  obtain ⟨z,hxz,hz⟩ := exists_between (lt_min hxy (show x < x+δ by linarith))
  obtain ⟨hzy,hδ'⟩ := lt_min_iff.mp hz
  have hz' : z ∈ Icc l r := ⟨hx.1.trans hxz.le,hzy.le.trans hy.2⟩
  have hfz := (hx' z hz' (by rw [abs_of_pos (sub_pos.mpr hxz)]; linarith)).1 hxz
  have hcz := hc.mono (Icc_subset_Icc hz'.1 hy.2)
  have hk : IsCompact (Icc z y ∩ f ⁻¹' {b}) := isCompact_Icc.of_isClosed_subset
    (hcz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w,hw⟩ := hk.exists_isLeast ⟨y,⟨hzy.le,le_rfl⟩,hfy⟩
  have hfw : f w = b := hw.1.2
  have hw' : w ∈ Icc z y := hw.1.1
  have hzw := lt_of_le_of_ne hw'.1 (fun he => hfz.ne (he.symm ▸ hfw))
  obtain ⟨ε,hε,hw''⟩ := hd w ⟨hz'.1.trans hw'.1,hw'.2.trans hy.2⟩ hfw
  obtain ⟨t,ht,htw⟩ := exists_between (max_lt hzw (show w-ε < w by linarith))
  obtain ⟨hzt,hε'⟩ := max_lt_iff.mp ht
  have hty := htw.le.trans hw'.2
  have hft := (hw'' t ⟨hz'.1.trans hzt.le,hty.trans hy.2⟩
    (by rw [abs_of_neg (sub_neg.mpr htw)]; linarith)).2 htw
  obtain ⟨v,hv,hfv⟩ := intermediate_value_Icc hzt.le
    (hcz.mono (Icc_subset_Icc le_rfl hty)) (show b ∈ Icc (f z) (f t) from ⟨hfz.le,hft.le⟩)
  have hwv : w ≤ v := hw.2 ⟨⟨hv.1,hv.2.trans hty⟩,hfv⟩
  exact (not_le_of_gt htw) (hwv.trans hv.2)

theorem mass_unique (hlr : l ≤ r) (hc : ContinuousOn f (Icc l r)) (hl : b ≤ f l)
    (hr : f r ≤ b) (hd : Down f l r b) : ∃! x, x ∈ Icc l r ∧ f x = b := by
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc' hlr hc (show b ∈ Icc (f r) (f l) from ⟨hr,hl⟩)
  refine ⟨x, ⟨hx,hfx⟩,?_⟩
  rintro y ⟨hy,hfy⟩
  rcases lt_trichotomy y x with h | h | h
  · exact (hd.no_return hc hy hx hfy hfx h).elim
  · exact h
  · exact (hd.no_return hc hx hy hfx hfy h).elim

/-- Inverting the mass coordinate locally. Allow both a change of
target and a change of the other parameters. -/
theorem mass_stability {g : ℝ → ℝ} {x y κ E : ℝ} (hk : 0 < κ)
    (hs : κ*|x-y| ≤ |f x-f y|) (hg : |f y-g y| ≤ E) :
    |x-y| ≤ (|f x-g y| + E)/κ := by
  rw [le_div_iff₀ hk, mul_comm]
  exact hs.trans ((abs_sub_le _ (g y) _).trans (add_le_add le_rfl ((abs_sub_comm _ _).le.trans hg)))

/-- The factor d obeys d'/d = -tr(G⁻¹J)/2. The trace term cancels
exactly in the variation of the reciprocal physical coordinate. -/
theorem reciprocal_tangent {d q : ℝ → ℝ} {t τ dy : ℝ}
    (hd : 0 < d t) (hq : 0 < q t)
    (hd' : HasDerivAt d (-(d t)*τ/2) t)
    (hq' : HasDerivAt q (q t * (τ/2 - dy / (d t * q t)⁻¹)) t) :
    HasDerivAt (fun s => (d s * q s)⁻¹) dy t := by
  convert (hd'.mul hq').inv (mul_pos hd hq).ne' using 1
  field_simp
  ring

/-- The homogeneous estimate in the proof of (naturalbound). -/
theorem natural_bound {u m D C ε : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (he : ε ≤ 1 / 2) (h : m+D ≤ C*u + ε*(u+m+D)) :
    m + D ≤ (2*C+1) * u := by
  linarith only [h,mul_le_mul_of_nonneg_right he (add_nonneg (add_nonneg hu hm) hD)]

abbrev Kinetic := Fin 10 → ℝ

/-- Small perturbations of the identity on the terminal physical
coordinates remain invertible, with a quantitative lower norm bound. -/
theorem coordinate_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) {ε : ℝ} (he : ε < 1)
    (ht : ∀ x, ‖T x - x‖ ≤ ε * ‖x‖) :
    Function.Bijective T ∧ ∀ x, (1-ε)*‖x‖ ≤ ‖T x‖ := by
  have lower (x : E) : (1-ε)*‖x‖ ≤ ‖T x‖ := by
    have hu := norm_sub_norm_le x (T x)
    rw [norm_sub_rev] at hu
    linarith only [hu,ht x]
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x h
    have hl := lower x
    rw [h,norm_zero] at hl
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hl (sub_pos.mpr he))
  exact ⟨⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,lower⟩


/-- Four axis probes and six two-axis probes, divided by (2π)².
The ten input values are stored in the upper triangle of a symmetric
table. Its diagonal holds the single-axis measurements. -/
def extract (p : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :=
  if i = j then p i i else (p i j - p i i - p j j) / 2

theorem extract_symmetric (p : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, p i j = p j i)
    (i j : Fin 4) : extract p i j = extract p j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [extract, if_neg h, if_neg (Ne.symm h)]
    rw [hs i j]
    ring

theorem extract_unique (p : Fin 4 → Fin 4 → ℝ) :
    ∃! z : Fin 4 → Fin 4 → ℝ, (∀ i, z i i = p i i) ∧
      ∀ i j, i ≠ j → z i i + 2*z i j + z j j = p i j := by
  refine ⟨extract p,⟨by simp [extract],?_⟩,?_⟩
  · intro i j h
    simp only [extract, if_neg h, if_true]
    ring
  · rintro z ⟨hd,hc⟩
    funext i j
    by_cases h : i = j
    · subst j
      simp [extract,hd]
    · simp only [extract,if_neg h]
      linarith only [hd i,hd j,hc i j h]

/-- First variation of Y = 1/(d b), with both the measurement matrix
and the covariance allowed to vary. -/
theorem reciprocal_variation {d b : ℝ → ℝ} {t u v : ℝ}
    (hd : 0 < d t) (hb : 0 < b t)
    (hd' : HasDerivAt d u t) (hb' : HasDerivAt b v t) :
    HasDerivAt (fun s => (d s * b s)⁻¹)
      (-v / (d t * b t^2) - u / (d t^2 * b t)) t := by
  convert (hd'.mul hb').inv (mul_pos hd hb).ne' using 1
  field_simp
  ring

/-- Differentiate the displayed variation with respect to the logarithmic
radius. Substitution of both equations of (linode) cancels *all* terms
involving the leading Riccati flow, even for a moving reference. -/
theorem variation_flow {b v : ℝ → ℝ} {d u t R₀ R₁ : ℝ}
    (hd : 0 < d) (hb : 0 < b t)
    (hb' : HasDerivAt b (d*b t^2 + R₀) t)
    (hv' : HasDerivAt v (2*d*b t*v t + u*b t^2 + R₁) t) :
    HasDerivAt (fun s => -v s / (d * b s^2) - u / (d^2 * b s))
      (-R₁ / (d * b t^2) + (2*v t / (d*b t^3) + u / (d^2*b t^2))*R₀) t := by
  have h₁ := hv'.neg.div ((hb'.pow 2).const_mul d) (by positivity)
  have h₂ := (hasDerivAt_const t u).div (hb'.const_mul (d^2)) (by positivity)
  convert h₁.sub h₂ using 1
  field_simp
  ring

end Critical.Coordinates
