import Critical.Coordinates
import Critical.Comparison
import FixedMass.GaussianContourLipschitz

/-!
# From tangent measurements to the fast comparison

Pieces of a lifted segment are parametrized by [0,1] and continued
constantly off that interval. Both replacements at the endpoints and
changes of scheme at interior vertices are charged as jumps. The same
integration argument with zero prescribed velocity applies to the held
coordinates on a transport path.
-/

noncomputable section
namespace Critical.Secant
open Set Filter MeasureTheory
open scoped Interval NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- One lifted piece, with constant *physical* velocity v. The measured
curve may have exceptional points of nondifferentiability. -/
structure Piece (f : ℝ → F) (v : F) (B : ℝ) : Prop where
  cont : Continuous f
  lip : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (1+1))
  diff : ∃ f' : ℝ → F, (∀ᵐ t : ℝ, HasDerivAt f (f' t) t) ∧
    ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖f' t - v‖ ≤ B

theorem Piece.bound {f : ℝ → F} {v : F} {B : ℝ} (h : Piece f v B) :
    ‖(f 1 - f 0) - v‖ ≤ B := by
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨f',hf,hb⟩ := h.diff
  let g := fun t : ℝ => f t - t • v
  have hc : Continuous g := h.cont.sub (continuous_id.smul continuous_const)
  have hl : LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm,mul_comm]
    rfl
  have hd : ∀ᵐ t : ℝ, HasDerivAt g (f' t-v) t := by
    filter_upwards [hf] with t ht
    simpa [g] using ht.sub ((hasDerivAt_id' t).smul_const v)
  have he := FixedMass.interval_integral_eq_sub_of_ae_deriv_lipschitz
    zero_le_one hc (hK.sub hl.lipschitzOnWith) hd
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun t => f' t - v) hb
  rw [he] at hh
  simpa [g, sub_right_comm (f 1) v (f 0)] using hh

/-- Integrate the mixed derivative along the line of measurement
matrices. At the initial anchor the linearized leading flow gives A.
The cost B includes the length of the change of measurement. -/
theorem Piece.of_mixed {f f' : ℝ → F} {v : F} {A B : ℝ}
    (hc : Continuous f) (hl : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (1+1)))
    (hf : ∀ᵐ t : ℝ, HasDerivAt f (f' t) t)
    (hm : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ∃ h : ℝ → F,
      h 1 = f' t ∧ ‖h 0 - v‖ ≤ A ∧ Piece h 0 B) :
    Piece f v (A+B) := by
  refine ⟨hc,hl,f',hf,?_⟩
  filter_upwards [hm] with t ht
  intro hi
  obtain ⟨h,hh,ha,hb⟩ := ht hi
  have hu := hb.bound
  rw [sub_zero,hh] at hu
  have hl' := dist_triangle (f' t) (h 0) v
  simp only [dist_eq_norm] at hl'
  linarith only [hl',ha,hu]

/-- An affine segment, including the degenerate (held coordinates)
case. θ gives the relative lengths, and the total switching cost is J. -/
def Chain (x y v : F) (A J : ℝ) : Prop :=
  ∃ (k : ℕ) (z : ℕ → F) (f : ℕ → ℝ → F) (θ e : ℕ → ℝ),
    z 0 = x ∧ z k = y ∧
    (∑ i ∈ Finset.range k, θ i) = 1 ∧ (∑ i ∈ Finset.range k, e i) ≤ J ∧
    ∀ i < k, 0 ≤ θ i ∧ Piece (f i) (θ i • v) (θ i * A) ∧
      ‖z (i+1) - f i 1‖ + ‖f i 0 - z i‖ ≤ e i

theorem Chain.bound {x y v : F} {A J : ℝ} (h : Chain x y v A J) :
    ‖(y-x) - v‖ ≤ A + J := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  have hprefix (m : ℕ) (hm : m ≤ k) :
      ‖(z m - z 0) - (∑ i ∈ Finset.range m, θ i) • v‖ ≤
        (∑ i ∈ Finset.range m, θ i) * A + ∑ i ∈ Finset.range m, e i := by
    induction m with
    | zero => simp
    | succ i ih =>
      have hi := ih (Nat.le_of_succ_le hm)
      obtain ⟨_,hh,hj⟩ := hp i hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_smul]
      let p := (z i - z 0) - (∑ a ∈ Finset.range i, θ a) • v
      let q := f i 1 - f i 0 - θ i • v
      have hh' : ‖q‖ ≤ θ i * A := hh.bound
      change ‖p‖ ≤ _ at hi
      rw [show z (i+1) - z 0 - ((∑ a ∈ Finset.range i, θ a) • v + θ i • v)
        = (p+q) + (z (i+1) - f i 1 + (f i 0 - z i)) by unfold p q; abel]
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add hi hh'))
        ((norm_add_le _ _).trans hj)).trans_eq (by ring))
  have hr := hprefix k le_rfl
  rw [hy,hx,ht,one_smul,one_mul] at hr
  exact hr.trans (add_le_add le_rfl he)

theorem Chain.held {x y : F} {A J : ℝ} (h : Chain x y 0 A J) :
    ‖y-x‖ ≤ A+J := by simpa using h.bound


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At scale N use the same normalization on both endpoints. -/
def normalize (N y : ℝ) (G : E) : ℝ × E := (y, N • G)

def weight (N y : ℝ) (G : E) : ℝ := |y| + N * ‖G‖

omit [CompleteSpace E] in
theorem to_weight {N : ℝ} (hN : 0 ≤ N) (y : ℝ) (G : E) :
    weight N y G ≤ 2 * ‖normalize N y G‖ := by
  rw [weight,normalize, Prod.norm_def, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hN]
  linarith only [le_max_left |y| (N*‖G‖),le_max_right |y| (N*‖G‖)]

/-- The measured norms are those of (Y, N G). -/
theorem sec {N y A J : ℝ} {G : E} {a b : ℝ × E}
    (h : Chain a b (normalize N y G) (A * weight N y G) J) :
    |(b.1-a.1)-y| + ‖(b.2-a.2)-N • G‖ ≤ 2*(A*weight N y G+J) := by
  have hh := h.bound
  simp only [normalize, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hh
  linarith only [(max_le_iff.mp hh).1,(max_le_iff.mp hh).2]

theorem propag {N A J y₁ y₂ : ℝ} (hN : 0 ≤ N) {G₁ G₂ : E} {a₁ a₂ b₁ b₂ : ℝ × E}
    (h₁ : Chain a₁ b₁ (normalize N y₁ G₁) (A * weight N y₁ G₁) J)
    (h₂ : Chain a₂ b₂ (normalize N y₂ G₂) (A * weight N y₂ G₂) J)
    (ha : ‖a₂-a₁‖ ≤ J) (hb : ‖b₂-b₁‖ ≤ J) :
    weight N (y₂-y₁) (G₂-G₁) ≤ 2*A*(weight N y₁ G₁ + weight N y₂ G₂) + 8*J := by
  let d₁ := normalize N y₁ G₁
  let d₂ := normalize N y₂ G₂
  have hsub : normalize N (y₂-y₁) (G₂-G₁) = d₂ - d₁ :=
    Prod.ext rfl (smul_sub N G₂ G₁)
  have he : d₂-d₁ = ((b₂-b₁)-(a₂-a₁)) + ((b₁-a₁-d₁)-(b₂-a₂-d₂)) := by abel
  have hleft := (norm_sub_le (b₂-b₁) (a₂-a₁)).trans (add_le_add hb ha)
  have hright := (norm_sub_le (b₁-a₁-d₁) (b₂-a₂-d₂)).trans (add_le_add h₁.bound h₂.bound)
  refine (to_weight hN _ _).trans ?_
  rw [hsub,he]
  have hh := (norm_add_le _ _).trans (add_le_add hleft hright)
  linarith only [hh]

/-- Measurements on one interval. The same fixed measurement matrix
is used along both paths and on both joining segments. -/
def Rectangle (N A J y₁ y₂ : ℝ) (G₁ G₂ : E) : Prop :=
  ∃ (a₁ a₂ b₁ b₂ : ℝ × E) (D U : ℝ), D+U ≤ J ∧
    Chain a₁ b₁ (normalize N y₁ G₁) (A * weight N y₁ G₁) J ∧
    Chain a₂ b₂ (normalize N y₂ G₂) (A * weight N y₂ G₂) J ∧
    Chain a₁ a₂ 0 D U ∧ Chain b₁ b₂ 0 D U

theorem Rectangle.propagate {N A J y₁ y₂ : ℝ} {G₁ G₂ : E}
    (h : Rectangle N A J y₁ y₂ G₁ G₂) (hN : 0 ≤ N) :
    weight N (y₂-y₁) (G₂-G₁) ≤ 2*A*(weight N y₁ G₁ + weight N y₂ G₂) + 8*J := by
  obtain ⟨_,_,_,_,_,_,hj,h₁,h₂,ha,hb⟩ := h
  exact propag hN h₁ h₂ (ha.held.trans hj) (hb.held.trans hj)

/-- The fast part of (critfast) for a full interval, feeding directly
into the dyadic path comparison. -/
theorem step {C η ρ κ c d : ℝ} {j : ℕ} {Y G V : ℕ → ℝ} {H : ℕ → E}
    (hC : 0 < C) (hH : ∀ i, G i = ‖H i‖)
    (h : Rectangle (scale j) (C * scale j ^ (-η) / 2)
      (C * Real.exp (-4 * κ * scale j) / 8) (Y j) (Y (j+1)) (H j) (H (j+1)))
    (hm : weighted Y G (j+1) < Real.exp (-2 * κ * scale j) →
      |V j - V (j+1)| ≤ C * scale j ^ (-ρ) * |V (j+1)| + C * Real.exp (-c * scale j))
    (hl : weighted Y G j < Real.exp (-κ * scale j) →
      d ≤ C * Real.exp (-c * scale j) + C * scale j ^ (1 / 4 : ℝ) * |V j|) :
    Scheme.Step C η ρ κ c j Y G V d := by
  refine ⟨?_,hm,hl⟩
  have hN := (scale_pos j).le
  have hw (i : ℕ) (hi : j ≤ i) : weight (scale j) (Y i) (H i) ≤ weighted Y G i := by
    rw [weight,weighted,hH,abs_of_nonneg (norm_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (scale_mono hi) (norm_nonneg _))
  have hg : |G (j+1) - G j| ≤ ‖H (j+1) - H j‖ := by
    rw [hH,hH]
    exact abs_norm_sub_norm_le _ _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hN)).trans
    ((h.propagate hN).trans ?_)
  have hu := mul_le_mul_of_nonneg_left (add_le_add (hw j le_rfl) (hw (j+1) (Nat.le_succ j)))
    (mul_nonneg hC.le (Real.rpow_nonneg hN (-η)))
  linarith only [hu]


/-- Absorb any fixed polynomial count of switches. This also covers
multiplication by the length N when changing the coordinate norm. -/
theorem switching {c c' : ℝ} (hc : c' < c) (d : ℕ) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ k : ℕ, (k : ℝ) ≤ B * (scale j)^d →
      k * Real.exp (-c * scale j) ≤ Real.exp (-c' * scale j) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑d)
    (c-c') (sub_pos.mpr hc)).comp scale_tendsto).const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with j hj
  simp only [Function.comp_def, Real.rpow_natCast] at hj
  intro k hk
  rw [show -c * scale j = -(c-c') * scale j + -c' * scale j by ring, Real.exp_add, ← mul_assoc]
  have hu := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(c-c') * scale j)).le
  rw [mul_assoc] at hu
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hu.trans hj.le)

omit [CompleteSpace E] in
/-- The derivative estimate (coordstab) on one lifted affine piece.
The first component of f is Y, and its second component is N times the
measured matrix, so both sides are divided by N here. -/
theorem coordstab {f f' : ℝ → ℝ × E} {N y A θ : ℝ} {G : E} (hN : 0 < N)
    (hc : Continuous f) (hl : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (0-1) (1+1)))
    (hf : ∀ᵐ t : ℝ, HasDerivAt f (f' t) t)
    (hd : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
      ‖(f' t).2 - θ • (N • G)‖ / N + |(f' t).1 - θ*y| / N ≤
        A * θ * (‖G‖ + |y|/N)) :
    Piece f (θ • normalize N y G) (θ * (A * weight N y G)) := by
  refine ⟨hc,hl,f',hf,?_⟩
  filter_upwards [hd] with t ht
  intro hi
  have hh := ht hi
  rw [← add_div, div_le_iff₀ hN] at hh
  rw [normalize, weight, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
  exact ((max_le_iff.mpr ⟨le_add_of_nonneg_left (norm_nonneg _),
    le_add_of_nonneg_right (abs_nonneg _)⟩).trans hh).trans_eq (by field_simp; ring)

omit [CompleteSpace F] in
/-- Piecewise integration with polynomially many anchor changes. The
vertices may be the original (ungauged) endpoint measurements. Thus
each jump also includes the cost of zero-target mass replacement. -/
theorem lifted_chain {c c' : ℝ} (hc : c' < c) (d : ℕ) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ (k : ℕ) (z : ℕ → F) (f : ℕ → ℝ → F)
      (θ : ℕ → ℝ) (v : F) (A : ℝ), (k : ℝ) ≤ B * (scale j)^d →
      (∑ i ∈ Finset.range k, θ i) = 1 →
      (∀ i < k, 0 ≤ θ i ∧ Piece (f i) (θ i • v) (θ i * A) ∧
        ‖z (i+1) - f i 1‖ + ‖f i 0 - z i‖ ≤ Real.exp (-c * scale j)) →
      Chain (z 0) (z k) v A (Real.exp (-c' * scale j)) := by
  filter_upwards [switching hc d B] with j hj
  intro k z f θ v A hk hθ hp
  refine ⟨k,z,f,θ,fun _ => Real.exp (-c * scale j),rfl,rfl,hθ,?_,hp⟩
  simpa using hj k hk


section Mass
variable {f : ℝ → ℝ} {a b κ : ℝ}

/-- The fixed-cutoff estimate (cslope) on an interval inside the
margin. Only the upper bound on the derivative is needed for inversion. -/
def Slope (f : ℝ → ℝ) (κ a b : ℝ) : Prop :=
  ∃ (K : ℝ≥0) (f' : ℝ → ℝ), Continuous f ∧ LipschitzOnWith K f (Icc (a-1) (b+1)) ∧
    (∀ᵐ t : ℝ, HasDerivAt f (f' t) t) ∧ IntervalIntegrable f' volume a b ∧
    ∀ᵐ t : ℝ, t ∈ Icc a b → f' t ≤ -κ

theorem Slope.bound (h : Slope f κ a b) (hab : a ≤ b) :
    f b - f a ≤ -κ * (b-a) := by
  obtain ⟨_,f',hc,hl,hd,hi,hu⟩ := h
  have he := FixedMass.interval_integral_eq_sub_of_ae_deriv_lipschitz hab hc hl hd
  rw [← he,mul_comm,← smul_eq_mul,← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_ae_restrict hab hi intervalIntegrable_const
    ((ae_restrict_iff' measurableSet_Icc).mpr hu)

theorem slope_down {l r : ℝ}
    (hs : ∀ x ∈ Icc l r, f x = b → ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧
      ∀ z ∈ Icc l r, |z-x| < δ → Slope f κ (min x z) (max x z)) :
    Coordinates.Down f l r b := by
  refine Coordinates.Down.of_slope ?_
  intro x hx hfx
  obtain ⟨δ,K,hδ,hK,h⟩ := hs x hx hfx
  refine ⟨δ,K,hδ,hK,?_⟩
  intro z hz hzx
  have ht := h z hz hzx
  rcases le_total x z with he | he
  · rw [min_eq_left he,max_eq_right he] at ht
    linarith only [mul_le_mul_of_nonneg_right (ht.bound he) (sub_nonneg.mpr he)]
  · rw [min_eq_right he,max_eq_left he] at ht
    linarith only [mul_le_mul_of_nonneg_right (ht.bound he) (sub_nonneg.mpr he)]

/-- No interior mass between two target preimages can leave the interval
of target values: otherwise continuity forces a second crossing. -/
theorem between {l r x y : ℝ} (hc : ContinuousOn f (Icc l r))
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (dx : Coordinates.Down f l r (f x)) (dy : Coordinates.Down f l r (f y))
    (ho : f y ≤ f x) {z : ℝ} (hz : z ∈ Icc x y) :
    f z ∈ Icc (f y) (f x) := by
  have hz' : z ∈ Icc l r := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  constructor
  · by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hz.1 (hc.mono (Icc_subset_Icc hx.1 hz'.2))
      (show f y ∈ Icc (f z) (f x) from ⟨h.le,ho⟩)
    have hzy := lt_of_le_of_ne hz.2 (fun he' => h.ne (congrArg f he'))
    exact dy.no_return hc ⟨hx.1.trans ht.1,ht.2.trans hz'.2⟩ hy he rfl (ht.2.trans_lt hzy)
  · by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hz.2 (hc.mono (Icc_subset_Icc hz'.1 hy.2))
      (show f x ∈ Icc (f y) (f z) from ⟨ho,h.le⟩)
    have hxz := lt_of_le_of_ne hz.1 (fun he' => h.ne (congrArg f he'))
    exact dx.no_return hc hx ⟨hz'.1.trans ht.1,ht.2.trans hy.2⟩ rfl he (hxz.trans_le ht.1)

/-- Once a target has been crossed from above, continuity forbids
values above it at every later mass, even outside the linear region. -/
theorem order_after {l r x y : ℝ} (hc : ContinuousOn f (Icc l r))
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x ≤ y)
    (dx : Coordinates.Down f l r (f x)) : f y ≤ f x := by
  rcases hxy.eq_or_lt with he | h
  · rw [he]
  obtain ⟨δ,hδ,hd⟩ := dx x hx rfl
  obtain ⟨z,hxz,hz⟩ := exists_between (lt_min h (show x < x+δ by linarith))
  obtain ⟨hzy,hδ'⟩ := lt_min_iff.mp hz
  have hz' : z ∈ Icc l r := ⟨hx.1.trans hxz.le,hzy.le.trans hy.2⟩
  have hfz := (hd z hz' (by rw [abs_of_pos (sub_pos.mpr hxz)]; linarith)).1 hxz
  by_contra! hbad
  obtain ⟨v,hv,hfv⟩ := intermediate_value_Icc hzy.le
    (hc.mono (Icc_subset_Icc hz'.1 hy.2))
    (show f x ∈ Icc (f z) (f y) from ⟨hfz.le,hbad.le⟩)
  exact dx.no_return hc hx ⟨hz'.1.trans hv.1,hv.2.trans hy.2⟩ rfl hfv (hxz.trans_le hv.1)

/-- The displacement bound for masses with an interior margin follows
by integrating the a.e. derivative on the intervening interval. -/
theorem mass_displacement {l r x y : ℝ} (hc : ContinuousOn f (Icc l r))
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x ≤ y)
    (dx : Coordinates.Down f l r (f x)) (dy : Coordinates.Down f l r (f y))
    (hk : 0 < κ)
    (hs : (∀ z ∈ Icc x y, f z ∈ Icc (f y) (f x)) → Slope f κ x y) :
    |y-x| ≤ |f x-f y| / κ := by
  have ho := order_after hc hx hy hxy dx
  have ht := (hs (fun _ hz => between hc hx hy dx dy ho hz)).bound hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (sub_nonneg.mpr ho),le_div_iff₀ hk]
  linarith only [ht]

end Mass

end Critical.Secant
