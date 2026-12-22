import Critical.Shooting

/-!
# From single-interval comparisons to the finite-cutoff criterion

These lemmas connect the terminal window, path oscillations and the
interface inequalities of §§10–12 to the limit theorem.  Constants can
depend on the pair of terminal sequences.  Nothing in the estimates
fixes the speed of convergence of the terminal errors.
-/

noncomputable section
open Filter Topology
namespace Critical.Scheme
open Paths

variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
variable (S : Scheme I K X)

/-- One path of laws, with its terminal mass displacement. The law rate
c is fixed before the choice of the final screening radius in §15.
The mass error rate cm may deteriorate with that choice. -/
def StripData (C η c cm : ℝ) (i : I) (a : ℝ) (j : ℕ) : Prop :=
  ∃ k ≥ j, ∃ (z : ℕ → X) (V : ℕ → ℝ),
    z j = S.coarse j (S.data i a j) ∧ z k = S.displaced i a ∧
    V j = S.delta (S.data i 0) (S.data i a) j ∧ V k = a ∧
    (∀ t, j ≤ t → t < k → dist (z t) (z (t+1)) ≤ C * Real.exp (-c * scale t)) ∧
    MassSteps C η cm j k V

/-- Single-interval bounds and choices of the two error envelopes. -/
structure IntervalApproximation : Prop where
  coarse_cont : ∀ j, Continuous (S.coarse j)
  mass_cont : ∀ j, Continuous (S.mass j)
  small : Tendsto S.error atTop (𝓝 0)
  small_drift : Tendsto S.drift atTop (𝓝 0)
  strips : ∀ (i : ℕ → I) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
    ∃ C η c cm : ℝ, 0 < C ∧ 0 < η ∧ 0 < c ∧ 0 < cm ∧
    ∀ᶠ j in atTop, 2 * C * Real.exp (-c * scale j) ≤ S.error j ∧
      (2 * C / (1 - 2 ^ (-η)) * (|m| + 1) + 2) * scale j ^ (-η) ≤ S.drift j ∧
      ∀ᶠ n in atTop, S.StripData C η c cm (i n) (a n) j

theorem approximation_of_strips (h : S.IntervalApproximation) : S.Approximation := by
  refine ⟨h.coarse_cont, h.mass_cont, h.small, h.small_drift, ?_, ?_⟩
  · intro i a m hi ha
    obtain ⟨C,η,c,cm,hC,_,hc,_,hs⟩ := h.strips i a m hi ha
    filter_upwards [hs, shadow (X := X) hC hc] with j hj ht
    filter_upwards [hj.2.2] with n hn
    obtain ⟨k,hk,z,_,hz,hz',_,_,hstep,_⟩ := hn
    rw [← hz, ← hz']
    exact (ht k hk z hstep).trans hj.1
  · intro i a m hi ha
    obtain ⟨C,η,c,cm,hC,hη,_,hcm,hs⟩ := h.strips i a m hi ha
    filter_upwards [hs, critshift hC hη hcm (|m| + 1)] with j hj ht
    have hab : ∀ᶠ n in atTop, |a n| < |m| + 1 :=
      ha.abs.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hj.2.2, hab] with n hn hR
    obtain ⟨k,hk,_,V,_,_,hv,hv',_,hstep⟩ := hn
    have hbound : |V k| ≤ |m| + 1 := hv'.symm ▸ hR.le
    have hdiff := (ht k hk V hstep hbound).trans hj.2.1
    rw [hv,hv'] at hdiff
    exact hdiff

variable {C η ρ κ c u F y Y : ℝ} {j : ℕ}

/-- The endpoint values of `z` are Φ(y) − L. -/
def ClockStrips (C η F y Y : ℝ) (j : ℕ) : Prop :=
  2 ≤ Y ∧ scale j ≤ F ∧ ∃ k ≥ j, ∃ z : ℕ → ℝ,
    z j = couplingClock Y - scale j ∧ z k = couplingClock y - F ∧
    ∀ i, j ≤ i → i < k → |z i - z (i+1)| ≤ C * scale i ^ (-η)

/-- Norm of the difference of the two kinetic matrices as one traces
their paths, extending the shorter one by the identity. -/
def KineticStrips (C G : ℝ) (j : ℕ) : Prop :=
  ∃ k ≥ j, ∃ z : ℕ → ℝ, z j = G ∧ z k = 0 ∧
    ∀ i, j ≤ i → i < k → |z i - z (i+1)| ≤ C / scale i

theorem KineticStrips.bound {g : ℝ} (h : KineticStrips C g j) (hC : 0 < C) :
    |g| ≤ (2 * C) / scale j := by
  obtain ⟨k,hk,z,hz,hz',hstep⟩ := h
  have ht := sum_poly z hC (show (0 : ℝ) < 1 by norm_num) hk (fun i hi hi' => by
    rw [Real.dist_eq, Real.rpow_neg (scale_pos i).le, Real.rpow_one, ← div_eq_mul_inv]
    exact hstep i hi hi')
  rw [Real.dist_eq,hz,hz',sub_zero] at ht
  refine ht.trans_eq ?_
  unfold Dyadic.poly
  rw [Real.rpow_neg (scale_pos j).le, Real.rpow_one, Real.rpow_neg (by norm_num), Real.rpow_one]
  ring

theorem Step.enlarge {Y G V : ℕ → ℝ} {d C' : ℝ}
    (h : Step C η ρ κ c j Y G V d) (hCC : C ≤ C') : Step C' η ρ κ c j Y G V d := by
  have hw (i : ℕ) : 0 ≤ weighted Y G i :=
    add_nonneg (abs_nonneg _) (mul_nonneg (scale_pos i).le (abs_nonneg _))
  have hs (r : ℝ) := Real.rpow_nonneg (scale_pos j).le r
  constructor
  · exact h.fast.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (hs _))
        (add_nonneg (hw _) (hw _))) (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le))
  · intro ht
    exact (h.mass ht).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (hs _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le))
  · intro ht
    exact (h.law ht).trans (add_le_add (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (hs _)) (abs_nonneg _)))

/-- Terminal tuning, dyadic oscillations (goodG), (oscy), and comparison
of two members at common indices. The tuning error is exactly the one in
the prescribed reciprocal window. -/
def IntervalComparison (L y : I → ℝ) (u : ℝ) : Prop :=
  Tendsto L S.cutoff atTop ∧
  Tendsto (fun i => terminalError (L i) (y i) u) S.cutoff (𝓝 0) ∧
  ∃ D : Coordinates K,
  ∀ (i i' : ℕ → I) (a a' : ℕ → ℝ) (m m' : ℝ),
    Tendsto i atTop S.cutoff → Tendsto i' atTop S.cutoff →
    Tendsto a atTop (𝓝 m) → Tendsto a' atTop (𝓝 m') →
    ∃ C η ρ κ c : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let p := S.data (i n) (a n)
      let q := S.data (i' n) (a' n)
      ClockStrips C η (L (i n)) (y (i n)) (D.y j (p j)) j ∧
      ClockStrips C η (L (i' n)) (y (i' n)) (D.y j (q j)) j ∧
      KineticStrips C (D.G p q j) j ∧
      Step C η ρ κ c j (D.Y p q) (D.G p q) (S.delta p q)
        (dist (S.coarse j (p j)) (S.coarse j (q j)))

theorem ClockStrips.window {C' : ℝ} (h : ClockStrips C η F y Y j)
    (ht : 1 ≤ F ∧ F ≤ y ∧ |terminalError F y u| ≤ 1)
    (hC : 0 < C) (hη : 0 < η) (hsmall : η ≤ 1/2)
    (hCC : C / (1 - 2 ^ (-η)) + (3 + |u|) ≤ C') :
    ClockWindow u C' η (terminalError F y u) j Y := by
  obtain ⟨hY,hF,k,hk,z,hz,hz',hstep⟩ := h
  have hw := clock_window hC hη hsmall ht.1 ht.2.1 ht.2.2 hF hk hY z hz hz' hstep
  exact ⟨hY,hw.2.trans (add_le_add (mul_le_mul_of_nonneg_right hCC
    (Real.rpow_nonneg (scale_pos j).le _)) le_rfl)⟩

theorem comparison_of_strips {L y : I → ℝ} (h : S.IntervalComparison L y u) :
    S.FiniteComparison u := by
  obtain ⟨hL,he,D,hpair⟩ := h
  refine ⟨D,fun i => terminalError (L i) (y i) u,he,?_⟩
  intro i i' a a' m m' hi hi' ha ha'
  have ht := terminal_range hL he
  obtain ⟨C,η,ρ,κ,c,hC,hη,hsmall,hρ,hκ,hc,hs⟩ := hpair i i' a a' m m' hi hi' ha ha'
  let C' := max (4*C) (C / (1 - 2 ^ (-η)) + (3 + |u|))
  have h4 : 4*C ≤ C' := le_max_left _ _
  have hCC : C ≤ C' := by linarith only [h4,hC]
  have hw : C / (1 - 2 ^ (-η)) + (3 + |u|) ≤ C' := le_max_right _ _
  refine ⟨C',η,ρ,κ,c,hC.trans_le hCC,hη,hρ,hκ,hc,?_⟩
  filter_upwards [hs] with j hj
  filter_upwards [hj, hi.eventually ht, hi'.eventually ht] with n hn ht₁ ht₂
  exact ⟨hn.1.window ht₁ hC hη hsmall hw, hn.2.1.window ht₂ hC hη hsmall hw,
    (hn.2.2.1.bound hC).trans (div_le_div_of_nonneg_right (by linarith only [h4]) (scale_pos j).le),
    hn.2.2.2.enlarge hCC⟩

theorem rigidity_of_strips {L y : I → ℝ} (ha : S.IntervalApproximation)
    (hc : S.IntervalComparison L y u) : S.Rigidity :=
  S.rigidity (S.approximation_of_strips ha) (S.comparison_of_strips hc)

end Critical.Scheme

namespace Critical.Paths

variable {C η ρ κ c : ℝ} {Y G V : ℕ → ℝ} {d : ℝ} {j : ℕ}

private theorem fast_descend (hC : 0 < C) (h : Scheme.Step C η ρ κ c j Y G V d)
    (hp : C * scale j ^ (-η) ≤ 1/4) :
    weighted Y G j ≤ 2 * weighted Y G (j+1) + 2 * C * Real.exp (-4 * κ * scale j) := by
  have hw (i : ℕ) : 0 ≤ weighted Y G i :=
    add_nonneg (abs_nonneg _) (mul_nonneg (scale_pos i).le (abs_nonneg _))
  have h1 := abs_sub_abs_le_abs_sub (Y j) (Y (j+1))
  have h2 := abs_sub_abs_le_abs_sub (G j) (G (j+1))
  rw [abs_sub_comm] at h1 h2
  have ht : weighted Y G j - weighted Y G (j+1) ≤
      |Y (j+1) - Y j| + scale j * |G (j+1) - G j| := by
    unfold weighted
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (scale_pos j).le,
      mul_le_mul_of_nonneg_right (scale_mono (Nat.le_succ j)) (abs_nonneg (G (j+1)))]
  linarith only [ht.trans h.fast, mul_le_mul_of_nonneg_right hp (add_nonneg (hw j) (hw (j+1))),
    hw (j+1),hw j, mul_pos hC (Real.exp_pos (-4 * κ * scale j))]

/-- At a common terminal cutoff the kinetic and coupling differences vanish.
All earlier differences fall strictly within the thresholds, so the mass
comparison holds at every interface. This is the finite-path counterpart of
the absorption from infinity in §3. -/
theorem backwardfast (hC : 0 < C) (hη : 0 < η) (hκ : 0 < κ) (ρ c : ℝ) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ Y G V : ℕ → ℝ, Y k = 0 → G k = 0 →
      (∀ i, j ≤ i → i < k → ∃ d, Scheme.Step C η ρ κ c i Y G V d) →
      (∀ i, j ≤ i → i ≤ k → weighted Y G i ≤ Real.exp (-3 * κ * scale i)) ∧
        MassSteps C ρ c j k V := by
  have hp : Tendsto (fun j => C * scale j ^ (-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp scale_tendsto).const_mul C
  have he : Tendsto (fun j => C * Real.exp (-κ * scale j)) atTop (𝓝 0) := by
    simpa using (scale_exp_tendsto hκ).const_mul C
  have he' : Tendsto (fun j => Real.exp (-3 * κ * scale j)) atTop (𝓝 0) := by
    simp_rw [neg_mul 3 κ]
    exact scale_exp_tendsto (by positivity)
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((hp.eventually (gt_mem_nhds h0)).and
    ((he.eventually (gt_mem_nhds h0)).and (he'.eventually (gt_mem_nhds h0))))
  filter_upwards [eventually_ge_atTop J] with j hj
  intro k _ Y G V hY hG hs
  have hw (i : ℕ) (hi : j ≤ i) (hi' : i ≤ k) :
      weighted Y G i ≤ Real.exp (-3 * κ * scale i) := by
    refine Nat.decreasingInduction
      (motive := fun r _ => j ≤ r → weighted Y G r ≤ Real.exp (-3 * κ * scale r))
      ?_ ?_ hi' hi
    · intro r hr ih hjr
      obtain ⟨d,hd⟩ := hs r hjr hr
      obtain ⟨h₁,h₂,h₃⟩ := hJ r (hj.trans hjr)
      have hh := ih (Nat.le_succ_of_le hjr)
      rw [scale_succ, show -3 * κ * (scale r * 2) =
        -3 * κ * scale r + -3 * κ * scale r by ring, Real.exp_add] at hh
      refine (fast_descend hC hd h₁.le).trans ?_
      rw [show -4 * κ * scale r = -κ * scale r + -3 * κ * scale r by ring, Real.exp_add]
      have hpos := (Real.exp_pos (-3 * κ * scale r)).le
      linarith only [hh, mul_le_mul_of_nonneg_right h₂.le hpos, mul_le_mul_of_nonneg_right h₃.le hpos]
    · intro _
      simp only [weighted,hY,hG,abs_zero,mul_zero,add_zero]
      exact (Real.exp_pos _).le
  refine ⟨hw,?_⟩
  intro i hi hi'
  obtain ⟨_,hs'⟩ := hs i hi hi'
  apply hs'.mass
  refine (hw (i+1) (Nat.le_succ_of_le hi) hi').trans_lt (Real.exp_lt_exp.mpr ?_)
  rw [scale_succ]
  linarith only [mul_pos hκ (scale_pos i)]

end Critical.Paths
