import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Centering the mass at half height

The same functional is applied to the physical profile and the profile
in normalized mass coordinates. Its continuity uses a fixed, slightly
lower level set of the limiting profile as a common support bound.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace Critical

/-- Properties of the detector expectation as a function of the mass. -/
def Profile (P : ℝ → ℝ) : Prop :=
  Continuous P ∧ (∀ x, 0 < P x) ∧ Tendsto P (cocompact ℝ) (𝓝 0)

def height (P : ℝ → ℝ) : ℝ := sSup (Set.range P)

def weight (P : ℝ → ℝ) (x : ℝ) : ℝ := max (P x - height P / 2) 0

/-- Formula (finitecenter). The denominator is positive by `Profile.mass_pos`. -/
def center (P : ℝ → ℝ) : ℝ :=
  (∫ x, x * weight P x) / ∫ x, weight P x

variable {P : ℝ → ℝ} {Q : ℕ → ℝ → ℝ}

theorem Profile.maximum (h : Profile P) : ∃ x, P x = height P ∧ ∀ y, P y ≤ P x := by
  obtain ⟨x, hx⟩ := h.1.exists_forall_ge' 0 (h.2.2.eventually (ge_mem_nhds (h.2.1 0)))
  have hg : IsGreatest (Set.range P) (P x) := by
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hx y
  exact ⟨x, hg.csSup_eq.symm, hx⟩

theorem Profile.height_pos (h : Profile P) : 0 < height P := by
  obtain ⟨x, hx, _⟩ := h.maximum
  exact hx ▸ h.2.1 x

theorem Profile.le_height (h : Profile P) (x : ℝ) : P x ≤ height P := by
  obtain ⟨y, hy, hm⟩ := h.maximum
  exact (hm x).trans_eq hy

theorem Profile.continuous_weight (h : Profile P) : Continuous (weight P) :=
  (h.1.sub continuous_const).max continuous_const

private theorem level_compact (h : Profile P) {b : ℝ} (hb : 0 < b) :
    HasCompactSupport (fun x => max (P x - b) 0) := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
  filter_upwards [h.2.2.eventually (ge_mem_nhds hb)] with x hx
  exact max_eq_right (sub_nonpos.mpr hx)

theorem Profile.compact_weight (h : Profile P) : HasCompactSupport (weight P) :=
  level_compact h (half_pos h.height_pos)

theorem Profile.integrable_weight (h : Profile P) : Integrable (weight P) :=
  h.continuous_weight.integrable_of_hasCompactSupport h.compact_weight

theorem Profile.integrable_moment (h : Profile P) :
    Integrable (fun x => x * weight P x) :=
  (continuous_id.mul h.continuous_weight).integrable_of_hasCompactSupport
    h.compact_weight.mul_left

theorem Profile.mass_pos (h : Profile P) : 0 < ∫ x, weight P x := by
  obtain ⟨x, hx, _⟩ := h.maximum
  refine integral_pos_of_integrable_nonneg_nonzero h.continuous_weight h.integrable_weight
    (fun _ => le_max_right _ _) (x := x) ?_
  apply ne_of_gt
  exact lt_max_of_lt_left (by linarith [h.height_pos])

theorem Profile.affine (h : Profile P) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Profile (fun x => P (a + s * x)) := by
  refine ⟨h.1.comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun _ => h.2.1 _, ?_⟩
  exact h.2.2.comp ((Homeomorph.addLeft a).isClosedEmbedding.tendsto_cocompact.comp
    (tendsto_cocompact_mul_left₀ hs.ne'))

private theorem affine_integral (g : ℝ → ℝ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, g (a + s*x)) = s⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_mul_left (fun y => g (a + y)), integral_add_left_eq_self g a,
    abs_of_pos (inv_pos.mpr hs), smul_eq_mul]

/-- Exact change of physical mass coordinates. No uniqueness of a maximizer is needed. -/
theorem center_affine (h : Profile P) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    center (fun x => P (a + s*x)) = (center P - a) / s := by
  have hr : Set.range (fun x => P (a + s*x)) = Set.range P := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(y-a)/s, ?_⟩
      dsimp
      rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel]
  have hw : weight (fun x => P (a + s*x)) = fun x => weight P (a + s*x) := by
    unfold weight height
    rw [hr]
  have hm : (∫ x, x * weight P (a + s*x)) =
      s⁻¹ * (((∫ y, y * weight P y) - a * ∫ y, weight P y) / s) := by
    have hi := affine_integral (fun y => (y * weight P y - a * weight P y) / s) a hs
    rw [integral_div s (fun y => y * weight P y - a * weight P y),
      integral_sub h.integrable_moment (h.integrable_weight.const_mul a), integral_const_mul] at hi
    rw [← hi]
    congr 1
    funext x
    field_simp
    ring
  unfold center
  rw [hw, hm, affine_integral (weight P) a hs]
  have hp := h.mass_pos.ne'
  field_simp
  ring

theorem tendsto_height (hQ : ∀ n, Profile (Q n)) (hP : Profile P)
    (h : TendstoUniformly Q P atTop) :
    Tendsto (fun n => height (Q n)) atTop (𝓝 (height P)) := by
  obtain ⟨x, hx, _⟩ := hP.maximum
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
  obtain ⟨y, hy, _⟩ := (hQ n).maximum
  have ha := abs_lt.mp (Real.dist_eq (P x) (Q n x) ▸ hn x : |P x - Q n x| < ε)
  have hb := abs_lt.mp (Real.dist_eq (P y) (Q n y) ▸ hn y : |P y - Q n y| < ε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hP.le_height y, (hQ n).le_height x]

/-- Every continuous weighted moment converges. The weight above half height
is eventually dominated by the weight above one quarter of the limiting height. -/
theorem tendsto_weighted_integral (hQ : ∀ n, Profile (Q n)) (hP : Profile P)
    (h : TendstoUniformly Q P atTop) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x * weight (Q n) x) atTop (𝓝 (∫ x, f x * weight P x)) := by
  have ht := tendsto_height hQ hP h
  let B (x : ℝ) := max (P x - height P / 4) 0
  have hc : Continuous B := (hP.1.sub continuous_const).max continuous_const
  have hk : HasCompactSupport B := level_compact hP (by linarith [hP.height_pos])
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * B x)
    (.of_forall fun n => (hf.mul (hQ n).continuous_weight).aestronglyMeasurable) ?_
    ((hf.norm.mul hc).integrable_of_hasCompactSupport hk.mul_left) ?_
  · have hp : 0 < height P / 8 := by linarith [hP.height_pos]
    filter_upwards [Metric.tendstoUniformly_iff.mp h _ hp,
      Metric.tendsto_nhds.mp ht _ hp] with n hn hhn
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (weight (Q n) x),
      abs_of_nonneg (show 0 ≤ weight (Q n) x from le_max_right _ _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine max_le_max ?_ le_rfl
    have hu := hn x
    rw [Real.dist_eq, abs_lt] at hu hhn
    linarith
  · exact ae_of_all _ fun x =>
      tendsto_const_nhds.mul (((h.tendsto_at x).sub (ht.div_const 2)).max tendsto_const_nhds)

theorem tendsto_center (hQ : ∀ n, Profile (Q n)) (hP : Profile P)
    (h : TendstoUniformly Q P atTop) :
    Tendsto (fun n => center (Q n)) atTop (𝓝 (center P)) := by
  have hd := tendsto_weighted_integral hQ hP h (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at hd
  exact (tendsto_weighted_integral hQ hP h continuous_id).div hd hP.mass_pos.ne'

/-- A convergent sequence may be prescribed at the indices of an arbitrary
subsequence, by repeating values between the prescribed indices. -/
theorem reindex_moving {X Y : Type*} {u : ℕ → X → Y} {l : Filter X} {k : Filter Y}
    (h : ∀ m : ℕ → X, Tendsto m atTop l → Tendsto (fun n => u n (m n)) atTop k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : ℕ → X} (hm : Tendsto m atTop l) :
    Tendsto (fun n => u (φ n) (m n)) atTop k := by
  let r (n : ℕ) := Nat.find (show ∃ i, n ≤ φ i from ⟨n, hφ.id_le n⟩)
  have he (n : ℕ) : n ≤ φ (r n) :=
    Nat.find_spec (show ∃ i, n ≤ φ i from ⟨n, hφ.id_le n⟩)
  have hid (n : ℕ) : r (φ n) = n :=
    le_antisymm (Nat.find_min' _ le_rfl) (hφ.le_iff_le.mp (he (φ n)))
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (φ b)] with n hn
    exact hφ.le_iff_le.mp (hn.trans (he n))
  simpa only [Function.comp_def, hid] using (h _ (hm.comp ht)).comp hφ.tendsto_atTop

private theorem reindex_escape
    (he : ∀ m : ℕ → ℝ, Tendsto (fun n => |m n|) atTop atTop →
      Tendsto (fun n => Q n (m n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : ℕ → ℝ} (hm : Tendsto (fun n => |m n|) atTop atTop) :
    Tendsto (fun n => Q (φ n) (m n)) atTop (𝓝 0) := by
  exact reindex_moving (u := Q) (l := comap abs atTop)
    (fun m h => he m (tendsto_comap_iff.mp h)) hφ (tendsto_comap_iff.mpr hm)

/-- A moving-mass limit and vanishing along escaping masses imply uniform
convergence on the entire real line. -/
theorem uniform_of_moving
    (h : ∀ (m : ℕ → ℝ) (x : ℝ), Tendsto m atTop (𝓝 x) →
      Tendsto (fun n => Q n (m n)) atTop (𝓝 (P x)))
    (he : ∀ m : ℕ → ℝ, Tendsto (fun n => |m n|) atTop atTop →
      Tendsto (fun n => Q n (m n)) atTop (𝓝 0)) :
    TendstoUniformly Q P atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  by_contra hf
  have hb : ∃ᶠ n in atTop, ∃ x, ε ≤ dist (P x) (Q n x) := by
    simpa only [not_forall, not_lt] using (show ∃ᶠ n in atTop, ¬∀ x, dist (P x) (Q n x) < ε
      from by simpa only [Filter.Frequently, not_not] using hf)
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hb
  choose m hm using hbad
  have hp := half_pos hε
  let V (n : ℕ) := {k : ℕ | dist (Q k (m n)) (P (m n)) < ε / 2}
  have hV (n : ℕ) : V n ∈ atTop :=
    Metric.tendsto_nhds.mp (h (fun _ => m n) _ tendsto_const_nhds) _ hp
  obtain ⟨ψ, hψ, hgood⟩ := (show Tendsto id (atTop : Filter ℕ) atTop from tendsto_id).subseq_mem hV
  have hsep (n : ℕ) : ε / 2 ≤ dist (Q (ψ n) (m n)) (Q (φ n) (m n)) := by
    have hg : dist (Q (ψ n) (m n)) (P (m n)) < ε / 2 := hgood n
    rw [dist_comm] at hg
    linarith [hm n, dist_triangle (P (m n)) (Q (ψ n) (m n)) (Q (φ n) (m n))]
  have absurd_limit {τ : ℕ → ℕ} {a : ℝ}
      (hl : Tendsto (fun n => Q (ψ (τ n)) (m (τ n))) atTop (𝓝 a))
      (hr : Tendsto (fun n => Q (φ (τ n)) (m (τ n))) atTop (𝓝 a)) : False := by
    have hle := ge_of_tendsto (hl.dist hr) (Eventually.of_forall fun n => hsep (τ n))
    rw [dist_self] at hle
    exact (not_le_of_gt hp) hle
  by_cases hu : Tendsto (fun n => |m n|) atTop atTop
  · exact absurd_limit (τ := id) (reindex_escape he hψ hu) (reindex_escape he hφ hu)
  · rw [tendsto_atTop, not_forall] at hu
    obtain ⟨b, hb⟩ := hu
    have hi : ∃ᶠ n in atTop, m n ∈ Set.Icc (-b) b := by
      exact (show ∃ᶠ n in atTop, ¬b ≤ |m n| from by
        simpa only [Filter.Frequently, not_not] using hb).mono fun n hn => abs_le.mp (le_of_not_ge hn)
    obtain ⟨x, _, τ, hτ, hx⟩ := isCompact_Icc.tendsto_subseq' hi
    have hmoving := fun m => h m x
    exact absurd_limit (τ := τ) (reindex_moving hmoving (hψ.comp hτ) hx)
      (reindex_moving hmoving (hφ.comp hτ) hx)

theorem tendsto_center_moving (hQ : ∀ n, Profile (Q n)) (hp : ∀ x, 0 < P x)
    (h : ∀ (m : ℕ → ℝ) (x : ℝ), Tendsto m atTop (𝓝 x) →
      Tendsto (fun n => Q n (m n)) atTop (𝓝 (P x)))
    (he : ∀ m : ℕ → ℝ, Tendsto (fun n => |m n|) atTop atTop →
      Tendsto (fun n => Q n (m n)) atTop (𝓝 0)) :
    Profile P ∧ Tendsto (fun n => center (Q n)) atTop (𝓝 (center P)) := by
  have hu := uniform_of_moving h he
  have hP : Profile P := by
    refine ⟨hu.continuous (.of_forall fun n => (hQ n).1), hp, ?_⟩
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hQ n).2.2 _ (half_pos hε)] with x hx
    linarith [hn x, dist_triangle (P x) (Q n x) 0]
  exact ⟨hP, tendsto_center hQ hP hu⟩

end Critical
