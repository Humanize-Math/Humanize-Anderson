import Critical.Paths
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Terminal mass selection on nested intervals, §12

The index here counts completed strips in order of traversal, starting
at the prescribed terminal cutoff. In particular it runs opposite to the
dyadic exponents used in `Critical.Paths`.
-/

noncomputable section
open Set Filter Topology
namespace Critical.Shooting

abbrev Interval := ℝ × ℝ

def points (I : Interval) := Icc I.1 I.2

structure Crossing (B : ℝ) (f : ℝ → ℝ) (I : Interval) : Prop where
  ordered : I.1 ≤ I.2
  cont : ContinuousOn f (points I)
  left : B ≤ f I.1
  right : f I.2 ≤ -B

structure Band (B : ℝ) (f : ℝ → ℝ) (I : Interval) : Prop where
  ordered : I.1 ≤ I.2
  left : f I.1 = B
  right : f I.2 = -B
  safe : ∀ x ∈ points I, |f x| ≤ B

private def levels (f : ℝ → ℝ) (a b y : ℝ) := Icc a b ∩ f ⁻¹' {y}

/-- First hit of −B, and last hit of B preceding it. -/
def reduce (B : ℝ) (f : ℝ → ℝ) (I : Interval) : Interval :=
  let r := sInf (levels f I.1 I.2 (-B))
  (sSup (levels f I.1 r B), r)

variable {B : ℝ} {f : ℝ → ℝ} {I : Interval}

private theorem level_compact {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (y : ℝ) :
    IsCompact (levels f a b y) :=
  isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- No monotonicity of the transported endpoints is assumed. The argument
uses continuity only on the current interval. -/
theorem Crossing.reduce_spec (h : Crossing B f I) (hB : 0 < B) :
    points (reduce B f I) ⊆ points I ∧ Band B f (reduce B f I) := by
  have hcont : ContinuousOn f (Icc I.1 I.2) := h.cont
  have hpos : -B ≤ B := by linarith
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc' h.ordered hcont ⟨h.right,hpos.trans h.left⟩
  obtain ⟨r, hr⟩ := (level_compact hcont (-B)).exists_isLeast ⟨x,hx,hfx⟩
  have hr' : r ∈ Icc I.1 I.2 := hr.1.1
  have hrval : f r = -B := hr.1.2
  have hcont' : ContinuousOn f (Icc I.1 r) :=
    hcont.mono (Icc_subset_Icc le_rfl hr'.2)
  obtain ⟨y,hy,hfy⟩ := intermediate_value_Icc' hr'.1 hcont' ⟨hrval.le.trans hpos,h.left⟩
  obtain ⟨l,hl⟩ := (level_compact hcont' B).exists_isGreatest ⟨y,hy,hfy⟩
  have hl' : l ∈ Icc I.1 r := hl.1.1
  have hlval : f l = B := hl.1.2
  unfold reduce
  rw [hr.csInf_eq]
  dsimp only
  rw [hl.csSup_eq]
  refine ⟨Icc_subset_Icc hl'.1 hr'.2, hl'.2, hlval, hrval, ?_⟩
  intro z hz
  change z ∈ Icc l r at hz
  rw [abs_le]
  constructor
  · by_contra! hbad
    have hc : ContinuousOn f (Icc l z) := hcont'.mono (Icc_subset_Icc hl'.1 hz.2)
    obtain ⟨t,ht,htv⟩ := intermediate_value_Icc' hz.1 hc ⟨hbad.le,hpos.trans hlval.ge⟩
    have hrt : r ≤ t := hr.2 ⟨⟨hl'.1.trans ht.1,ht.2.trans (hz.2.trans hr'.2)⟩,htv⟩
    have heq : t = z := le_antisymm ht.2 (hz.2.trans hrt)
    exact hbad.ne (heq ▸ htv)
  · by_contra! hbad
    have hc : ContinuousOn f (Icc z r) :=
      hcont'.mono (Icc_subset_Icc (hl'.1.trans hz.1) le_rfl)
    obtain ⟨t,ht,htv⟩ := intermediate_value_Icc' hz.2 hc ⟨hrval.le.trans hpos,hbad.le⟩
    have htl : t ≤ l := hl.2 ⟨⟨(hl'.1.trans hz.1).trans ht.1,ht.2⟩,htv⟩
    have heq : t = z := le_antisymm (htl.trans hz.1) ht.1
    exact hbad.ne' (heq ▸ htv)

/-- Deterministic subinterval at each stage. -/
def nested (B : ℝ) (F : ℕ → ℝ → ℝ) (I : Interval) : ℕ → Interval
  | 0 => reduce B (F 0) I
  | n+1 => reduce B (F (n+1)) (nested B F I n)

/-- The inductive invariant includes all the earlier strip constraints. -/
structure Admissible (B : ℝ) (F : ℕ → ℝ → ℝ) (I : Interval) (n : ℕ)
    (J : Interval) : Prop where
  sub : points J ⊆ points I
  band : Band B (F n) J
  earlier : ∀ i ≤ n, ∀ x ∈ points J, |F i x| ≤ B

variable {F : ℕ → ℝ → ℝ} {k : ℕ}

/-- At the next interface the clipped mean crosses the two bounds.
For paths discarded at previous steps no hypotheses are needed. -/
structure Strips (B : ℝ) (F : ℕ → ℝ → ℝ) (I : Interval) (k : ℕ) : Prop where
  pos : 0 < B
  start : Crossing B (F 0) I
  step : ∀ n < k, ∀ J, Admissible B F I n J → Crossing B (F (n+1)) J

theorem Strips.admissible (h : Strips B F I k) (n : ℕ) (hn : n ≤ k) :
    Admissible B F I n (nested B F I n) := by
  induction n with
  | zero =>
    obtain ⟨hsub,hb⟩ := h.start.reduce_spec h.pos
    refine ⟨hsub,hb,?_⟩
    intro i hi
    have he := Nat.eq_zero_of_le_zero hi
    subst i
    exact hb.safe
  | succ n ih =>
    have hprev := ih (Nat.le_of_succ_le hn)
    obtain ⟨hsub,hb⟩ := (h.step n hn _ hprev).reduce_spec h.pos
    rw [nested]
    refine ⟨hsub.trans hprev.sub,hb,?_⟩
    intro i hi x hx
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · exact hb.safe x hx
    · exact hprev.earlier i (Nat.le_of_lt_succ hi') x (hsub hx)

/-- Midpoint of the final surviving mass interval. -/
def baseMass (B : ℝ) (F : ℕ → ℝ → ℝ) (I : Interval) (k : ℕ) : ℝ :=
  ((nested B F I k).1 + (nested B F I k).2) / 2

theorem Strips.baseMass_spec (h : Strips B F I k) :
    baseMass B F I k ∈ points I ∧ ∀ i ≤ k, |F i (baseMass B F I k)| ≤ B := by
  have hs := h.admissible k le_rfl
  have hm : baseMass B F I k ∈ points (nested B F I k) := by
    unfold baseMass
    constructor <;> linarith only [hs.band.ordered]
  exact ⟨hs.sub hm, fun i hi => hs.earlier i hi _ hm⟩

end Critical.Shooting

namespace Critical.Paths
open Dyadic

variable {C η c R : ℝ}

/-- Prefix continuation for bounded normalized displacements. At each
interface the one-strip theorem is needed only while the displacement
lies inside the fixed margin. The resulting bound is uniform in k. -/
theorem continue_bounded (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) (hR : 0 ≤ R) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ (V : ℕ → ℝ) (valid : ℕ → Prop),
      valid k → |V k| ≤ R →
      (∀ i, j ≤ i → i < k → valid (i+1) → |V (i+1)| ≤ 2*R+1 →
        valid i ∧ |V i - V (i+1)| ≤
          C * scale i ^ (-η) * |V (i+1)| + C * Real.exp (-c * scale i)) →
      ∀ i, j ≤ i → i ≤ k → valid i ∧ |V i| ≤ 2*R+1 ∧
        |V i - V k| ≤ (2 * C / (1 - 2 ^ (-η)) * R + 2) * scale i ^ (-η) := by
  let L := 2 * C / (1 - 2 ^ (-η)) * R + 2
  have ht : Tendsto (fun i => L * scale i ^ (-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp scale_tendsto).const_mul L
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    ((critshift hC hη hc R).and (ht.eventually (gt_mem_nhds zero_lt_one)))
  filter_upwards [eventually_ge_atTop J] with j hj
  intro k _ V valid htop hV hstep
  have hb (i : ℕ) (hi : j ≤ i) (hi' : i ≤ k) (hm : MassSteps C η c i k V) :
      |V i| ≤ 2*R+1 ∧ |V i - V k| ≤ L * scale i ^ (-η) := by
    obtain ⟨hh,hL⟩ := hJ i (hj.trans hi)
    have hdiff : |V i - V k| ≤ L * scale i ^ (-η) := hh k hi' V hm hV
    refine ⟨?_,hdiff⟩
    change L * scale i ^ (-η) < 1 at hL
    linarith only [hR,hV,hL,hdiff,abs_sub_abs_le_abs_sub (V i) (V k)]
  have hs (i : ℕ) (hi : j ≤ i) (hi' : i ≤ k) : valid i ∧ MassSteps C η c i k V := by
    refine Nat.decreasingInduction
      (motive := fun r _ => j ≤ r → valid r ∧ MassSteps C η c r k V)
      ?_ ?_ hi' hi
    · intro r hr ih hjr
      have hnext := Nat.le_succ_of_le hjr
      obtain ⟨hvalid,hm⟩ := ih hnext
      obtain ⟨hv,he⟩ := hstep r hjr hr hvalid (hb (r+1) hnext hr hm).1
      refine ⟨hv,?_⟩
      intro t ht ht'
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact he
      · exact hm t hlt ht'
    · intro _
      exact ⟨htop,fun r hkr hrk => (not_lt_of_ge hkr hrk).elim⟩
  intro i hi hi'
  obtain ⟨hv,hm⟩ := hs i hi hi'
  exact ⟨hv,hb i hi hi' hm⟩

/-- A nonzero quadratic test produces data at large fixed scales with
a bound depending on the scale. The terminal displacement can be
arbitrarily large before applying the reverse estimate. -/
def Reaches (C η c : ℝ) (m test : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∃ M : ℝ, ∀ᶠ n in atTop, ε ≤ test n →
    ∃ k ≥ j, ∃ V : ℕ → ℝ, V k = m n ∧ |V j| ≤ M ∧ MassSteps C η c j k V

/-- Equation (masscompact): fix one scale before using the reverse bound. -/
theorem masscompact (hC : 0 < C) (hη : 0 < η) (hc : 0 < c)
    {m test : ℕ → ℝ} (hr : Reaches C η c m test) :
    ∀ ε > 0, ∃ L : ℝ, ∀ᶠ n in atTop, ε ≤ test n → |m n| ≤ L := by
  intro ε hε
  obtain ⟨j,hj,M,hM⟩ := ((mass_pair hC hη hc).and (hr ε hε)).exists
  refine ⟨(1 + 4 * poly C η j) * M + 4 * expo C c j, ?_⟩
  filter_upwards [hM] with n hn
  intro ht
  obtain ⟨k,hk,V,hV,hb,hs⟩ := hn ht
  rw [← hV]
  have hp := poly_nonneg hC hη j
  exact (hj k hk V hs).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)

/-- Escape of each fixed bounded quadratic test. This statement does not
assume any moments of the original inverse. -/
theorem test_escape (hC : 0 < C) (hη : 0 < η) (hc : 0 < c)
    {m test : ℕ → ℝ} (hr : Reaches C η c m test) (ht : ∀ n, 0 ≤ test n)
    (hm : Tendsto (fun n => |m n|) atTop atTop) :
    Tendsto test atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,hL⟩ := masscompact hC hη hc hr ε hε
  filter_upwards [hL, hm.eventually (eventually_gt_atTop L)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht n)]
  exact lt_of_not_ge fun h => (not_le_of_gt hn') (hn h)

end Critical.Paths
