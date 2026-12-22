import Critical.Families
import Critical.Dyadic

/-!
# Passing the two-path inequalities to limiting data

The order of quantifiers is significant. The terminal index tends to infinity
at a fixed dyadic index. Only then do we compare the full dyadic tails.
-/

noncomputable section
open Filter Topology
namespace Critical

/-- The reciprocal coupling clock in (pars). -/
def couplingClock (y : ℝ) : ℝ := y - (21 / 32) * Real.log y

private theorem clock_order {x y : ℝ} (hy : 2 ≤ y) (h : y ≤ x) :
    x - y ≤ 2 * (couplingClock x - couplingClock y) := by
  have hy' : 0 < y := by linarith
  have hx' : 0 < x := hy'.trans_le h
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  rw [Real.log_div hx'.ne' hy'.ne'] at hlog
  have hu : x / y ≤ (x-y)/2 + 1 := by
    rw [div_le_iff₀ hy']
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  unfold couplingClock
  linarith only [h, hu, hlog]

/-- On the eventual branch `y ≥ 2` the clock has a uniformly Lipschitz inverse. -/
theorem clock_inverse_bound {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    |x - y| ≤ 2 * |couplingClock x - couplingClock y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (clock_order hy h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · rw [abs_sub_comm x, abs_sub_comm (couplingClock x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (clock_order hx h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

namespace Scheme

variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]

/-- The matrix entry used here is the norm of the matrix difference.
For (critfast) use the reverse triangle inequality on this difference. -/
structure Coordinates (K : Type*) [TopologicalSpace K] where
  y : ℕ → K → ℝ
  gdist : ℕ → K → K → ℝ
  y_cont : ∀ j, Continuous (y j)
  g_cont : ∀ j, Continuous (Function.uncurry (gdist j))

def Coordinates.Y (D : Coordinates K) (p q : ℕ → K) (j : ℕ) : ℝ :=
  D.y j (q j) - D.y j (p j)

def Coordinates.G (D : Coordinates K) (p q : ℕ → K) (j : ℕ) : ℝ :=
  D.gdist j (p j) (q j)

/-- The part of (critpoint) concerning the coupling. Only the eventual lower
bound coming from `y_N / N → 1` is used. -/
def ClockWindow (u C η e : ℝ) (j : ℕ) (y : ℝ) : Prop :=
  2 ≤ y ∧ |couplingClock y - scale j - u| ≤ C * scale j ^ (-η) + |e|

/-- Pairwise estimates (critfast), (critmass), (critlaw) at one common index. -/
structure Step (C η ρ κ c : ℝ) (j : ℕ) (Y G V : ℕ → ℝ) (d : ℝ) : Prop where
  fast : |Y (j+1) - Y j| + scale j * |G (j+1) - G j| ≤
    C * scale j ^ (-η) * (weighted Y G j + weighted Y G (j+1)) +
      C * Real.exp (-4 * κ * scale j)
  mass : weighted Y G (j+1) < Real.exp (-2 * κ * scale j) →
    |V j - V (j+1)| ≤ C * scale j ^ (-ρ) * |V (j+1)| + C * Real.exp (-c * scale j)
  law : weighted Y G j < Real.exp (-κ * scale j) →
    d ≤ C * Real.exp (-c * scale j) + C * scale j ^ (1 / 4 : ℝ) * |V j|

variable (S : Scheme I K X)

/-- Conditions B (parameter part) and C. Both terminal sequences may be
different. The constant `C` can be enlarged to absorb the factor `1/2` in
the bound for the matrix difference. -/
def FiniteComparison (u : ℝ) : Prop :=
  ∃ (D : Coordinates K) (e : I → ℝ), Tendsto e S.cutoff (𝓝 0) ∧
    ∀ (i i' : ℕ → I) (a a' : ℕ → ℝ) (m m' : ℝ),
      Tendsto i atTop S.cutoff → Tendsto i' atTop S.cutoff →
      Tendsto a atTop (𝓝 m) → Tendsto a' atTop (𝓝 m') →
      ∃ C η ρ κ c : ℝ, 0 < C ∧ 0 < η ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        let p := S.data (i n) (a n)
        let q := S.data (i' n) (a' n)
        ClockWindow u C η (e (i n)) j (D.y j (p j)) ∧
        ClockWindow u C η (e (i' n)) j (D.y j (q j)) ∧
        |D.G p q j| ≤ (C/2) / scale j ∧
        Step C η ρ κ c j (D.Y p q) (D.G p q) (S.delta p q)
          (dist (S.coarse j (p j)) (S.coarse j (q j)))

theorem ClockWindow.compare {u C η e e' x y : ℝ} {j : ℕ}
    (hx : ClockWindow u C η e j x) (hy : ClockWindow u C η e' j y) :
    |y - x| ≤ 4 * C * scale j ^ (-η) + 2 * (|e| + |e'|) := by
  have h := abs_sub_le (couplingClock y) (scale j + u) (couplingClock x)
  rw [abs_sub_comm (scale j + u), ← sub_sub, ← sub_sub] at h
  linarith only [h, hx.2, hy.2, clock_inverse_bound hy.1 hx.1]

/-- Passage through the strict thresholds in (critmass) and (critlaw).
The strict limit comparisons ensure the finite inequalities apply eventually. -/
theorem Step.limit {C η ρ κ c d : ℝ} {j : ℕ} {Y G V : ℕ → ℝ}
    {Y' G' V' : ℕ → ℕ → ℝ} {d' : ℕ → ℝ}
    (hY : ∀ k, Tendsto (fun n => Y' n k) atTop (𝓝 (Y k)))
    (hG : ∀ k, Tendsto (fun n => G' n k) atTop (𝓝 (G k)))
    (hV : ∀ k, Tendsto (fun n => V' n k) atTop (𝓝 (V k)))
    (hd : Tendsto d' atTop (𝓝 d))
    (hs : ∀ᶠ n in atTop, Step C η ρ κ c j (Y' n) (G' n) (V' n) (d' n)) :
    Step C η ρ κ c j Y G V d := by
  have hw (k : ℕ) : Tendsto (fun n => weighted (Y' n) (G' n) k) atTop (𝓝 (weighted Y G k)) :=
    (hY k).abs.add ((hG k).abs.const_mul (scale k))
  constructor
  · exact le_of_tendsto_of_tendsto
      (((hY (j+1)).sub (hY j)).abs.add (((hG (j+1)).sub (hG j)).abs.const_mul (scale j)))
      ((((hw j).add (hw (j+1))).const_mul (C * scale j ^ (-η))).add_const _)
      (hs.mono fun _ h => h.fast)
  · intro ht
    exact le_of_tendsto_of_tendsto ((hV j).sub (hV (j+1))).abs
      (((hV (j+1)).abs.const_mul (C * scale j ^ (-ρ))).add_const _)
      ((hs.and ((hw (j+1)).eventually (gt_mem_nhds ht))).mono fun _ h => h.1.mass h.2)
  · intro ht
    exact le_of_tendsto_of_tendsto hd
      (((hV j).abs.const_mul (C * scale j ^ (1 / 4 : ℝ))).const_add _)
      ((hs.and ((hw j).eventually (gt_mem_nhds ht))).mono fun _ h => h.1.law h.2)

private theorem tends_abs {x b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |x j| ≤ b j) : Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h, hb.eventually (gt_mem_nhds hε)] with j hj hj'
  rw [Real.dist_eq, sub_zero]
  exact hj.trans_lt hj'

/-- The order of limits permits a vanishing shadow error of arbitrary rate here.
If the two laws differ, half their distance is eventually a lower bound for
the distances between the approximations. -/
private theorem distance_lower (h : S.Approximation) {p q : ℕ → K} {μ ν : X}
    (hp : S.Represents p μ) (hq : S.Represents q ν) :
    ∀ᶠ j in atTop, dist μ ν / 2 ≤ dist (S.coarse j (p j)) (S.coarse j (q j)) := by
  by_cases he : μ = ν
  · subst ν
    rw [dist_self, zero_div]
    exact Eventually.of_forall fun _ => dist_nonneg
  have he' : 0 < dist μ ν / 4 := div_pos (dist_pos.mpr he) (by norm_num)
  filter_upwards [hp.2, hq.2, h.small.eventually (gt_mem_nhds he')] with j hj hj' hε
  change S.error j < dist μ ν / 4 at hε
  linarith only [hj, hj', hε, dist_triangle μ (S.coarse j (p j)) ν,
    dist_triangle_right (S.coarse j (p j)) ν (S.coarse j (q j))]

/-- Passing all finite two-path estimates to the limiting data. -/
theorem comparison_limit {u : ℝ} (h : S.Approximation) (hc : S.FiniteComparison u)
    {p q : ℕ → K} {μ ν : X} (hp : S.Represents p μ) (hq : S.Represents q ν) :
    ∃ D : Coordinates K, DyadicComparison (D.Y p q) (D.G p q) (S.delta p q) (dist μ ν / 2) := by
  obtain ⟨D,e,he,hs⟩ := hc
  obtain ⟨i,a,m,hi,ha,hp'⟩ := hp.1
  obtain ⟨i',a',m',hi',ha',hq'⟩ := hq.1
  obtain ⟨C,η,ρ,κ,c,hC,hη,hρ,hκ,hc,hpair⟩ := hs i i' a a' m m' hi hi' ha ha'
  let P := fun n => S.data (i n) (a n)
  let Q := fun n => S.data (i' n) (a' n)
  have htP (j : ℕ) : Tendsto (fun n => P n j) atTop (𝓝 (p j)) := tendsto_pi_nhds.mp hp' j
  have htQ (j : ℕ) : Tendsto (fun n => Q n j) atTop (𝓝 (q j)) := tendsto_pi_nhds.mp hq' j
  have hY (j : ℕ) : Tendsto (fun n => D.Y (P n) (Q n) j) atTop (𝓝 (D.Y p q j)) :=
    ((D.y_cont j).continuousAt.tendsto.comp (htQ j)).sub
      ((D.y_cont j).continuousAt.tendsto.comp (htP j))
  have hG (j : ℕ) : Tendsto (fun n => D.G (P n) (Q n) j) atTop (𝓝 (D.G p q j)) :=
    (D.g_cont j).continuousAt.tendsto.comp ((htP j).prodMk_nhds (htQ j))
  have hV (j : ℕ) : Tendsto (fun n => S.delta (P n) (Q n) j) atTop (𝓝 (S.delta p q j)) :=
    ((h.mass_cont j).continuousAt.tendsto.comp (htQ j)).sub
      ((h.mass_cont j).continuousAt.tendsto.comp (htP j))
  have hd (j : ℕ) :
      Tendsto (fun n => dist (S.coarse j (P n j)) (S.coarse j (Q n j))) atTop
        (𝓝 (dist (S.coarse j (p j)) (S.coarse j (q j)))) :=
    ((h.coarse_cont j).continuousAt.tendsto.comp (htP j)).dist
      ((h.coarse_cont j).continuousAt.tendsto.comp (htQ j))
  have hy : Tendsto (D.Y p q) atTop (𝓝 0) := by
    have hl : Tendsto (fun j => 4 * C * scale j ^ (-η)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hη).comp scale_tendsto).const_mul (4 * C)
    apply tends_abs hl
    filter_upwards [hpair] with j hj
    have herr := (((he.comp hi).abs.add (he.comp hi').abs).const_mul 2).const_add
      (4 * C * scale j ^ (-η))
    rw [abs_zero, zero_add, mul_zero, add_zero] at herr
    exact le_of_tendsto_of_tendsto (hY j).abs herr (hj.mono fun _ hh => hh.1.compare hh.2.1)
  have hg : ∀ᶠ j in atTop, |D.G p q j| ≤ (C/2) / scale j := by
    filter_upwards [hpair] with j hj
    exact le_of_tendsto (hG j).abs (hj.mono fun _ hh => hh.2.2.1)
  have hglim : Tendsto (D.G p q) atTop (𝓝 0) :=
    tends_abs (tendsto_const_nhds.div_atTop scale_tendsto) hg
  refine ⟨D,hy,hglim,C,η,ρ,κ,c,hC,hη,hρ,hκ,hc,?_⟩
  have hy' : ∀ᶠ j in atTop, |D.Y p q j| < C / 2 :=
    hy.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [hpair, hg, hy', S.distance_lower h hp hq] with j hj hgj hyj hdj
  have hs' := Step.limit (Y' := fun n => D.Y (P n) (Q n))
    (G' := fun n => D.G (P n) (Q n)) (V' := fun n => S.delta (P n) (Q n))
    hY hG hV (hd j) (hj.mono fun _ hh => hh.2.2.2)
  refine ⟨?_, hs'.fast, hs'.mass, fun ht => hdj.trans (hs'.law ht)⟩
  have hgj' := (le_div_iff₀ (scale_pos j)).mp hgj
  unfold weighted
  linarith only [hgj', hyj]

/-- §3, uniqueness up to a mass translation, from finite-cutoff estimates. -/
theorem rigidity {u : ℝ} (h : S.Approximation) (hc : S.FiniteComparison u) :
    S.Rigidity := by
  intro p q μ ν hp hq
  obtain ⟨_,hdy⟩ := S.comparison_limit h hc hp hq
  obtain ⟨v,hv,hd⟩ := hdy.compare
  refine ⟨v,hv,fun hz => dist_le_zero.mp ?_⟩
  linarith only [hd hz]

end Scheme
end Critical
