import Critical.Comparison

/-!
Comparison with an arbitrary second array of physical records. Only the
canonical side has to come from the standard chart. In particular neither
a sequence of canonical displacements for the other side nor any relation
between the initial (cutoff) masses of the two arrays is required.
-/

noncomputable section
open Filter Topology
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
variable (S : Scheme I K X) (D : Coordinates K)

/-- Tests on the two arrays at fixed dyadic scale and then large cutoff.
Each side can have its own vanishing clock error. -/
def CrossBounds (u : ℝ) (P Q : ℕ → ℕ → K) : Prop :=
  ∃ (e e' : ℕ → ℝ) (C η ρ κ c : ℝ),
    Tendsto e atTop (𝓝 0) ∧ Tendsto e' atTop (𝓝 0) ∧
    0 < C ∧ 0 < η ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ClockWindow u C η (e n) j (D.y j (P n j)) ∧
      ClockWindow u C η (e' n) j (D.y j (Q n j)) ∧
      |D.G (P n) (Q n) j| ≤ (C/2) / scale j ∧
      Step C η ρ κ c j (D.Y (P n) (Q n)) (D.G (P n) (Q n)) (S.delta (P n) (Q n))
        (dist (S.coarse j (P n j)) (S.coarse j (Q n j)))

theorem CrossBounds.reindex {S : Scheme I K X} {D : Coordinates K} {u : ℝ}
    {P Q : ℕ → ℕ → K} (h : S.CrossBounds D u P Q) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : S.CrossBounds D u (P ∘ σ) (Q ∘ σ) := by
  obtain ⟨e,e',C,η,ρ,κ,c,he,he',hC,hη,hρ,hκ,hc,hb⟩ := h
  exact ⟨e ∘ σ,e' ∘ σ,C,η,ρ,κ,c,he.comp hσ,he'.comp hσ,hC,hη,hρ,hκ,hc,
    hb.mono fun _ hj => hσ.eventually hj⟩

private theorem tends_abs_cross {x b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, |x j| ≤ b j) : Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h, hb.eventually (gt_mem_nhds hε)] with j hj hj'
  rw [Real.dist_eq, sub_zero]
  exact hj.trans_lt hj'

omit [TopologicalSpace K] in
private theorem distance_cross {p q : ℕ → K} {μ ν : X}
    (hp : Tendsto (fun j => S.coarse j (p j)) atTop (𝓝 μ))
    (hq : Tendsto (fun j => S.coarse j (q j)) atTop (𝓝 ν)) :
    ∀ᶠ j in atTop, dist μ ν / 2 ≤ dist (S.coarse j (p j)) (S.coarse j (q j)) := by
  by_cases he : μ = ν
  · subst ν
    rw [dist_self, zero_div]
    exact Eventually.of_forall fun _ => dist_nonneg
  exact (hp.dist hq).eventually (le_mem_nhds (half_lt_self (dist_pos.mpr he)))

/-- The strict thresholds for one step only have to hold on the limit.
The finite tests then apply eventually at that fixed scale. -/
theorem cross_limit {u : ℝ} (h : S.Approximation) {P Q : ℕ → ℕ → K}
    (hb : S.CrossBounds D u P Q)
    {p q : ℕ → K} {μ ν : X} (hp' : Tendsto P atTop (𝓝 p)) (hq' : Tendsto Q atTop (𝓝 q))
    (hp : Tendsto (fun j => S.coarse j (p j)) atTop (𝓝 μ))
    (hq : Tendsto (fun j => S.coarse j (q j)) atTop (𝓝 ν)) :
    DyadicComparison (D.Y p q) (D.G p q) (S.delta p q) (dist μ ν / 2) := by
  obtain ⟨e,e',C,η,ρ,κ,c,he,he',hC,hη,hρ,hκ,hc,hpair⟩ := hb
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
    apply tends_abs_cross hl
    filter_upwards [hpair] with j hj
    have herr := ((he.abs.add he'.abs).const_mul 2).const_add
      (4 * C * scale j ^ (-η))
    rw [abs_zero, zero_add, mul_zero, add_zero] at herr
    exact le_of_tendsto_of_tendsto (hY j).abs herr (hj.mono fun _ hh => hh.1.compare hh.2.1)
  have hg : ∀ᶠ j in atTop, |D.G p q j| ≤ (C/2) / scale j := by
    filter_upwards [hpair] with j hj
    exact le_of_tendsto (hG j).abs (hj.mono fun _ hh => hh.2.2.1)
  have hglim : Tendsto (D.G p q) atTop (𝓝 0) :=
    tends_abs_cross (tendsto_const_nhds.div_atTop scale_tendsto) hg
  refine ⟨hy,hglim,C,η,ρ,κ,c,hC,hη,hρ,hκ,hc,?_⟩
  have hy' : ∀ᶠ j in atTop, |D.Y p q j| < C / 2 :=
    hy.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  filter_upwards [hpair, hg, hy', S.distance_cross hp hq] with j hj hgj hyj hdj
  have hs' := Step.limit (Y' := fun n => D.Y (P n) (Q n))
    (G' := fun n => D.G (P n) (Q n)) (V' := fun n => S.delta (P n) (Q n))
    hY hG hV (hd j) (hj.mono fun _ hh => hh.2.2.2)
  refine ⟨?_, hs'.fast, hs'.mass, fun ht => hdj.trans (hs'.law ht)⟩
  have hgj' := (le_div_iff₀ (scale_pos j)).mp hgj
  unfold weighted
  linarith only [hgj', hyj]

end Critical.Scheme
