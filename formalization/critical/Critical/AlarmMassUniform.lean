import Critical.AlarmMassEdgesLimit

/-! Uniformity of the two edge errors along every retained arc. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem Mass.uniform {P : ℕ → ℝ → Prop} {F : ℕ → ℝ → ℝ}
    (hp : ∀ n, ∃ t, P n t) (hn : ∀ n t, 0 ≤ F n t)
    (h : ∀ x : ℕ → ℝ, (∀ n, P n (x n)) → Tendsto (fun n => F n (x n)) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧
      ∀ t, P n t → F n t ≤ e n := by
  classical
  have hc (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ t, P n t → F n t ≤ ε := by
    choose x hx using hp
    have hs (n : ℕ) : ∃ t, P n t ∧ ((∃ u, P n u ∧ ε < F n u) → ε < F n t) := by
      by_cases hg : ∃ u, P n u ∧ ε < F n u
      · obtain ⟨z,hz,hz'⟩ := hg
        exact ⟨z,hz,fun _ => hz'⟩
      exact ⟨x n,hx n,fun hh => (hg hh).elim⟩
    choose y hy hy' using hs
    filter_upwards [(h y hy).eventually (gt_mem_nhds he)] with n h₁
    exact fun t ht => le_of_not_gt fun h₂ => not_lt_of_ge (le_of_lt h₁)
      (hy' n ⟨t,ht,h₂⟩)
  let s := fun n => F n '' {t | P n t}
  have hh (n : ℕ) : (s n).Nonempty := by
    obtain ⟨t,ht⟩ := hp n
    exact ⟨F n t,t,ht,rfl⟩
  have hb : ∀ᶠ n in atTop, 0 ≤ sSup (s n) ∧
      ∀ t, P n t → F n t ≤ sSup (s n) := by
    filter_upwards [hc 1 zero_lt_one] with n hh'
    have h₀ : BddAbove (s n) := by
      refine ⟨1,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact hh' t ht
    obtain ⟨x,hx⟩ := hp n
    exact ⟨(hn n x).trans (le_csSup h₀ ⟨x,hx,rfl⟩),fun t ht =>
      le_csSup h₀ ⟨t,ht,rfl⟩⟩
  refine ⟨fun n => sSup (s n),tendsto_order.mpr ⟨?_,?_⟩,hb⟩
  · intro ε he
    exact hb.mono fun _ h' => he.trans_le h'.1
  · intro ε he
    filter_upwards [hc _ (half_pos he)] with n h'
    refine lt_of_le_of_lt (csSup_le (hh n) ?_) (half_lt_self he)
    rintro _ ⟨x,hx,rfl⟩
    exact h' x hx

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
theorem below_cut (r : v.Retained) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ≤ r.logRadius (j+1)) :
    radiusTime x ≤ v.cut := by
  have he : x ≤ r.logRadius (r.k+1) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hx
    | of_succ j hj ih => exact ih (hx.trans (r.ordered _ hj))
  rw [r.log_last] at he
  exact (Real.le_log_iff_exp_le (Real.sqrt_pos.mpr v.positive)).mp he |>
    fun h => (pow_le_pow_left₀ (Real.exp_pos _).le h 2).trans_eq (Real.sq_sqrt v.positive.le)

theorem cut_zero (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop) :
    Tendsto (fun n => (b n).cut) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (b n).positive.le) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop q.setup.beta))
  intro n
  have hj : (step n).k + 1 ≤ (b n).p.r.k := (step n).prior.trans_lt (b n).inside
  exact (step n).next.le.trans (((b n).p.r.last _ hj).trans (Real.exp_le_exp.mpr
    (by change -2*β*(b n).p.N ≤ -(β*(b n).p.i.length)
        linarith only [mul_le_mul_of_nonneg_left (h n).high q.setup.beta.le])))

theorem edge_uniform (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : Tendsto G atTop (𝓝 1))
    (ha : ∀ᶠ n in atTop, (b n).p.a.ω = matrixSymbol (G n)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧
      ∀ x : ℝ, radiusTime x ≤ (b n).cut →
      edgeError (b n).p.a x (coefficient (G n)) ≤ e n := by
  refine Mass.uniform (fun n => ⟨(step n).logRadius ((step n).k+1),
    (step n).below_cut le_rfl le_rfl⟩) (fun n t => by unfold edgeError; positivity) ?_
  intro x hx
  exact edge_error_limit hG ha (squeeze_zero (fun _ => (Mass.pos _).le) hx (cut_zero step h hl))

end Visit.Retained
end Critical.Shield.Alarm
