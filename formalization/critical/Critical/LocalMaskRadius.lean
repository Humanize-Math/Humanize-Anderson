import Critical.LocalMaskStep

/-! The geometric bound is uniform over layer indices. Only the earlier
intervals are required to be full, so a shortened terminal interval costs
one further radius. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)

private def geo (s : Setup β) := Real.sqrt (1+s.g) / (Real.sqrt (1+s.g)-1)

private theorem geo_pos (s : Setup β) : 0 < geo s := by
  have hh : 1 < Real.sqrt (1+s.g) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [s.ratio]
  exact div_pos (zero_lt_one.trans hh) (sub_pos.mpr hh)

private theorem geo_step (s : Setup β) :
    geo s + Real.sqrt (1+s.g) = geo s * Real.sqrt (1+s.g) := by
  have hh : 1 < Real.sqrt (1+s.g) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [s.ratio]
  unfold geo
  field_simp [(sub_pos.mpr hh).ne']
  ring

def dependency := (geo s + 1) * m.factor

theorem dependency_pos : 0 < m.dependency :=
  mul_pos (add_pos (geo_pos _) zero_lt_one) m.factor_pos

private theorem early_cost (hn : 0 < n) (j : ℕ) (hj : j < r.k) :
    m.cost r n j ≤ geo s * m.reach n (Real.sqrt (r.t j)) := by
  induction j with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,reach]
    exact mul_nonneg (geo_pos s).le
      (mul_nonneg (mul_pos m.factor_pos hn).le (Real.sqrt_nonneg _))
  | succ j ih =>
    have hw : Real.sqrt (r.t (j+1)) = Real.sqrt (1+s.g)*Real.sqrt (r.t j) := by
      rw [← r.full j hj,Real.sqrt_mul (by linarith only [s.ratio] : 0 ≤ 1+s.g)]
    rw [m.cost_step,hw]
    refine (add_le_add_right (ih (Nat.lt_of_succ_lt hj)) _).trans_eq ?_
    unfold reach
    linear_combination m.factor * n * Real.sqrt (r.t j) * geo_step s

theorem cost_bound (hn : 0 < n) (j : ℕ) (hj : j < r.k) :
    m.cost r n (j+1) ≤ m.dependency*n*Real.sqrt (r.t (j+1)) := by
  have hm := Real.sqrt_le_sqrt (r.step j hj).1
  have he := (m.early_cost r hn j hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (mul_pos m.factor_pos hn).le) (geo_pos s).le)
  rw [m.cost_step]
  refine (add_le_add_right he _).trans_eq ?_
  unfold reach dependency
  ring

variable (hn : 0 < n) (b : Sample (Space Ω))
  {x : UnitTorus} {u v : Space Ω} {j : ℕ}

/-- Only the initial form and the auxiliary inputs strictly before j
are needed for the pre-insertion tests. -/
structure Coincide (n : ℝ) (b : Sample (Space Ω)) (j : ℕ) (x : UnitTorus)
    (u v : Space Ω) : Prop where
  initial : AgreeOn (b.A u) (b.A v) x (m.dependency*n*Real.sqrt (r.t (j+1)))
  earlier : ∀ i < j, ∀ z ∈ testing (m.dependency*n*Real.sqrt (r.t (j+1))) x,
    m.input W r n i u z = m.input W r n i v z

variable {W m r b}

theorem Coincide.prior (h : m.Coincide W r n b j x u v) (hn' : 1 ≤ n) (hj : j < r.k) :
    AgreeOn ((m.prior W r a hn b j).A u) ((m.prior W r a hn b j).A v) x
      (0 + m.reach n (Real.sqrt (r.t (j+1)))) := by
  have hc : 0 + m.reach n (Real.sqrt (r.t (j+1))) + m.cost r n j ≤
      m.dependency*n*Real.sqrt (r.t (j+1)) := by
    rw [zero_add,add_comm,← m.cost_step]
    exact m.cost_bound r hn _ hj
  apply m.prior_local W r a hn b hn' j (h.initial.mono hc)
  intro i hi z hz
  exact h.earlier i hi z (Metric.closedBall_subset_closedBall hc hz)

theorem Coincide.tests (h : m.Coincide W r n b j x u v) (hn' : 1 ≤ n) (hj : j < r.k)
    (y : UnitTorus) (hy : dist y x ≤ 2*Real.sqrt (r.t (j+1))) :
    let t := r.t (j+1)
    let w := Real.sqrt t
    let l := m.prior W r a hn b j
    (m.probes w).run l a t (m.C*n*w) u y = (m.probes w).run l a t (m.C*n*w) v y ∧
    Screen.rayleigh a (Screen.form (l.A u)) t (testing (m.width.B*w) y) =
      Screen.rayleigh a (Screen.form (l.A v)) t (testing (m.width.B*w) y) :=
  m.tests_local r a hn' j _ (h.prior a hn hn' hj) y (by simpa using hy)

theorem Coincide.decision (h : m.Coincide W r n b j x u v) (hn' : 1 ≤ n) (hj : j < r.k) :
    let l := m.prior W r a hn b j
    (m.test r a n j l).F u x = (m.test r a n j l).F v x :=
  m.choice_local r a hn' j _ (h.prior a hn hn' hj) x (by
    rw [dist_self,zero_add]; positivity)

theorem Coincide.alarm (h : m.Coincide W r n b j x u v) (hn' : 1 ≤ n) (hj : j < r.k) :
    let l := m.prior W r a hn b j
    m.alarm r a n j l x u ↔ m.alarm r a n j l x v := by
  intro l
  unfold Method.alarm
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  obtain ⟨hl,hr⟩ := h.tests a hn hn' hj y hy
  rw [hl,hr]

theorem Coincide.mask (h : m.Coincide W r n b j x u v) (hn' : 1 ≤ n) (hj : j < r.k)
    (hc : m.input W r n j u x = m.input W r n j v x) :
    let p := (m.rule W r a n).paint r hn b
    p.m j u x = p.m j v x := by
  intro p
  unfold p
  rw [Rule.equation]
  exact m.mask_local W r a hn' j (m.prior W r a hn b j) (h.prior a hn hn' hj)
    x (by rw [dist_self,zero_add]; positivity) hc

end Method
end Critical.Shield
