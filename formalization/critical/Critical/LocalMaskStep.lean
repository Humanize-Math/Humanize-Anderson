import Critical.LocalMask

/-! A deterministic bound for the radius of dependence of every local
test, before estimating the geometric sum of physical radii. -/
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

/-- Three additional radii pay for the cell, the convolution and the
support enlargement through the truncated heat. -/
def factor := m.width.B + m.C + 3

def reach (n w : ℝ) := m.factor * n * w

def cost (n : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, m.reach n (Real.sqrt (r.t (i+1)))

theorem factor_pos : 0 < m.factor := by
  unfold factor
  linarith only [m.size,m.width.wide]

theorem room (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    2*w + m.width.B*w ≤ m.reach n w ∧ 2*w + m.C*n*w ≤ m.reach n w := by
  have hn' := zero_lt_one.trans_le hn
  have hb : 0 ≤ m.width.B := le_trans (by norm_num : (0:ℝ) ≤ 4) m.width.wide
  have hu := mul_le_mul_of_nonneg_left hn hb
  have ht := mul_pos m.size hn'
  unfold reach factor
  constructor
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn,hu,ht]) hw.le
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn,hu,hb]) hw.le

theorem reach_large (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) : w ≤ m.reach n w := by
  have h := (m.room hn hw).1
  linarith only [h,hw,mul_le_mul_of_nonneg_right m.width.wide hw.le]

theorem cost_step (n : ℝ) (j : ℕ) : m.cost r n (j+1) =
    m.cost r n j + m.reach n (Real.sqrt (r.t (j+1))) := by
  rw [cost,cost,Finset.sum_range_succ]

variable {Z : Type} [MeasurableSpace Z] {x : UnitTorus} {R : ℝ}

theorem tests_local (hn : 1 ≤ n) (j : ℕ) (b : Sample Z) {u v : Z}
    (h : AgreeOn (b.A u) (b.A v) x (R + m.reach n (Real.sqrt (r.t (j+1)))))
    (z : UnitTorus) (hz : dist z x ≤ R+2*Real.sqrt (r.t (j+1))) :
    let t := r.t (j+1)
    let w := Real.sqrt t
    (m.probes w).run b a t (m.C*n*w) u z = (m.probes w).run b a t (m.C*n*w) v z ∧
    Screen.rayleigh a (Screen.form (b.A u)) t (testing (m.width.B*w) z) =
      Screen.rayleigh a (Screen.form (b.A v)) t (testing (m.width.B*w) z) := by
  intro t w
  obtain ⟨hl,hr⟩ := m.room hn (Real.sqrt_pos.mpr (r.pos (j+1)))
  exact ⟨(m.probes w).run_local b a t (h.shrink (by linarith only [hz,hr])),
    (h.shrink (by linarith only [hz,hl])).rayleigh a t⟩

theorem choice_local (hn : 1 ≤ n) (j : ℕ) (b : Sample Z) {u v : Z}
    (h : AgreeOn (b.A u) (b.A v) x (R + m.reach n (Real.sqrt (r.t (j+1)))))
    (z : UnitTorus) (hz : dist z x ≤ R+2*Real.sqrt (r.t (j+1))) :
    (m.test r a n j b).F u z = (m.test r a n j b).F v z := by
  have h₁ := (m.tests_local r a hn j b h z hz).1
  obtain ⟨h₂,h₃⟩ := m.tests_local r (sensorRef s a) hn j b h z hz
  simp only [test,Frozen.guarded,h₁,h₂,h₃]

theorem mask_local (hn : 1 ≤ n) (j : ℕ) (b : Sample (Space Ω)) {u v : Space Ω}
    (h : AgreeOn (b.A u) (b.A v) x (R + m.reach n (Real.sqrt (r.t (j+1)))))
    (z : UnitTorus) (hz : dist z x ≤ R+Real.sqrt (r.t (j+1)))
    (ha : m.input W r n j u z = m.input W r n j v z) :
    m.amplitude W r a n j b u z = m.amplitude W r a n j b v z := by
  apply Choice.mask_local _ _ _ _ ha
  intro y hy
  exact m.choice_local r a hn j b h y (by
    linarith only [hz,hy,dist_comm y z,dist_triangle y z x])

variable (hn : 0 < n) (b : Sample (Space Ω))

def prior (j : ℕ) : Sample (Space Ω) :=
  (((m.rule W r a n).flow r hn b).layer b j).start

theorem prior_local (hn' : 1 ≤ n) (j : ℕ) {u v : Space Ω} {R : ℝ}
    (h : AgreeOn (b.A u) (b.A v) x (R + m.cost r n j))
    (ha : ∀ i < j, ∀ z ∈ testing (R + m.cost r n j) x,
      m.input W r n i u z = m.input W r n i v z) :
    AgreeOn ((m.prior W r a hn b j).A u) ((m.prior W r a hn b j).A v) x R := by
  induction j generalizing R with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,add_zero] at h
    exact h
  | succ j ih =>
    let w := Real.sqrt (r.t (j+1))
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have hr : R + m.cost r n (j+1) = R + m.reach n w + m.cost r n j := by
      rw [m.cost_step]; unfold w; ring
    rw [hr] at h ha
    have hh := ih h (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    let f := m.rule W r a n
    apply f.update_local r hn b j
      (hh.mono (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))))
    rw [f.equation]
    intro z hz
    apply m.mask_local W r a hn' j (m.prior W r a hn b j) hh z hz
    apply ha j (Nat.lt_succ_self _)
    have hc : 0 ≤ m.cost r n j := Finset.sum_nonneg fun i _ =>
      (Real.sqrt_nonneg _).trans (m.reach_large hn' (Real.sqrt_pos.mpr (r.pos (i+1))))
    change dist z x ≤ R+w at hz
    exact hz.trans ((add_le_add_left (m.reach_large hn' hw) R).trans
      (le_add_of_nonneg_right hc))

end Method
end Critical.Shield
