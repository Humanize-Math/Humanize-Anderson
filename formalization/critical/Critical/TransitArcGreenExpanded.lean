import Critical.SpatialRestartGap
import Critical.AlarmPacking

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcStereoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



local instance arcStereoMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcStereoBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}


def expandedCount (n : ℕ) : ℕ := (2*515+1)^4*n

private theorem patch_union {w : ℝ} (hw : 0 < w) (hu : w ≤ 1) (x : UnitTorus)
    {n : ℕ} (H : ℕ → UnitTorus → Prop)
    (h : ∀ a : UnitTorus, ∃ t : Finset ℕ, t.card ≤ n ∧
      ∀ l y, dist y a ≤ w → H l y → l ∈ t) :
    ∃ t : Finset ℕ, t.card ≤ expandedCount n ∧
      ∀ l y, dist y x ≤ 512*w → H l y → l ∈ t := by
  classical
  obtain ⟨c⟩ := Seed.cover hw
  choose t ht ht' using h
  let u := Finset.univ.filter (fun j => x ∈ Metric.ball (c.center j) (515*w))
  have hb : u.card ≤ (2*515+1)^4 := by
    have he := c.overlap hw hu (show (0:ℝ) < 515 by norm_num) x
    simp only [Set.indicator,Finset.sum_boole] at he
    exact_mod_cast he
  refine ⟨u.biUnion (fun j => t (c.center j)),?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun j _ => ht (c.center j))).trans
      ((by simp : (∑ _j ∈ u, n) = u.card*n).le.trans (Nat.mul_le_mul_right _ hb)))
  intro l y hy hl
  have he := c.near y
  refine Finset.mem_biUnion.mpr ⟨c.label y,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩,ht' _ _ _ he hl⟩
  linarith only [dist_triangle x y (c.center (c.label y)),dist_comm x y,hw,hy,he]

theorem choose_expanded (h : s.Room w) {l k n f : ℕ} (hl : l < s.grid.k) (hk : l ≤ k)
    {r : ℝ} (hr : r ≤ Real.sqrt (s.grid.t (l+1))) (x : UnitTorus)
    (hu : (A^2+1)*Real.sqrt (s.grid.t (l+1)) ≤ 1)
    (I : Fin (expandedCount n+1) → ℕ) (T : Fin (expandedCount n+1) → ℝ)
    (ht : ∀ i, 0 < T i)
    (hs : ∀ i j, i < j → A^2*T j ≤ T i)
    (hc : ∀ i, s.grid.t (l+1) ≤ A^f*T i)
    (hd : ∀ i g, I i ≤ g → g < l → T i ≤ s.grid.t (g+1))
    {z : ℕ → Ω} (hz : Cloud.CompactPast s.grid (fun r => h.mask r z) k n f A) :
    ∃ i, h.Vacant z x (512*A^2*r) (T i) (I i) l := by
  classical
  let H (g : ℕ) (y : UnitTorus) := g < l ∧ s.grid.t (l+1) ≤ A^f*s.grid.t (g+1) ∧ h.mask g z y ≠ 0
  have ht' := s.grid.pos (l+1)
  have he (a : UnitTorus) : ∃ t : Finset ℕ, t.card ≤ n ∧
      ∀ g y, dist y a ≤ (A^2+1)*Real.sqrt (s.grid.t (l+1)) → H g y → g ∈ t := by
    obtain ⟨t,ht,hh⟩ := hz l hk hl a
    exact ⟨t,ht,fun g y hy hg => hh g hg.1 hg.2.1 y hy hg.2.2⟩
  obtain ⟨t,htt,hnear⟩ := patch_union (by positivity) hu x H he
  have h₁' (g) (hg : g < l) (ht : s.grid.t (l+1) ≤ A^f*s.grid.t (g+1)) (y : UnitTorus)
      (hy : dist y x ≤ (512*A^2+1)*Real.sqrt (s.grid.t (l+1))) (hn : h.mask g z y ≠ 0) : g ∈ t :=
    hnear g y (by linarith only [hy,Real.sqrt_nonneg (s.grid.t (l+1))]) ⟨hg,ht,hn⟩
  by_contra! hfail
  unfold Vacant at hfail
  push_neg at hfail
  choose g hg hg' y hy hy' using hfail
  have hh (i) : g i ∈ t := by
    obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp (hg i)
    have h₁ := (hc i).trans (mul_le_mul_of_nonneg_left (hd i (g i) hi hj)
      (pow_nonneg s.pos.le _))
    have h₂ : dist (y i) x ≤ (512*A^2+1)*Real.sqrt (s.grid.t (l+1)) := by
      rw [add_mul,one_mul]
      exact (hy i).trans (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
        ((div_le_self (Real.sqrt_nonneg _) (by norm_num : (1:ℝ) ≤ 10)).trans
          (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hj.le) hl))))
    exact h₁' _ hj h₁ _ h₂ (hy' i)
  have hh' (i) : s.grid.t (g i+1) < A^2*T i := by
    refine ((div_lt_iff₀' (sq_pos_of_pos s.rolling_good.2.1.1)).mp (hg' i)).trans_le ?_
    have := ht i
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le s.pos.le) _) (by positivity)
  have he {i j} (hij : i < j) : g i ≠ g j := by
    intro heq
    have hu := hd i (g i) (Finset.mem_Ico.mp (hg i)).1 (Finset.mem_Ico.mp (hg i)).2
    rw [heq] at hu
    exact (not_lt_of_ge ((hs i j hij).trans hu)) (hh' j)
  let e (i) : ↥t := ⟨g i,hh i⟩
  have he' : Function.Injective e := by
    intro i j hij
    have hh : g i = g j := congrArg Subtype.val hij
    exact le_antisymm (le_of_not_gt (fun hm => he hm hh.symm))
      (le_of_not_gt fun hm => he hm hh)
  have hx' := Fintype.card_le_of_injective e he'
  rw [Fintype.card_fin,Fintype.card_coe] at hx'
  exact Nat.not_succ_le_self _ (hx'.trans htt)

end Room
end Gauge
end Critical.Shield.Method.Vary
