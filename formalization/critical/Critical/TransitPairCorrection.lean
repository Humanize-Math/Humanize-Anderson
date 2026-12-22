import Critical.TransitGatePairAdjustment

/-! A small error at the finer radius can be removed by one mass
correction. The coarser radius pays only the finite slope times that
correction. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitPairCorrectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}



def correctionSize (β E : ℝ) :=
  min (Real.sqrt (β/2)) ((E/4)/(2*(2/β)^(1/4:ℝ)))

theorem Match.correct {β M N E a X Y D α : ℝ} {F G : ℝ → ℝ}
    (hb : 0 < β) (hu : β ≤ 1) (hm : 0 < M) (hn : 0 < N) (hl : N ≤ 2*M)
    (hα : α ≤ 1/2) (he : 0 < E) (hd : |a|+1 ≤ D)
    (hf : |F a-X| ≤ correctionSize β E/2) (hg : |Y-G a| ≤ E/4)
    (hs : ∀ x : ℝ, |x-a| ≤ Real.sqrt (β/2) → |x| ≤ D →
      MassSlope F (β*N) N α x a ∧ MassSlope G (β*M) N α x a) :
    ∃ x : ℝ, |x-a| ≤ Real.sqrt (β/2) ∧ |x| ≤ D ∧ F x = X ∧ |Y-G x| ≤ E/2 := by
  let t := correctionSize β E
  have ht : 0 ≤ t := le_min (Real.sqrt_nonneg _) (by positivity)
  have ht' : t ≤ Real.sqrt (β/2) := min_le_left _ _
  have ht₁ := ht'.trans (Real.sqrt_le_one.mpr (by linarith only [hu]))
  have hD : |a|+t ≤ D := by linarith only [ht₁,hd]
  have hd' {x : ℝ} (h : |x-a| ≤ t) : |x| ≤ D :=
    by
    have he := abs_add_le (x-a) a
    rw [sub_add_cancel] at he
    linarith only [he,h,hD]
  have hr := mul_pos hb hn
  have hw : 1 ≤ (N/(β*N))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ hr,one_mul]
    exact mul_le_of_le_one_left hn.le hu
  have hF := hf.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left ht hw) (by norm_num))
  have hl' : |a-t-a| ≤ t := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht]
  have hr' : |a+t-a| ≤ t := by rw [add_sub_cancel_left,abs_of_nonneg ht]
  obtain ⟨hx,hx'⟩ := Match.seek hr hn hα ht hD hF
    (hs _ (hl'.trans ht') (hd' hl')).1 (hs _ (hr'.trans ht') (hd' hr')).1
  let x := Match.shoot F D X a
  refine ⟨x,hx.trans ht',hd' hx,hx',?_⟩
  have hG := (hs x (hx.trans ht') (hd' hx)).2.close_value hb hm hn hl (by linarith only [hα])
  rw [abs_sub_comm a x,abs_sub_comm (G x)] at hG
  have hcost : 2*(2/β)^(1/4:ℝ)*|x-a| ≤ E/4 :=
    (le_div_iff₀' (by positivity : 0 < 2*(2/β)^(1/4:ℝ))).mp (hx.trans (min_le_right _ _))
  exact (abs_sub_le Y (G a) (G x)).trans (by linarith only [hg,hG,hcost])

private theorem interval_join {x a b t y : ℝ} (h : |x-a| ≤ t)
    (hy : y ∈ uIoo x b) : |y-a| ≤ t ∨ y ∈ uIoo a b := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rcases le_total x b with hl|hl
  · rw [uIoo_of_le hl] at hy
    rcases le_or_gt y a with h|h
    · exact .inl (abs_le.mpr ⟨by linarith only [hy.1,h₁],by linarith only [h,h₁,h₂]⟩)
    rw [uIoo_of_le (h.trans hy.2).le]
    exact .inr ⟨h,hy.2⟩
  rw [uIoo_comm,uIoo_of_le hl] at hy
  rcases le_or_gt a y with h|h
  · exact .inl (abs_le.mpr ⟨by linarith only [h,h₁,h₂],by linarith only [hy.2,h₂]⟩)
  rw [uIoo_comm,uIoo_of_le (hy.1.trans h).le]
  exact .inr ⟨hy.1,h⟩

variable {q φ W d B s m}

theorem SafeMasses.join {N x a b t : ℝ} {p : Record.Point N q.L} {l : ℕ}
    (h : q.SafeMasses φ W d B s m J A p l (uIoo a b))
    (h' : q.SafeMasses φ W d B s m J A p l {y | |y-a| ≤ t}) (hx : |x-a| ≤ t) :
    q.SafeMasses φ W d B s m J A p l (uIoo x b) := by
  constructor
  · intro y hy
    exact (interval_join hx hy).elim (h'.1 y) (h.1 y)
  intro y hy
  exact (interval_join hx hy).elim (h'.2 y) (h.2 y)

end Critical.Trajectory.Chart
