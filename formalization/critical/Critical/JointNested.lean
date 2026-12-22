import Critical.JointMixed

/-! If separated levels all meet the same point after enlargement,
one small ball at the last previous radius contains the entire input
of their intersection. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {β N τ C κ : ℝ} {s : Setup β}

private theorem geometric (r : Mesh s N τ) {l h : ℕ} (ht : l+h+1 < r.k) :
    (1+s.g)^h * r.t (l+1) = r.t (l+h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',mul_assoc,ih (by omega)]
    exact r.full _ ht

theorem shrink (s : Setup β) (C : ℝ) (hκ : 0 < κ) :
    ∃ h : ℕ, ∀ {N τ : ℝ} (r : Mesh s N τ) (l j : ℕ), l+h < j → j < r.k →
      C*Real.sqrt (r.t (l+1)) ≤ κ*Real.sqrt (r.t (j+1)) := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt ((C/κ)^2)
    (show 1 < 1+s.g by linarith only [s.ratio])
  refine ⟨h,?_⟩
  intro N τ r l j hl hj
  rw [← div_le_iff₀' hκ,mul_div_right_comm]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (r.pos _).le]
  refine (mul_le_mul_of_nonneg_right hh.le (r.pos _).le).trans ?_
  rw [geometric r (by omega)]
  exact r.increasing (by omega) hj

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B c R γ H : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem near_alerts (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (x : ℕ → UnitTorus)
    {j : ℕ} (hj : j < b.k) (p : Fin (b.tiles j).n)
    (hs : m.SmallInput W φ i b hn hG c κ γ H)
    (hv : m.alerts W φ i b hn hG c R x j ⊆ m.loose W φ i b B c
      (matrixKinetic G hG) (matrixHeat G hG) hn j ((b.tiles j).center p))
    {t : Finset ℕ} (ht : t.Nonempty) (ht' : ∀ l ∈ t, l < j)
    (hf : ∀ l ∈ t, (2*R+m.spreadAt φ L B R + m.separation φ L B)*
      Real.sqrt (b.t (l+1)) ≤ κ*Real.sqrt (b.t (j+1)))
    (hg : Cloud.together x (fun l => m.spreadAt φ L B R * Real.sqrt (b.t (l+1))) t) :
    let E := m.alerts W φ i b hn hG c R x
    (supply P).real (E j ∩ Cloud.simultaneous E t) ≤
      Real.exp (-γ*i.length)*(supply P).real (Cloud.simultaneous E t) +
        Real.exp (-H*i.length) := by
  intro E
  obtain ⟨y,hy⟩ := hg
  let l := t.max' ht
  have hl' : l ∈ t := t.max'_mem ht
  have hlj := ht' l hl'
  let w := Real.sqrt (b.t (l+1))
  let D := m.spreadAt φ L B R
  let U := (2*R+D)*w
  have hw : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  have hd : 0 < D := m.spreadAt_pos φ hr
  have hu : 0 < U := by unfold U; positivity
  have hp : U + m.padding φ i b l ≤ κ*Real.sqrt (b.t (j+1)) := by
    have he := m.separation_bound φ i b hl hb le_rfl _ (hlj.trans hj)
    have hsep := mul_pos (m.separation_pos φ L B) hw
    have he' := hf _ hl'
    unfold U D w
    unfold w at hsep
    linarith only [he,he',hsep,m.cellRadius_pos b zero_lt_one l]
  let ambient : MeasurableSpace (Space Ω) := inferInstance
  obtain ⟨D',hd',hsees,hq⟩ := hs j hj p l hlj y U hu hp
  letI : MeasurableSpace (Space Ω) := ambient
  have hm : MeasurableSet (E j) := m.major_measurable W φ i b B c _ _ _ _ _ _
  refine Cloud.conditional hd' ?_ hm (Real.exp_pos _).le (hq _ hm hv)
  have he : m.localized W φ i b l (testing U y) (Cloud.simultaneous E t) := by
    refine m.localized_inter W φ i b fun k hk => ?_
    have hkl : k ≤ l := t.le_max' k hk
    have hpos := Real.sqrt_pos.mpr (b.pos (k+1))
    refine m.localized_major W φ i b B c _ _ _ hkl (mul_pos hr hpos) ?_
    intro z hz
    refine Metric.mem_closedBall.mpr ((dist_triangle z (x k) y).trans
      ((add_le_add (Metric.mem_closedBall.mp hz) (hy k hk)).trans ?_))
    change 2*(R*Real.sqrt (b.t (k+1))) + D*Real.sqrt (b.t (k+1)) ≤ U
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (b.increasing (Nat.succ_le_succ hkl)
      (hlj.trans hj))) (by positivity)
  obtain ⟨S,hS,hS',hlocal⟩ := he
  rw [hS']
  refine hsees S hS fun u v huv => hlocal u v fun k z hz => ?_
  exact congrArg (fun f : RegionalNoiseSample (testing U y) => f ⟨z,hz⟩) (congrFun huv k)

end Critical.Shield.Method

