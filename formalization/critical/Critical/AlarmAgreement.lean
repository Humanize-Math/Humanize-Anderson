import Critical.AlarmFinite

/-! On tape agreement the potential acts identically on every vector
supported in the smaller ball. The induction simultaneously supplies
the form equality needed to compute the next mask. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes Seed Method

variable (i : Cutoff) {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {x : UnitTorus} {R : ℝ} {u v : Tape j}

theorem agreement (hn' : 1 ≤ n) (k : ℕ)
    (h : ∀ l, ∀ z ∈ testing (R + m.cost r n k) x, (u l z).re = (v l z).re) :
    ∀ f : UnitTorusL2, Inside f x R →
      (m.startAt i r B c d a hn j k).V u f = (m.startAt i r B c d a hn j k).V v f := by
  induction k generalizing R with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,add_zero] at h
    intro f hf
    let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
      ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
    have he : torusMultiplication (V u) f = torusMultiplication (V v) f := by
      apply Lp.ext
      filter_upwards [hf,torusMultiplication_coe (V u) f,
        torusMultiplication_coe (V v) f] with z hz hu hv
      rw [hu,hv]
      by_cases h₀ : z ∈ testing R x
      · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,h 0 z h₀]
      · rw [hz h₀,mul_zero,mul_zero]
    exact congrArg Neg.neg he
  | succ k ih =>
    let w := Real.sqrt (r.t (k+1))
    have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
    have hr : R + m.cost r n (k+1) = R + m.reach n w + m.cost r n k := by
      rw [m.cost_step]; unfold w; ring
    rw [hr] at h
    have hh := ih h
    have ha : AgreeOn ((m.startAt i r B c d a hn j k).A u)
        ((m.startAt i r B c d a hn j k).A v) x (R + m.reach n w) := by
      intro g hg
      rw [Screen.form,Screen.form,Sample.apply,Sample.apply,hh g hg]
    let l := m.staged i r B c d a hn j k
    let p := m.panel i r B c d a hn j k
    have heq : ∀ z ∈ testing (R+w) x, p.m u z = p.m v z := by
      intro z hz
      have hc : 0 ≤ m.cost r n k := Finset.sum_nonneg fun l _ =>
        (Real.sqrt_nonneg _).trans (m.reach_large hn' (Real.sqrt_pos.mpr (r.pos (l+1))))
      have hu (b) := h b z (Metric.closedBall_subset_closedBall
        ((add_le_add_left (m.reach_large hn' hw) R).trans (le_add_of_nonneg_right hc)) hz)
      change ((m.replay r a j n).paint r hn (base i B c d j)).m k u z =
        ((m.replay r a j n).paint r hn (base i B c d j)).m k v z
      rw [Rule.equation]
      apply Choice.mask_local (m.test r a n k (m.startAt i r B c d a hn j k)) m.d _
        (jitter r j n k)
      · simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hu]
      · intro y hy
        change dist z x ≤ R + Real.sqrt (r.t (k+1)) at hz
        exact m.choice_local r a hn' k _ ha y
          (by linarith only [dist_triangle y z x,hz,hy,dist_comm y z])
    intro f hf
    have ht : Screen.Truncated (l.full u) n :=
      ⟨rfl,_,l.measurable,l.range,χ_inner (r.pos _),χ_outer (r.pos _),rfl⟩
    have hs : MeasurableSet (testing R x) := measurableSet_closedBall
    have he : MeasurableSet (testing (R+w) x) := measurableSet_closedBall
    have hg : Inside (l.Φ f) x (R+w) := (ht.spread hs he (by
      intro z hz y hy
      have hz' : R+w < dist z x := lt_of_not_ge hz
      have hy' : dist y x ≤ R := hy
      change w/10 ≤ dist z y
      linarith only [dist_triangle z y x,hz',hy',hw])).vanish f hf
    let X : Cells.Mask (r.tiles k).n := fun _ => true
    have he' : p.K X u (l.Φ f) = p.K X v (l.Φ f) := by
      apply Lp.ext
      filter_upwards [hg,p.apply_ae X u (l.Φ f),p.apply_ae X v (l.Φ f)] with z hz hu hv
      rw [hu,hv]
      by_cases h₀ : z ∈ testing (R+w) x
      · rw [heq z h₀]
      · simp [hz h₀]
    exact congrArg₂ (· + ·) (hh f (hf.mono (le_add_of_nonneg_right
      (hw.le.trans (m.reach_large hn' hw)))))
      (congrArg (fun y : UnitTorusL2 => ((l.M/l.t:ℝ):ℂ) • l.Φ.adjoint y) he')

end Critical.Shield.Alarm
