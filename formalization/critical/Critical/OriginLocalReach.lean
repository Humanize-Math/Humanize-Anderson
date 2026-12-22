import Critical.ResidualAction

/-! Exact interior influence of the insertions, as an equality
of actions on all supported square-integrable inputs. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open Alarm Alarm.OffBall.Collar
namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable {x : UnitTorus} {R : ℝ} {u v : Tape j}

private theorem interior_paint (hn' : 1 ≤ n) (k : ℕ)
    (h : AgreeOn ((m.startAt i r B c d a hn j k).A u) ((m.startAt i r B c d a hn j k).A v)
      x (R + m.reach n (Real.sqrt (r.t (k+1)))))
    {z : UnitTorus} (hz : z ∈ testing (R + Real.sqrt (r.t (k+1))) x)
    (hu : ∀ l, (u l z).re = (v l z).re) :
    let p := (m.replay r a j n).paint r hn (base i B c d j)
    p.m k u z = p.m k v z := by
  intro p
  unfold p
  rw [Rule.equation]
  apply Choice.mask_local (m.test r a n k (m.startAt i r B c d a hn j k)) m.d _
    (jitter r j n k)
  · simp only [jitter,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hu]
  · intro y hy
    change dist z x ≤ R + Real.sqrt (r.t (k+1)) at hz
    exact m.choice_local r a hn' k _ h y
      (by linarith only [dist_triangle y z x,hz,hy,dist_comm y z])



theorem interior_action (hn' : 1 ≤ n) (k : ℕ)
    (h : matchOn j u v x (R + m.cost r n k)) (f : UnitTorusL2) (hf : Inside f x R) :
    (m.startAt i r B c d a hn j k).V u f = (m.startAt i r B c d a hn j k).V v f := by
  induction k generalizing R f with
  | zero =>
    rw [cost,Finset.range_zero,Finset.sum_empty,add_zero] at h
    let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
      ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
    have he : torusMultiplication (V u) f = torusMultiplication (V v) f := by
      apply Lp.ext
      filter_upwards [hf,torusMultiplication_coe (V u) f,torusMultiplication_coe (V v) f]
        with z hz hu hv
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
    let T := m.startAt i r B c d a hn j k
    have hh : AgreeOn (T.A u) (T.A v) x (R + m.reach n w) := by
      intro g hg
      have he : T.V u g = T.V v g := ih h _ hg
      have he' : T.A u g = T.A v g := congrArg (fun y => T.ref.D g + y) he
      rw [Screen.form,Screen.form,he']
    have hp (z) (hz : z ∈ testing (R+w) x) :
        (m.panel i r B c d a hn j k).m u z = (m.panel i r B c d a hn j k).m v z := by
      apply m.interior_paint i r B c d a hn j hn' k hh hz
      intro l
      have hc : 0 ≤ m.cost r n k := Finset.sum_nonneg fun l _ =>
        (Real.sqrt_nonneg _).trans (m.reach_large hn' (Real.sqrt_pos.mpr (r.pos (l+1))))
      exact h l z (Metric.closedBall_subset_closedBall
        ((add_le_add_left (m.reach_large hn' hw) R).trans (le_add_of_nonneg_right hc)) hz)
    let L := m.staged i r B c d a hn j k
    let U (z) := L.U (fun _ => true) z f
    have he : U u = U v := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      have hu : ‖U u-U v‖ ≤ s.M/r.t (k+1)*((0:ℝ)*‖f‖) :=
        local_update (m:=m) (i:=i) (d:=d) (a:=a) (hn:=hn) (r:=r)
          (B:=B) (c:=c) (u:=u) (v:=v) k hf le_rfl (fun z hz => by
            rw [hp z hz,sub_self,abs_zero])
      simpa only [zero_mul,mul_zero] using hu
    exact congrArg₂ (· + ·) (ih h f (hf.mono (le_add_of_nonneg_right
      (hw.le.trans (m.reach_large hn' hw))))) he

end Method
end Critical.Shield
