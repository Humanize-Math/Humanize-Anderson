import Critical.ResidualMask

/-! Local potential error in operator norm on inputs supported
inside the agreement region. All earlier layers are retained. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance rsOperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator


theorem LocalAmounts.action (h : LocalAmounts m i r B c d a hn j M γ)
    (hj : j < r.k) (hM : 0 < M) (hx : matchOn j u v x R) (hr : 4*radius r j ≤ R)
    (f : H) (hf : Inside f x (R/4)) :
    let Q := m.startAt i r B c d a hn j j
    r.t (j+1)*‖Q.V u f-Q.V v f‖ ≤ Cascade.debt r M γ (R/2) j * ‖f‖ := by
  intro Q
  let T (k) := m.startAt i r B c d a hn j k
  let e (k) := M*Cascade.weight γ (R/2/Real.sqrt (r.t (k+1)))
  have hw := radius_pos r j
  have hp : 0 < R := by linarith only [hw,hr]
  have hb : (T 0).V u f = (T 0).V v f := by
    let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
      ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
    have he : torusMultiplication (V u) f = torusMultiplication (V v) f := by
      apply Lp.ext
      filter_upwards [hf,torusMultiplication_coe (V u) f,torusMultiplication_coe (V v) f]
        with z hz hu hv
      rw [hu,hv]
      by_cases h₀ : z ∈ testing (R/4) x
      · have hh := hx 0 z (Metric.closedBall_subset_closedBall
          (by linarith only [hp] : R/4 ≤ R) h₀)
        simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,hh]
      · rw [hz h₀,mul_zero,mul_zero]
    exact congrArg Neg.neg he
  have hl (k : ℕ) (hk : k < j) :
      let l := m.staged i r B c d a hn j k
      ‖l.U (fun _ => true) u f-l.U (fun _ => true) v f‖ ≤ s.M/r.t (k+1)*(e k*‖f‖) := by
    apply local_update k hf (mul_pos hM (Cascade.weight_pos _ _)).le
    intro z hz
    have he : radius r k ≤ radius r j :=
      Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hk.le) hj)
    change dist z x ≤ R/4+radius r k at hz
    have hu := h k hk.le (by positivity : 0 ≤ R/2)
      (hx.shrink (y := z) (by linarith only [hz,hr,he]))
    rw [Cascade.weight,neg_mul]
    exact hu
  have hh (k : ℕ) (hk : k ≤ j) :
      r.t (j+1)*‖(T k).V u f-(T k).V v f‖ ≤
        (∑ l ∈ Finset.range k, s.M*(r.t (j+1)/r.t (l+1))*e l) * ‖f‖ := by
    induction k with
    | zero => rw [hb,sub_self,norm_zero,mul_zero,Finset.range_zero,Finset.sum_empty,zero_mul]
    | succ k ih =>
      let l := m.staged i r B c d a hn j k
      let F (z) := l.U (fun _ => true) z f
      have he (z) : (T (k+1)).V z f = (T k).V z f + F z := rfl
      rw [he,he,add_sub_add_comm,Finset.sum_range_succ,add_mul]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (r.pos _).le).trans ?_
      rw [mul_add]
      exact add_le_add (ih (Nat.le_of_succ_le hk))
        ((mul_le_mul_of_nonneg_left (hl k hk) (r.pos (j+1)).le).trans_eq (by ring))
  exact hh j le_rfl

end Critical.Shield.Alarm.OffBall.Collar
