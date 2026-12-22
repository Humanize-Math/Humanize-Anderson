import Critical.JointOffSnapshots
import PaperAlignment.FormLastTape

/-! Local comparison of the full retained forms between decisions.
The amplitudes are compared on the common inner half of the ball
and summed with their actual screening-time coefficients. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance postGroupFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}

theorem LocalAmounts.post_form (h : LocalAmounts m i r B c d a hn j M γ)
    (hj : j < r.k) (hM : 0 < M) (hx : matchOn j u v x R) (hr : 4*radius r j ≤ R) :
    let Q := m.startAt i r B c d a hn j (j+1)
    FormError (Q.A u) (Q.A v) (r.t (j+1))
      (∑ k ∈ Finset.range (j+1), s.M * (r.t (j+1)/r.t (k+1)) *
        (M*Cascade.weight γ (R/2/Real.sqrt (r.t (k+1))))) (testing (R/4) x) := by
  intro Q
  have hw := radius_pos r j
  have hp : 0 < R := by linarith
  have hb := hx.shrink (y := x) (ρ := R/4) (by rw [dist_self]; linarith)
  apply (m.replay r a j n).sum_error r hn (base i B c d j) (j+1) (r.pos (j+1))
    (hb.base i B c d) (fun l => M*Cascade.weight γ (R/2/Real.sqrt (r.t (l+1))))
    (fun _ _ => (mul_pos hM (Cascade.weight_pos _ _)).le)
  intro k hk z hz
  have he : radius r k ≤ radius r j :=
    Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ (Nat.le_of_lt_succ hk)) hj)
  change dist z x ≤ R/4+radius r k at hz
  have hu := h k (Nat.le_of_lt_succ hk) (by positivity : 0 ≤ R/2) (hx.shrink (y := z) (by linarith only [hz,hr,he]))
  rw [Cascade.weight,neg_mul]
  exact hu


theorem LocalAmounts.post_local (h : LocalAmounts m i r B c d a hn j M γ)
    (hj : j < r.k) (hM : 0 < M) (hγ : 0 < γ) (hx : matchOn j u v x R)
    (hw : 0 < w) (hl : r.t (j+1) ≤ w^2) (hu : w^2 ≤ (1+10*s.δ/2)*r.t (j+1))
    (hr : 4*radius r j ≤ R)
    (ht : Cascade.debt r M γ (R/2) j ≤ Cascade.cost s M 1*Real.exp (-(γ/4*(R/w)))) :
    let Q := m.startAt i r B c d a hn j (j+1)
    FormError (Q.A u) (Q.A v) (w^2)
      (2*(Cascade.cost s M 1 + s.M*M)*Real.exp (-(γ/4*(R/w)))) (testing (R/4) x) := by
  intro Q f hf
  have hp := r.pos (j+1)
  have he := h.post_form hj hM hx hr f hf
  rw [Finset.sum_range_succ,div_self hp.ne',mul_one] at he
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (by linarith only [s.small] : 1+10*s.δ/2 ≤ 2) hp.le)
  have hb : 0 < R := by linarith only [hr,radius_pos r j]
  have hw' : Real.sqrt (r.t (j+1)) ≤ w := Real.sqrt_le_iff.mpr ⟨hw.le,hl⟩
  have hv : Cascade.weight γ (R/2/Real.sqrt (r.t (j+1))) ≤ Real.exp (-(γ/4*(R/w))) := by
    apply Real.exp_le_exp.mpr
    have hz := div_le_div_of_nonneg_left (half_pos hb).le (Real.sqrt_pos.mpr hp) hw'
    rw [show R/2/w = R/w/2 by ring] at hz
    linarith only [mul_le_mul_of_nonneg_left hz hγ.le,show 0 ≤ γ*(R/w) by positivity]
  refine (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_assoc (2:ℝ) (_+_) (Real.exp _),mul_assoc (2:ℝ) (_*Real.exp _) (Screen.mass f)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Screen.mass_nn _)
  rw [add_mul,mul_assoc s.M]
  exact add_le_add ht (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv hM.le) s.nonneg)

end Critical.Shield.Alarm.OffBall.Collar
