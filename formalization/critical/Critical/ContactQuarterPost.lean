import Critical.JointOffForm

/-! Local form bounds including the last completed update. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}

theorem LocalAmounts.post (h : LocalAmounts m i r B c d a hn j M γ)
    (hj : j < r.k) (hM : 0 < M) (hx : matchOn j u v x R) (hr : 4*radius r j ≤ R) :
    let Q := m.startAt i r B c d a hn j (j+1)
    FormError (Q.A u) (Q.A v) (r.t (j+1))
      (Cascade.debt r M γ (R/2) j + s.M*(r.t (j+1)/r.t (j+1))*
        (M*Real.exp (-(γ*(R/2/radius r j))))) (testing (R/4) x) := by
  intro Q
  have hw := radius_pos r j
  have hp : 0 < R := by linarith
  apply (m.replay r a j n).update_error r hn (base i B c d j) j (r.pos (j+1))
    (by positivity) (h.form hj hM hx hr)
  intro z hz
  change dist z x ≤ R/4+radius r j at hz
  exact h j le_rfl (half_pos hp).le (hx.shrink (y := z) (by linarith only [hz,hr]))

theorem post_forms (h : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d → ∀ j < r.k,
      ∀ {w R : ℝ}, 0 < w → r.t (j+1) ≤ w^2 → w^2 ≤ 2*r.t (j+1) → D*w ≤ R →
      ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
      let Q := m.startAt i r B c d (matrixHeat G hG) hn j (j+1)
      FormError (Q.A u) (Q.A v) (w^2) (C*Real.exp (-(γ*(R/w)))) (testing (R/4) x) := by
  obtain ⟨M,γ,hM,hγ,ht⟩ := physical_decisions m h
  obtain ⟨D,hD,hb⟩ := form_budget s hM hγ
  have hh := s.nonneg
  have hc' := Cascade.cost_pos s hM zero_lt_one
  refine ⟨D,2*(Cascade.cost s M 1+s.M*M),γ/4,hD,by positivity,by positivity,?_⟩
  filter_upwards [ht] with N hN
  intro L B c i r d G hG hn hi hl hB hc hg hp j hj w R hw ht hu hr u v x hx Q f hf
  obtain ⟨h₁,h₂⟩ := hb r hj hw ((r.step j hj).1.trans ht) hr
  have hform := (hN i r d hG hn hi hl hB hc hg hp j hj).post hj hM hx h₁ f hf
  have h₃ : Real.exp (-(γ*(R/2/radius r j))) ≤ Real.exp (-(γ/4*(R/w))) := by
    have hr' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hw).trans_le hr
    have hk : radius r j ≤ w := Real.sqrt_le_iff.mpr ⟨hw.le,ht⟩
    have hv := div_le_div_of_nonneg_left (half_pos hr').le (radius_pos r j) hk
    have hv' : R/w/4 ≤ R/2/w :=
      le_trans (by linarith only [div_pos hr' hw] : R/w/4 ≤ R/w/2) (le_of_eq (by ring))
    exact Real.exp_le_exp.mpr (neg_le_neg ((le_of_eq (show γ/4*(R/w) = γ*(R/w/4)
      by ring)).trans (mul_le_mul_of_nonneg_left (hv'.trans hv) hγ.le)))
  rw [div_self (r.pos _).ne',mul_one] at hform
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc (2:ℝ) (Cascade.cost s M 1+s.M*M), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hform.trans (mul_le_mul_of_nonneg_right ?_
    (Screen.mass_nn _))) (by norm_num)
  rw [add_mul,mul_assoc s.M]
  exact add_le_add h₂ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hM.le) hh)

end Critical.Shield.Alarm.OffBall.Collar
