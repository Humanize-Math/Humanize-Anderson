import Critical.JointOffPhysical

/-! Local comparison of the full retained forms between decisions.
The amplitudes are compared on the common inner half of the ball
and summed with their actual screening-time coefficients. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 820000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}

theorem LocalAmounts.form (h : LocalAmounts m i r B c d a hn j M γ)
    (hj : j < r.k) (hM : 0 < M) (hx : matchOn j u v x R) (hr : 4*radius r j ≤ R) :
    let Q := m.startAt i r B c d a hn j j
    FormError (Q.A u) (Q.A v) (r.t (j+1))
      (Cascade.debt r M γ (R/2) j) (testing (R/4) x) := by
  intro Q
  have hw := radius_pos r j
  have hp : 0 < R := by linarith
  have hb := hx.shrink (y := x) (ρ := R/4) (by rw [dist_self]; linarith)
  apply (m.replay r a j n).sum_error r hn (base i B c d j) j (r.pos (j+1))
    (hb.base i B c d) (fun l => M*Cascade.weight γ (R/2/Real.sqrt (r.t (l+1))))
    (fun _ _ => (mul_pos hM (Cascade.weight_pos _ _)).le)
  intro k hk z hz
  have he : radius r k ≤ radius r j :=
    Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hk.le) hj)
  change dist z x ≤ R/4+radius r k at hz
  have hu := h k hk.le (by positivity : 0 ≤ R/2) (hx.shrink (y := z) (by linarith only [hz,hr,he]))
  rw [Cascade.weight,neg_mul]
  exact hu

theorem form_budget (s : Seed.Setup β) (hM : 0 < M) (hγ : 0 < γ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {N τ : ℝ} (r : Seed.Mesh s N τ) {j : ℕ}, j < r.k →
      ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → D*w ≤ R →
      4*radius r j ≤ R ∧
        Cascade.debt r M γ (R/2) j ≤ Cascade.cost s M 1*Real.exp (-(γ/4*(R/w))) := by
  obtain ⟨A,hA,h⟩ := Cascade.budget s hM hγ zero_lt_one
    (by simpa only [one_mul] using ratio_large s : 1 < 1*Real.sqrt (1+s.g))
  refine ⟨8*A,by linarith only [hA],?_⟩
  intro N τ r j hj w R hw ht hr
  have hh : radius r j ≤ 2*w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (r.drift _ hj).2.trans ?_
    have h' := mul_le_mul_of_nonneg_right s.small (r.pos j).le
    linarith only [h',ht,r.pos j]
  have hw' := radius_pos r j
  have ha := zero_lt_one.trans_le hA
  have hp : 0 < R := (by positivity : 0 < 8*A*w).trans_le hr
  have h₀ : A ≤ R/2/radius r j := (le_div_iff₀ hw').mpr
    (by linarith only [mul_le_mul_of_nonneg_left hh ha.le,hr,hp])
  refine ⟨by linarith only [hr,hh,mul_le_mul_of_nonneg_right hA hw.le],?_⟩
  have hv := Cascade.all_steps r hM hγ zero_lt_one zero_lt_one le_rfl h
    (half_pos hp) j hj h₀
  rw [one_mul,mul_one] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ (Cascade.cost_pos s hM zero_lt_one).le)
  have he := div_le_div_of_nonneg_left (half_pos hp).le hw' hh
  rw [show R/2/(2*w) = R/w/4 by ring] at he
  apply Real.exp_le_exp.mpr
  change -γ*(R/2/radius r j) ≤ _
  linarith only [mul_le_mul_of_nonneg_left he hγ.le]

theorem local_forms (h : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d → ∀ j < r.k,
      ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → w^2 ≤ r.t (j+1) → D*w ≤ R →
      ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
      let Q := m.startAt i r B c d (matrixHeat G hG) hn j j
      FormError (Q.A u) (Q.A v) (w^2) (C*Real.exp (-(γ*(R/w)))) (testing (R/4) x) := by
  obtain ⟨M,γ,hM,hγ,ht⟩ := physical_decisions m h
  obtain ⟨D,hD,hb⟩ := form_budget s hM hγ
  refine ⟨D,Cascade.cost s M 1,γ/4,hD,Cascade.cost_pos s hM zero_lt_one,by positivity,?_⟩
  filter_upwards [ht] with N hN
  intro L B c i r d G hG hn hi hl hB hc hg hp j hj w R hw ht hu hr u v x hx Q f hf
  obtain ⟨h₁,h₂⟩ := hb r hj hw ht hr
  have hform := (hN i r d hG hn hi hl hB hc hg hp j hj).form hj hM hx h₁ f hf
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    (hform.trans (mul_le_mul_of_nonneg_right h₂ (Screen.mass_nn _)))

end Critical.Shield.Alarm.OffBall.Collar

