import Critical.AlarmTiltPinMotion

/-! A collapsed segment is possible only inside an exponentially
narrow window about the unshifted parameter. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltSmallInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  (u : ℝ)



open Dyadic
variable {q φ W B s m u d mesh align}
    {scope : Alarm.Course (Space Ω) m → Prop} {R C σ : ℝ} {box : MassBox φ}

private theorem pin_price (C : ℝ) (hσ : 0 < σ) :
    ∀ᶠ k in atTop, 2 * (4*Real.exp (-(2*σ)*scale k)) + 4*expo C σ k ≤
      Real.exp (-(σ/2)*scale k) := by
  have he := (scale_exp_tendsto (half_pos hσ)).const_mul (8+8*C)
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with k hk
  have hv := scale_pos k
  have hs : Real.exp (-(2*σ)*scale k) ≤ Real.exp (-σ*scale k) :=
    Real.exp_le_exp.mpr (by nlinarith only [hσ,hv])
  have hw := mul_le_mul_of_nonneg_right hk (Real.exp_pos (-(σ/2)*scale k)).le
  rw [mul_assoc, ← Real.exp_add,show -(σ/2)*scale k + -(σ/2)*scale k = -σ*scale k by ring,
    one_mul] at hw
  unfold expo
  linarith only [hs,hw]

theorem return_small (h : Control (q.model φ W) φ W u) (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      ∀ k ∈ Finset.Ico j i.last, |q.measuredShift i b k| ≤ 4*Real.exp (-(2*q.massRate)*scale k) →
        |b| ≤ Real.exp (-(q.massRate/2)*scale k) := by
  let z := q.model φ W
  obtain ⟨C,hC,hstep⟩ := h.localStep R hR
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((Paths.mass_pair hC h.power h.massRate).and
    (((poly_lim C h.power).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 4))).and
      (pin_price C h.massRate)))
  filter_upwards [hstep,Paths.continue_bounded hC h.power h.massRate hR.le,
    eventually_ge_atTop J] with j hj hcont hmin
  filter_upwards [hj,h.strips] with i hi hs b hb k hk
  obtain ⟨hjk,hk⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hstart,hadj⟩ := hi ((z.plan i).safe hs) b hb
  have hv : V z i b (z.last i) = b := if_neg (lt_irrefl _)
  have hh := hcont (z.last i) (hjk.trans hk.le) (V z i b) (Alive z i b) hstart
    (by rw [hv]; exact hb) (fun l hjl hlk hl hb => ⟨(hadj l hjl hlk hl hb).1,
      (hadj l hjl hlk hl hb).2.1.bound⟩)

  intro hm
  obtain ⟨hp,hq,he⟩ := hJ k (hmin.trans hjk)
  have he' := (hp (z.last i) hk.le (V z i b) (fun l h₁ h₂ =>
    have hu := hh (l+1) (Nat.le_succ_of_le (hjk.trans h₁)) h₂
    (hadj l (hjk.trans h₁) h₂ hu.1 hu.2.1).2.1.bound)).2
  rw [hv] at he'
  have hu : 1 + 4*poly C z.η k ≤ 2 := by linarith only [hq]
  refine he'.trans (le_trans (add_le_add (le_trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) ?_) le_rfl) he)
  rw [← q.V_measured φ W i b k] at hm
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

private theorem held_pin (hC : 1 ≤ C) (hσ : 0 < σ) :
    ∀ᶠ k in atTop, ∀ f y z : ℝ,
      Secant.Held f (-y / (d.s.β*scale (k+1))^(1/4:ℝ)) C (scale k) (2*σ) →
      Secant.Held f (-z / (d.s.β*scale (k+1))^(1/4:ℝ)) C (scale k) (2*σ) →
      |z-y| ≤ 4*Real.exp (-(2*σ)*scale (k+1)) := by
  filter_upwards [Secant.held_mass_scale d.positive hσ,Secant.held_eventually (F := ℝ) hC hσ]
    with k hs hh
  intro f y z hy hz
  have ha := (hh _ _ (hs _ le_rfl f y C (zero_le_one.trans hC) hy)).held
  have hb := (hh _ _ (hs _ le_rfl f z C (zero_le_one.trans hC) hz)).held
  rw [Real.norm_eq_abs,abs_sub_comm] at ha
  rw [Real.norm_eq_abs] at hb
  rw [scale_succ,show -(2*σ)*(scale k*2) = -(4*σ)*scale k by ring]
  exact (abs_sub_le _ _ _).trans ((add_le_add hb ha).trans_eq (by ring))

theorem OffSteps.pinned (h : q.OffSteps φ W d B s m mesh align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let z := q.point k (q.record i x k)
      q.trackMass align i x k = z.c → |b| ≤ Real.exp (-(q.massRate/2)*scale k) := by
  obtain ⟨C,a,f,hC,steps⟩ := h
  obtain ⟨j,h₁,h₂⟩ := (steps.and (safe_travel hctrl hR)).exists
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (held_pin (d := d) (C := C)
    (by linarith only [hC]) hctrl.massRate)
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop J,return_small hctrl hR]
    with t ht ht' hret
  filter_upwards [h₁,h₂,hist,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R,hret]
    with i hi hu hs hf hc hret
  intro b hb k hk
  have hh := hret b hb k hk
  obtain ⟨htk,hk⟩ := Finset.mem_Ico.mp hk
  cases k with
  | zero => omega
  | succ k =>
    intro x z hn
    obtain ⟨hv,hw⟩ := hu b hb (k+1) (Finset.mem_Ico.mpr ⟨by omega,hk⟩)
    have hready := hs.some.ready hf
    have hl := (hi hready b hb (hc _ hs.some hready.1 b hb)).2 k
      (by omega) (by omega) hv hw
    have hy := hl.2.1.2.2.1.2.1
    have hz := hl.2.1.2.2.1.2.2
    let F := q.physicalMean φ W d B s m mesh (k+1) z.i z.G
    change Secant.Held (F (q.trackMass align i x (k+1))) _ _ _ _ at hy
    rw [hn] at hy
    apply hh
    rw [measuredShift,if_pos hk]
    exact hJ k (by omega) (F z.c) _ _ hy hz

end Critical.Trajectory.Chart
