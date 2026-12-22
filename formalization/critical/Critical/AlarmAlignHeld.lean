import Critical.AlarmTiltSmall

/-! The two physical means at a common dyadic length differ by a bounded amount. This uses the terminal pin at each endpoint only. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmAlignHeldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem raw_pair {δ f g y z : ℝ} (hd : 1 ≤ δ)
    (hf : |-z/δ-f| ≤ 1+1) (hg : |-y/δ-g| ≤ 1+1) (h : |z-y| ≤ 2*R+1) :
    |f-g| ≤ 2*R+5 := by
  have he : |-z/δ - -y/δ| ≤ 2*R+1 := by
    rw [← sub_div,show -z - -y = -(z-y) by ring,abs_div,abs_neg,
      abs_of_pos (zero_lt_one.trans_le hd)]
    exact (div_le_self (abs_nonneg _) hd).trans h
  rw [abs_sub_comm] at hf
  exact (abs_sub_le f (-z/δ) g).trans ((add_le_add hf
    ((abs_sub_le _ (-y/δ) _).trans (add_le_add he hg))).trans_eq (by ring))

theorem OffSteps.raw_pair (h : q.OffSteps φ W d B s m mesh align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := (q.plan i).base+i.width*b
      let p := q.point k (q.record i x k)
      let y := q.point k (q.record i (q.plan i).base k)
      let F := q.physicalMean φ W d B s m mesh k
      |F p.i p.G p.c - F y.i y.G y.c| ≤ 2*R+5 := by
  obtain ⟨C,a,f,hC,steps⟩ := h
  obtain ⟨j,h₁,h₂⟩ := (steps.and (safe_travel hctrl hR)).exists
  have hc : 1 ≤ C := by linarith only [hC]
  have hv := hctrl.massRate
  have hb := s.beta
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (Secant.held_eventually (F := ℝ) hc (mul_pos (by norm_num : (0:ℝ) < 2) hv))
  filter_upwards [eventually_gt_atTop j,eventually_gt_atTop J,
    scale_tendsto.eventually (eventually_ge_atTop (1/d.s.β))] with t ht ht' ht''
  filter_upwards [h₁,h₂,hist,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R]
    with i hi hu hs hf hc
  intro b hbr k hk
  obtain ⟨htk,hk⟩ := Finset.mem_Ico.mp hk
  cases k with
  | zero => omega
  | succ k =>
    have hp := scale_pos k
    have hr : Real.exp (-(4*(2*q.massRate))*scale k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hp.le)
    have hδ : 1 ≤ (d.s.β*scale (k+1))^(1/4:ℝ) :=
      Real.one_le_rpow (by
        rw [mul_comm]
        exact (div_le_iff₀ hb).mp (ht''.trans (scale_mono htk))) (by norm_num)
    have hready := hs.some.ready hf
    have hs' (z : ℝ) (hz : |z| ≤ R) :
        let v := (q.plan i).base+i.width*z
        let p := q.point (k+1) (q.record i v (k+1))
        let F := q.physicalMean φ W d B s m mesh (k+1)
        |-q.stored i v (k+1)/(d.s.β*scale (k+1))^(1/4:ℝ)-F p.i p.G p.c| ≤ 1+1 := by
      obtain ⟨hv,hw⟩ := hu z hz (k+1) (Finset.mem_Ico.mpr ⟨by omega,hk⟩)
      have hl := (hi hready z hz (hc _ hs.some hready.1 z hz)).2 k
        (by omega) (by omega) hv hw
      have hh := (hJ k (by omega) _ _ hl.2.1.2.2.1.2.2).held
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (add_le_add hr hr)
    have hz := hs' 0 (by rw [abs_zero]; exact hR.le)
    simp only [mul_zero,add_zero] at hz
    have hw := (hu b hbr (k+1) (Finset.mem_Ico.mpr ⟨by omega,hk⟩)).2
    rw [measuredShift,if_pos hk] at hw
    exact Chart.raw_pair hδ (hs' b hbr) hz hw

end Critical.Trajectory.Chart

