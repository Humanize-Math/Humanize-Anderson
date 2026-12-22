import Critical.AlarmTiltTravel

/-! The exceptional case is a collapsed interval. For every other
record the interior comparison yields a point as close as desired
without assuming continuity of the choice of records in the mass. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltPinsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)



structure PinRecords (align : ℕ → Record.Box → Record.Box → ℝ) (u R A : ℝ) : Prop where
  recorded : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k → q.trackMass align i x k = p.c →
        Method.Half.One W φ m A (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)


private theorem nearby {a b L t : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) (hne : a ≠ b)
    (ht : 0 < t) :
    ∃ c ∈ uIoo a b, |c| ≤ L ∧ |c-b| ≤ t := by
  obtain ⟨ha',ha''⟩ := abs_le.mp ha
  obtain ⟨hb',hb''⟩ := abs_le.mp hb
  rcases lt_or_gt_of_ne hne with h|h
  · have hm : max a (b-t) < b := max_lt h (sub_lt_self _ ht)
    obtain ⟨c,hc,hc'⟩ := exists_between hm
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hc
    rw [uIoo_of_lt h]
    exact ⟨c,⟨ha,hc'⟩,abs_le.mpr ⟨ha'.trans ha.le,hc'.le.trans hb''⟩,
      abs_le.mpr ⟨by linarith only [hb],by linarith only [hc',ht]⟩⟩
  have hm : b < min a (b+t) := lt_min h (lt_add_of_pos_right _ ht)
  obtain ⟨c,hc,hc'⟩ := exists_between hm
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hc'
  rw [uIoo_comm,uIoo_of_lt h]
  exact ⟨c,⟨hc,ha⟩,abs_le.mpr ⟨hb'.trans hc.le,ha.le.trans ha''⟩,
    abs_le.mpr ⟨by linarith only [hc,ht],by linarith only [hb]⟩⟩

variable {q φ W B} {u : ℝ}
    {d : LocalPlan (q.rate/2)} {p : Seed.Plan d.s.β} {n : Method p.setup}
    {mesh : q.RadialChoice d B p} {align : ℕ → Record.Box → Record.Box → ℝ}
    {scope : Alarm.Course (Space Ω) n → Prop} {R : ℝ} {box : MassBox φ}

theorem OffSteps.probe (h : q.OffSteps φ W d B p n mesh align u scope R)
    (hctrl : Control (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u)
    (hist : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hR : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let z := q.point k (q.record i x k)
      q.trackMass align i x k ≠ z.c →
      ∃ c : ℝ, |c| ≤ q.L*Real.exp (2*scale k) ∧ |c-z.c| ≤ Real.sqrt (d.s.β/2) ∧
        RunsIn W φ scope (q.L+1) B (scale k) z.i c
          (z.i.y*Real.sqrt z.G.det/scale k - 1) (matrixCube_of_upper z.symm z.cube) := by
  obtain ⟨C,a,f,_,steps⟩ := h
  obtain ⟨j,h₁,h₂⟩ := (steps.and (safe_travel hctrl hR)).exists
  filter_upwards [eventually_gt_atTop j] with t ht
  filter_upwards [h₁,h₂,hist,box.faces (Seed.copy W 0),Plan.corridor box (Seed.copy W 0) R]
    with i hi hu hs hf hc
  intro b hb k hk
  obtain ⟨htk,hk⟩ := Finset.mem_Ico.mp hk
  cases k with
  | zero => omega
  | succ k =>
    intro x z hn
    obtain ⟨hv,hw⟩ := hu b hb (k+1) (Finset.mem_Ico.mpr ⟨by omega,hk⟩)
    have hready := hs.some.ready hf
    have hl := (hi hready b hb (hc _ hs.some hready.1 b hb)).2 k
      (by omega) (by omega) hv hw
    obtain ⟨c,hm,hmass,hc⟩ := nearby hl.2.1.1 z.mass hn (Real.sqrt_pos.mpr (half_pos p.beta))
    refine ⟨c,hmass,hc,?_⟩
    intro hn r
    exact ((hl.2.1.2.2.1.1 ⟨r⟩ hn).1 c hm).1 hn r

end Critical.Trajectory.Chart
