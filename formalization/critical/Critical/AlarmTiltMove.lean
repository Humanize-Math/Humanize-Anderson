import Critical.AlarmTiltInterior

/-! No endpoint test is needed at the original cutoff.
The comparison starts at an interior mass where every grid already
belongs to the common survey. All displacements have the same cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltMoveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {q φ W B s m u d mesh align} {R J A T H : ℝ} {box : MassBox φ}
    {rates : FirstContact.Contact.Rates} {e : TailRange}

private theorem distance (hβ : 0 < d.s.β) (T : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ T →
    |parameter (q.model φ (Seed.copy W 0)) i (1/2) -
      parameter (q.model φ (Seed.copy W 0)) i b| ≤ Real.sqrt (d.s.β/2) := by
  have hw := (Cutoff.width_tendsto (u := u)).mul_const (1/2+T)
  rw [zero_mul] at hw
  filter_upwards [hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos hβ)))] with i hi
  intro b hb
  change |((q.plan i).base + i.width*(1/2)) - ((q.plan i).base + i.width*b)| ≤ _
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos i.width_pos]
  have hb' : |1/2-b| ≤ 1/2+T :=
    (abs_sub _ _).trans (add_le_add (abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)).le hb)
  exact (mul_le_mul_of_nonneg_left hb' i.width_pos.le).trans hi

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem OffSteps.terminal (h : q.OffSteps φ W d B s m mesh align u
      (Method.Half.Domain W φ m q.L B J R) 1)
    (y : Tilt.Data W φ m q.L B J A rates e H) (hA : 0 < A) (hR : R < A)
    (hL : 0 < q.L) (hJ : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B) (T : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ T → ∀ hn r,
      let a := q.original φ W B s m i hn r
      let z := parameter (q.model φ (Seed.copy W 0)) i b
      BeforeCap P A (a z) ∧ Method.Half.Small P A (a z) := by
  obtain ⟨U,ht⟩ := hs s
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  have he : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  filter_upwards [h.interior hL history,Cutoff.length_tendsto.eventually (y.compare hA hR),
    distance (q := q) (W := W) (φ := φ) s.beta T,Seed.limit (max U D),shot_mass history hJ (max 1 T),
    Seed.defect he,terminal_corridor,history,box.faces (Seed.copy W 0),Plan.corridor box
      (Seed.copy W 0) (max 1 T),q.terminal_interval φ box hL] with i hi hu hnear hN hmass hx hc hist face corr inter
  intro b hb hn r a z
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN.1
  have h₀ := (ht _ h₁ i hN.2.1 hN.2.2.1 hN.2.2.2).1
  have hy (z : ℝ) (hz : |z| ≤ max 1 T) :
      |parameter (q.model φ (Seed.copy W 0)) i z| ≤ q.L*Real.exp (2*i.length) := by
    let h' := hist.some
    have hh := corr (q.plan i) h' (h'.ready face).1 z hz
    rw [h'.box] at hh
    exact inter _ ⟨hh.1.le,hh.2.le⟩
  have hz : |(1/2:ℝ)| ≤ max 1 T := le_trans (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; norm_num : |(1/2:ℝ)| ≤ 1) (le_max_left _ _)
  have hb' := hb.trans (le_max_right 1 _)
  let c := parameter (q.model φ (Seed.copy W 0)) i (1/2)
  let p := q.terminalPoint i c hc (hy _ hz)
  have heq : p.i.y*Real.sqrt p.G.det/p.i.length - 1 = i.y/i.length - 1 := by
    simp only [p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
  have hg : matrixCube p.G (1/Real.sqrt p.i.length) := by
    intro l k
    change |(1 : KineticMatrix) l k - (1 : KineticMatrix) l k| ≤ 1/Real.sqrt i.length
    rw [sub_self,abs_zero]
    positivity
  have hh := hu p r h₀ (hd _ h₂ i hN.2.1) Seed.free_principal (by rw [heq]; exact hx) hg (hmass _ hz)
  unfold Tilt.course at hh
  rw [heq] at hh
  have hd' := hh (hi hn r).1 z (hy b hb') (hnear b hb) (hmass b hb')
  exact ⟨hd'.1,hd'.2.1⟩

end Critical.Trajectory.Chart
