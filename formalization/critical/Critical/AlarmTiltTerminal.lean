import Critical.AlarmTiltCompare

/-! At the terminal physical point the displacement is exactly width
times the parameter. All bounded displacements follow from the
unshifted course at this same mesh length. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance alarmTiltTerminalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β : ℝ} (B : ℝ) (s : Seed.Plan β) (m : Method s.setup)
  (u : ℝ)



open MeanPath

def original (i : Cutoff) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Seed.Mesh s.setup (scale i.last) (Seed.micro (q.L+1) B i)) (c : ℝ) :=
  Alarm.physical W φ m (q.L+1) B (scale i.last) i c (i.y/i.length - 1) (G := 1)
    (by intro j k; rw [sub_self,abs_zero]; norm_num) hn r

def LastBase (R : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ hn r,
    BeforeCap P R (q.original φ W B s m i hn r (q.plan i).base)

variable {q φ W B s m u} {R J A T H : ℝ} {box : MassBox φ}
    {rates : FirstContact.Contact.Rates} {e : TailRange}

private theorem distance (hβ : 0 < β) (T : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ T →
    |(q.plan i).base - parameter (q.model φ (Seed.copy W 0)) i b| ≤ Real.sqrt (β/2) := by
  have hw := (Cutoff.width_tendsto (u := u)).mul_const T
  rw [zero_mul] at hw
  filter_upwards [hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos hβ)))] with i hi
  intro b hb
  change |(q.plan i).base - ((q.plan i).base + i.width*b)| ≤ _
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos i.width_pos]
  exact (mul_le_mul_of_nonneg_left hb i.width_pos.le).trans hi

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem LastBase.move (h : q.LastBase φ W B s m u R)
    (y : Tilt.Data W φ m q.L B J A rates e H) (hA : 0 < A) (hR : R < A)
    (hL : 0 < q.L) (hJ : box.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History box (Seed.copy W 0) i))
    (hs : SeedRange φ (Seed.copy W 0) β q.L B) (hT : 0 < T) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ T → ∀ hn r,
      let a := q.original φ W B s m i hn r
      let d := parameter (q.model φ (Seed.copy W 0)) i b
      BeforeCap P A (a d) ∧ Method.Half.Small P A (a d) ∧
        |reading (a d) P A (4*A) - reading (a (q.plan i).base) P A (4*A)| ≤ 3*(i.length⁻¹)^2 := by
  obtain ⟨U,ht⟩ := hs s
  obtain ⟨D,hd⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  have he : 0 < 2*(β/2)/1000 := by have := s.beta; positivity
  filter_upwards [h,Cutoff.length_tendsto.eventually (y.compare hA hR),
    distance (q := q) (W := W) (φ := φ) s.beta T,Seed.limit (max U D),shot_mass history hJ T,
    Seed.defect he,terminal_corridor,history,box.faces (Seed.copy W 0),Plan.corridor box
      (Seed.copy W 0) T,q.terminal_interval φ box hL] with i hi hu hnear hN hmass hx hc hist face corr inter
  intro b hb hn r a d
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN.1
  have h₀ := (ht _ h₁ i hN.2.1 hN.2.2.1 hN.2.2.2).1
  have hy (z : ℝ) (hz : |z| ≤ T) :
      |parameter (q.model φ (Seed.copy W 0)) i z| ≤ q.L*Real.exp (2*i.length) := by
    let h' := hist.some
    have hh := corr (q.plan i) h' (h'.ready face).1 z hz
    rw [h'.box] at hh
    exact inter _ ⟨hh.1.le,hh.2.le⟩
  have hz : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact hT.le
  have hbase : parameter (q.model φ (Seed.copy W 0)) i 0 = (q.plan i).base := by
    change (q.plan i).base + i.width*0 = _
    rw [mul_zero,add_zero]
  have hi₀ := hmass 0 hz
  have hb₀ := hy 0 hz
  rw [hbase] at hi₀ hb₀
  let p := q.terminalPoint i (q.plan i).base hc hb₀
  have heq : p.i.y*Real.sqrt p.G.det/p.i.length - 1 = i.y/i.length - 1 := by
    simp only [p,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
  have hg : matrixCube p.G (1/Real.sqrt p.i.length) := by
    intro l k
    change |(1 : KineticMatrix) l k - (1 : KineticMatrix) l k| ≤ 1/Real.sqrt i.length
    rw [sub_self,abs_zero]
    positivity
  have hh := hu p r h₀ (hd _ h₂ i hN.2.1) Seed.free_principal (by rw [heq]; exact hx) hg hi₀
  unfold Tilt.course at hh
  rw [heq] at hh
  exact hh (hi hn r) d (hy b hb) (hnear b hb) (hmass b hb)

end Critical.Trajectory.Chart

