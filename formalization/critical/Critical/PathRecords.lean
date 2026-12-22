import Critical.PathTerminal

/-! The two measurements use exactly the same aligned mass and
the same physical starting point. At the final step the third
comparison uses the unrounded cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def trackMass (i : Cutoff) (x : ℝ) (j : ℕ) :=
  align j (q.record i (q.plan i).base j) (q.record i x j)

def trackDirections : Directions where
  β := d.s.β
  positive := s.beta
  mean := q.physicalMean φ W d B s m mesh
  align := q.trackMass align

def AdjacentSamples (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J : ℕ) : Prop :=
  let p := q.point (j+1) (q.record i x (j+1))
  let m₀ := q.trackMass align i x (j+1)
  let pair := fun l => q.LineSamples φ W d B s m mesh p j l m₀
    (q.stored i (q.plan i).base l) (q.stored i x l) C q.η q.massRate a J
  |m₀| ≤ q.L*Real.exp (2*scale (j+1)) ∧ pair j ∧ pair (j+1) ∧
    (j+1 = i.last → q.OriginalSamples φ W d B s m mesh i x j C a J)

def RecordRange (i : Cutoff) (x : ℝ) (j : ℕ) (D : ℝ) : Prop :=
  let p := q.point (j+1) (q.record i x (j+1))
  matrixCube p.G ((10*s.δ)/256) ∧ matrixCube p.G (D/scale j) ∧
    |p.i.y*Real.sqrt p.G.det/scale (j+1)-1| ≤ 2*d.s.β/1000

variable {q φ W d B s m mesh align} {i : Cutoff} {x C D a : ℝ} {j J : ℕ}

theorem AdjacentSamples.radii
    (h : q.AdjacentSamples φ W d B s m mesh align i x j C a J)
    (hs : q.SlopeReduction φ W d B s m mesh j C D q.η a J)
    (hb : ReadingBudget d.s.β C q.massRate j) (hD : 0 < D)
    (hi : Record.Corridor i.length i) (hy : |i.y/i.length - 1| ≤ 2*d.s.β/1000)
    (hx : |x| ≤ q.L*Real.exp (2*i.length))
    (hm : |(q.plan i).base| ≤ q.L*Real.exp (2*i.length))
    (hr : q.RecordRange d s i x j D) :
    q.TwoRadii (q.trackDirections φ W d B s m mesh align) i x j
      (C/7 * scale j ^ (-q.η)) (C/8 * Real.exp (-q.massRate * scale j)) := by
  obtain ⟨hl,hu,hv,ht⟩ := h
  obtain ⟨hn,hg,hc⟩ := hr
  have he : scale (j+1) ≤ 2*scale j := by rw [scale_succ,mul_comm]
  have hf : scale (j+1) ≤ 2*scale (j+1) := by linarith only [scale_pos (j+1)]
  exact ⟨hl,hu.segment hs hb le_rfl (Nat.le_succ _) (scale_mono (Nat.le_succ _)) he hn hg hc hl,
    hv.segment hs hb (Nat.le_succ _) le_rfl le_rfl hf hn hg hc hl,
    fun eq => (ht eq).segment hs hb hD hi hy hx hm eq⟩

end Critical.Trajectory.Chart
