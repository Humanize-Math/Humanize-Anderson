import Critical.PathChain
import Critical.SeedLimit

/-! Original cutoff, identity kinetic matrix and the actual displaced
mass. The microscopic shooting interval lies in the same mass range
as the two recorded observations, uniformly over the entire interval. -/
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

def terminalPoint (i : Cutoff) (x : ℝ) (hi : Record.Corridor i.length i)
    (hx : |x| ≤ q.L*Real.exp (2*i.length)) : Record.Point i.length q.L where
  i := i
  c := x
  G := 1
  symm j k := by simp [Matrix.one_apply,eq_comm]
  cube j k _ := by norm_num
  size := hi
  mass := hx

theorem terminal_corridor {u : ℝ} :
    ∀ᶠ i in Cutoff.approach u, Record.Corridor i.length i := by
  filter_upwards [Seed.defect (by norm_num : (0:ℝ) < 1/2)] with i hi
  have hh := abs_le.mp hi
  have hlo : 1/2 ≤ i.y / i.length := by linarith only [hh.1]
  have hhi : i.y / i.length ≤ 2 := by linarith only [hh.2]
  exact ⟨rfl,by linarith only [(le_div_iff₀ i.length_pos).mp hlo],
    (div_le_iff₀ i.length_pos).mp hhi⟩

theorem terminal_interval {u : ℝ} (b : MassBox φ) (hL : 0 < q.L) :
    ∀ᶠ i in Cutoff.approach u, ∀ x ∈ Shooting.points (b.ends i),
      |x| ≤ q.L*Real.exp (2*i.length) := by
  have ht := (Cutoff.variance_zero (u := u)).const_mul b.M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hL)),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1/(q.L/2)))] with i hi hl
  intro x hx
  have hs : |x-1| ≤ b.offset i := by
    change 1-b.offset i ≤ x ∧ x ≤ 1+b.offset i at hx
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have hr : b.offset i ≤ (q.L/2) * Real.exp (2*i.length) := by
    rw [MassBox.offset,← Seed.inv_sq,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hi (sq_nonneg _)
  have he : 1 ≤ q.L/2 * Real.exp (2*i.length) := by
    rw [mul_comm,← div_le_iff₀ (half_pos hL)]
    exact hl.trans (by linarith only [i.length_pos,Real.add_one_le_exp (2*i.length)])
  rw [← sub_add_cancel x 1]
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hs,hr,he])

def OriginalSamples (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (J : ℕ) : Prop :=
  ∀ (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.LineSamples φ W d B s m mesh (q.terminalPoint i x hi hx) j (j+1) (q.plan i).base
      (q.stored i (q.plan i).base (j+1)) (q.stored i x (j+1)) C q.η q.massRate a J

variable {q φ W d B s m mesh} {i : Cutoff} {x C D a : ℝ} {j J : ℕ}

theorem OriginalSamples.segment (h : q.OriginalSamples φ W d B s m mesh i x j C a J)
    (hs : q.SlopeReduction φ W d B s m mesh j C D q.η a J)
    (hb : ReadingBudget d.s.β C q.massRate j) (hD : 0 < D)
    (hi : Record.Corridor i.length i) (hy : |i.y/i.length - 1| ≤ 2*d.s.β/1000)
    (hx : |x| ≤ q.L*Real.exp (2*i.length))
    (hm : |(q.plan i).base| ≤ q.L*Real.exp (2*i.length)) (he : j+1 = i.last) :
    MarkedSegment (q.physicalMean φ W d B s m mesh (j+1) i 1) (d.s.β*scale (j+1))
      i.length (C/7*scale j^(-q.η)) (C/8 * Real.exp (-q.massRate*scale j))
      (q.plan i).base x (q.stored i (q.plan i).base (j+1)) (q.stored i x (j+1)) := by
  have hl := dyadic_of_lt (i := i) (j := j) he.le
  rw [← he] at hl
  have hn : matrixCube (1:KineticMatrix) ((10*s.δ)/256) := by
    intro k l
    rw [sub_self,abs_zero]
    have := s.pos
    positivity
  have hd : matrixCube (1:KineticMatrix) (D/scale j) := by
    intro k l
    rw [sub_self,abs_zero]
    exact (div_pos hD (scale_pos j)).le
  refine (h hi hx).segment hs hb (Nat.le_succ _) le_rfl hl.1 hl.2.le hn hd ?_ hm
  simpa only [terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hy

end Critical.Trajectory.Chart
