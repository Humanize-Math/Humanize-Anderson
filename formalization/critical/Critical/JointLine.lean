import Critical.JointDirections
import Critical.JointGap
import Critical.JointSlope

/-! Apply the mass derivative criterion to the actual terminal operator.
All masses use the same underlying tape and the same radial mesh. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 100000

private theorem cap_symm {c : ℝ} (s : Schedule c) (j : ℕ) (u v : UnitTorusL2) :
    ⟪s.cap j u,v⟫_ℂ = ⟪u,s.cap j v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (s.cap j u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (s.cap j u) k,e v k⟫_ℂ = ⟪e u k,e (s.cap j v) k⟫_ℂ
  simp only [e,Schedule.cap,freeCorrection_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

private theorem origin_symm {c : ℝ} (s : Schedule c) (j : ℕ) {Z : Type} [MeasurableSpace Z]
    (b : Sample Z) (z : Z) (u v : UnitTorusDomain) :
    ⟪s.physicalOrigin j (b.A z) u,(v : UnitTorusL2)⟫_ℂ =
      ⟪(u : UnitTorusL2),s.physicalOrigin j (b.A z) v⟫_ℂ := by
  change ⟪b.A z u + s.cap j u,(v : UnitTorusL2)⟫_ℂ =
    ⟪(u : UnitTorusL2),b.A z v + s.cap j v⟫_ℂ
  rw [inner_add_left,inner_add_right,b.symmetric,cap_symm]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

theorem massExtension_bound (i : Cutoff) (c : ℝ) :
    |q.massExtension i c - 1| ≤ (q.L+1)/i.ε^2 := by
  have hl := q.hL
  have he : 0 ≤ (q.L+1)/i.ε^2 := by positivity
  unfold massExtension
  dsimp only
  rw [add_sub_cancel_left,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith only [he]) (min_le_right _ _)⟩

def lineSample (c : ℝ) : Sample (Space Ω) :=
  let r := mesh j p.i hr
  (m.live W φ p.i r B (q.massExtension p.i c) p.kinetic (Readout.reference p) hn r.k).start

def lineOperator (c : ℝ) (ω : Space Ω) : Hamiltonian :=
  d.s.physicalOrigin j ((q.lineSample φ W d B s m mesh p j hr hn c).A ω)

theorem line_response (hB : 0 < B)
    (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B) (hp : Seed.Principal p.kinetic)
    (good : s.setup.Good (scale j) ⌊p.i.length⌋₊)
    (near : matrixCube p.G ((10*s.setup.δ)/256))
    {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ c v ω (u : UnitTorusDomain),
      ‖q.lineOperator φ W d B s m mesh p j hr hn v ω u -
        q.lineOperator φ W d B s m mesh p j hr hn c ω u‖ ≤ L * |v-c| * ‖(u : UnitTorusL2)‖) :
    Nonempty (Response (q.lineOperator φ W d B s m mesh p j hr hn)) := by
  let b := q.lineSample φ W d B s m mesh p j hr hn
  have hh (c : ℝ) (ω : Space Ω) :
      d.s.TerminalGap j ((b c).A ω) (10*s.setup.δ) :=
    m.rawGap W φ d.s j p.i (mesh j p.i hr) (q.massExtension p.i c) p.kinetic hn
      (matrixCube_of_upper p.symm p.cube) (add_nonneg q.hL zero_le_one) hB
      (q.massExtension_bound p.i c) fit rfl hp good near ω
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) s.setup.pos
  choose R hm hR using fun c => d.s.physical_resolvent j (b c) hd (hh c)
  exact ⟨⟨R,hm,fun c ω => (hR c ω).1,fun c => origin_symm d.s j (b c),
    (d.s.d j)^2/((10*s.setup.δ)/2),div_nonneg (sq_nonneg _) (half_pos hd).le,
    fun c ω => (hR c ω).2,L,hl,h⟩⟩

theorem line_mean (h : Response (q.lineOperator φ W d B s m mesh p j hr hn)) :
    q.physicalMean φ W d B s m mesh j p.i p.G = h.mean (supply P) (d.s.data j).K := by
  funext c
  have hG := matrixCube_of_upper p.symm p.cube
  rw [physicalMean,dif_pos ⟨hr,hn,hG⟩,Response.mean]
  congr 2
  unfold Method.rawMean
  apply integral_congr_ae
  exact .of_forall fun ω => d.s.physical_observation j
    (q.lineSample φ W d B s m mesh p j hr hn c).A ω (h.inverse c ω)

theorem line_slope (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))
    {α x y : ℝ} (hm : h.Mark (supply P) (d.s.data j).K (d.s.β*scale j) N α x y) :
    MassSlope (q.physicalMean φ W d B s m mesh j p.i p.G) (d.s.β*scale j) N α x y := by
  rw [q.line_mean φ W d B s m mesh p j hr hn h]
  exact h.slope _ hm

end Critical.Trajectory.Chart
