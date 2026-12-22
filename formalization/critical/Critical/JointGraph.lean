import Critical.JointDomain
import Critical.JointCenter
import Critical.SeedKinetic
import Critical.SeedPerturb
import Critical.JointLine

/-! Deterministic bound on the fourth moment of the actual solution
for every sample, before heat smoothing. The fixed constants need
not be uniform as the gap tends to zero. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

namespace Shield.Method.Graph

private theorem scalar {T K D E δ : ℝ} (hd : 0 < D) (hs : 0 < δ)
    (h₀ : D ≤ 1) (hk : D/2 ≤ K) (h₁ : D⁻¹ ≤ E)
    (h₂ : (5*δ)⁻¹ ≤ E) (h₃ : 180000*12^4 ≤ E)
    (ht : 0 ≤ T) (hb : T ≤ 2*((1+D⁻¹*(D/((10*δ)/2)))+E*(D/((10*δ)/2)))) :
    180000*T^4 ≤ K^4*E^13 := by
  have he : 1 ≤ E := by linarith only [h₃]
  have hp := zero_lt_one.trans_le he
  have hh : D/((10*δ)/2) ≤ E := by
    rw [show (10*δ)/2 = 5*δ by ring,div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) h₀).trans h₂
  have hi : T ≤ 6*E^2 := by
    linarith only [hb,mul_le_mul h₁ hh (by positivity) hp.le,
      mul_le_mul_of_nonneg_left hh hp.le,one_le_pow₀ (n := 2) he]
  have hu : 1 ≤ 2*K*E := by
    have h : D*D⁻¹ ≤ 2*K*E :=
      mul_le_mul (by linarith only [hk]) h₁ (by positivity) (by linarith only [hd,hk])
    rwa [mul_inv_cancel₀ hd.ne'] at h
  have hf : T ≤ 12*K*E^3 :=
    hi.trans ((le_mul_of_one_le_right (by positivity) hu).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hf 4)
    (by norm_num : (0:ℝ) ≤ 180000)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ K^4*E^12)]

theorem solution {Z : Type} [MeasurableSpace Z] {c : ℝ} (s : Schedule c) (j : ℕ)
    (d : Sample Z) (z : Z) (f : UnitTorusDomain) {δ E : ℝ}
    (hs : 0 < δ) (h₁ : ((s.d j)^2)⁻¹ ≤ E) (h₂ : (5*δ)⁻¹ ≤ E)
    (h₃ : 180000*12^4 ≤ E) (hv : ‖d.V z‖ ≤ E)
    (he : s.physicalOrigin j (d.A z) f = zeroMode)
    (hf : ‖f.val‖ ≤ (s.d j)^2/((10*δ)/2)) :
    fourth f.val ≤ (s.data j).K^4*E^13 := by
  have ht := sq_pos_of_pos (s.hd j)
  have h₀ : (s.d j)^2 ≤ 1 := by
    rw [Schedule.d,← Real.exp_nat_mul,Real.exp_le_one_iff]
    push_cast
    linarith only [mul_pos (s.positive.trans s.damping) (scale_pos j)]
  have hc : ‖s.cap j f‖ ≤ ((s.d j)^2)⁻¹ * ((s.d j)^2/((10*δ)/2)) :=
    ((s.cap j).le_opNorm _).trans (mul_le_mul (freeCorrection_norm_le zero_lt_one ht)
      hf (norm_nonneg _) (by positivity))
  have ha : d.A z f = zeroMode - s.cap j f := eq_sub_of_add_eq he
  refine (domain_fourth f).2.trans (scalar ht hs h₀ (s.kernel_range j).1 h₁ h₂ h₃
    (norm_nonneg _) ((Seed.graph_bound d z f).trans ?_))
  rw [ha]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((norm_sub_le _ _).trans (add_le_add zeroMode_unit.le hc))
    (mul_le_mul hv hf (norm_nonneg _) ((norm_nonneg _).trans hv))) (by norm_num)

end Shield.Method.Graph

namespace Trajectory.Chart
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

theorem graph_fourth (hb : 0 < B) (fit : Fits s.setup (scale j) ⌊p.i.length⌋₊ m.width.B)
    (hp : Seed.Principal p.kinetic) (good : s.setup.Good (scale j) ⌊p.i.length⌋₊)
    (near : matrixCube p.G ((10*s.setup.δ)/256))
    (h₂ : (5*s.δ)⁻¹ ≤ Real.exp (6*scale j)) (h₃ : 180000*12^4 ≤ Real.exp (6*scale j))
    (hv : s.setup.potential/Seed.micro (q.L+1) B p.i ≤ Real.exp (6*scale j))
    (c : ℝ) (ω : Space Ω) :
    fourth (h.u c ω) ≤ (d.s.data j).K^4*Real.exp (78*scale j) := by
  let r := mesh j p.i hr
  let a := Readout.reference p
  let b := base p.i B (q.massExtension p.i c) p.kinetic r.k
  let f := (m.replay r a r.k ⌊p.i.length⌋₊).flow r hn b
  let z := m.data W φ p.i r r.k ω
  let A := (f.layer b r.k).start
  have hg := matrixCube_of_upper p.symm p.cube
  have hl := add_nonneg q.hL zero_le_one
  have hc := q.massExtension_bound p.i c
  let hrun := f.run b z hp (base_clipped p.i B (q.massExtension p.i c) p.kinetic
    r.k hl hb hc z) good (m.replay_geometry p.i r B (q.massExtension p.i c)
      p.kinetic hn r.k hg fit rfl z)
  have hh : A.A z = (q.lineSample φ W d B s m mesh p j hr hn c).A ω :=
    m.same_start W φ p.i r B (q.massExtension p.i c) p.kinetic a hn r.k r.k le_rfl ω
  have he : d.s.physicalOrigin j (A.A z) (h.point c ω) = zeroMode := by
    rw [hh]
    exact h.solves c ω
  have h₁ : ((d.s.d j)^2)⁻¹ ≤ Real.exp (6*scale j) := by
    rw [Schedule.d,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right s.short (scale_pos j).le,scale_pos j]
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) s.setup.pos
  obtain ⟨R,_,hi⟩ := d.s.physical_resolvent j (q.lineSample φ W d B s m mesh p j hr hn c)
    hd (m.rawGap W φ d.s j p.i r (q.massExtension p.i c) p.kinetic hn hg hl hb hc
      fit rfl hp good near)
  have hr' : h.R c ω = R ω := (h.inverse c ω).unique (hi ω).1
  have hf : ‖(h.point c ω).val‖ ≤ (d.s.d j)^2/((10*s.δ)/2) := by
    change ‖h.R c ω zeroMode‖ ≤ _
    rw [hr']
    exact ((R ω).le_opNorm zeroMode).trans (by rw [zeroMode_unit,mul_one]; exact (hi ω).2)
  refine (Graph.solution d.s j A z (h.point c ω) s.pos h₁ h₂ h₃
    (hrun.potential.trans hv) he hf).trans_eq ?_
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

end Trajectory.Chart
end Critical
