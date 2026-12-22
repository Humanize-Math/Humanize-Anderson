import Critical.JointMarked

/-! Cancellation of the scalar mass in the response. The remaining
terms measure the change in each physical mask, including all
dependence on the earlier masks. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

namespace Shield.Method
variable {β N τ n : ℝ} {s : Seed.Setup β}
  (m : Method s) (i : Cutoff) (r : Seed.Mesh s N τ)
  (B : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

def insert (c : ℝ) (k : ℕ) (z : Space Ω) : Operator :=
  (m.live W φ i r B c d a hn k).U (fun _ => true) z

def decisionAt (c : ℝ) (k : ℕ) (z : Space Ω) : C(UnitTorus,ℝ) :=
  ((m.rule W r a n).paint r hn (original W φ i B c d)).m k z

def smoothAt (k : ℕ) := Screen.CutHeat.operator
  (div_pos (r.pos (k+1)) (sq_pos_of_pos hn)) (Seed.χ_measurable (r.t (k+1)))
    (Seed.χ_range (r.t (k+1)))

theorem insert_eq (c : ℝ) (k : ℕ) (z : Space Ω) :
    m.insert W φ i r B d a hn c k z = Screen.correction s.M (r.t (k+1))
      (smoothAt r hn k) (Screen.multiplication (m.decisionAt W φ i r B d a hn c k z)) := by
  let l := m.live W φ i r B c d a hn k
  have he : l.K (fun _ => true) z = Screen.multiplication (m.decisionAt W φ i r B d a hn c k z) :=
    ((m.rule W r a n).paint r hn (original W φ i B c d)).full r hn (original W φ i B c d) k z
  exact congrArg (Screen.correction s.M (r.t (k+1)) (smoothAt r hn k)) he

theorem original_shift (c v : ℝ) (z : Space Ω) :
    (original W φ i B v d).V z - (original W φ i B c d).V z = ((v-c:ℝ):ℂ) • (1:Operator) := by
  let f := Resampling.field φ (Seed.copy W 0) i z
  let b := clampedPotential B i.strength i.ε f
  change -torusMultiplicationCLM (L := 1) (b - ContinuousMap.const UnitTorus ((v-1:ℝ):ℂ)) -
    -torusMultiplicationCLM (L := 1) (b - ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)) = _
  rw [neg_sub_neg,map_sub,map_sub,sub_sub_sub_cancel_left,torusMultiplicationCLM_apply,
    torusMultiplicationCLM_apply,torusMultiplication_const,torusMultiplication_const,
    ← sub_smul,← Complex.ofReal_sub,sub_sub_sub_cancel_right]
  rfl

theorem live_sum (c : ℝ) (k : ℕ) (z : Space Ω) :
    (m.live W φ i r B c d a hn k).start.V z = (original W φ i B c d).V z +
      ∑ l ∈ Finset.range k, m.insert W φ i r B d a hn c l z := by
  induction k with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    rfl

theorem live_shift (c v : ℝ) (z : Space Ω) (u : UnitTorusDomain) :
    ((m.live W φ i r B v d a hn r.k).start.A z u -
      (m.live W φ i r B c d a hn r.k).start.A z u) - ((v-c:ℝ):ℂ) • (u:UnitTorusL2) =
      ∑ l ∈ Finset.range r.k, (m.insert W φ i r B d a hn v l z -
        m.insert W φ i r B d a hn c l z) (u:UnitTorusL2) := by
  have href (x : ℝ) : (m.live W φ i r B x d a hn r.k).start.ref = d :=
    (m.rule W r a n).principal r hn (original W φ i B x d) r.k
  rw [Sample.apply,Sample.apply,href,href,add_sub_add_left_eq_sub,
    ← ContinuousLinearMap.sub_apply,m.live_sum,m.live_sum,add_sub_add_comm,
    original_shift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,add_sub_cancel_left,← Finset.sum_sub_distrib,
    ContinuousLinearMap.sum_apply]

end Shield.Method

namespace Trajectory.Chart
variable (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β)
  (m : Method s.setup) (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

def insertionPair (c v : ℝ) (k : ℕ) (z : Space Ω) : ℝ :=
  let U := m.insert W φ p.i (mesh j p.i hr) B p.kinetic (Readout.reference p) hn
  (⟪h.u c z,(U v k z - U c k z) (h.u v z)⟫_ℂ).re

theorem feedback_sum {c v : ℝ} (hc : |c-1| ≤ (q.L+1)/p.i.ε^2)
    (hv : |v-1| ≤ (q.L+1)/p.i.ε^2) (z : Space Ω) :
    h.feedback c v z = ∑ k ∈ Finset.range (mesh j p.i hr).k,
      q.insertionPair W φ d B s m mesh p j hr hn h c v k z := by
  let u := h.point v z
  have he := m.live_shift W φ p.i (mesh j p.i hr) B p.kinetic (Readout.reference p) hn c v z u
  rw [Response.feedback,lineOperator,lineOperator,Schedule.physicalOrigin,Schedule.physicalOrigin,
    LinearMap.add_apply,LinearMap.add_apply,add_sub_add_right_eq_sub,
    lineSample,lineSample,q.massExtension_eq hc,q.massExtension_eq hv]
  rw [show h.u v z = (u:UnitTorusL2) from rfl,he,inner_sum,Complex.re_sum]
  rfl

end Trajectory.Chart
end Critical
