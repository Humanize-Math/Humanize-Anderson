import Critical.TransitEndStage

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndFeedbackInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


variable {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

private theorem green_price {T Y M N H k : ℝ}
    (ht : 0 < T) (hu : T ≤ 1) (hm : 0 ≤ M) (hn : 0 < N) (hy : 0 ≤ Y)
    (hk : k ≤ M*N) (he : |H| ≤ k*(T^2*(1/N^3)*Y)) :
    |(1-Real.exp (-T))⁻¹^2*H| ≤ 4*M/N^2*Y := by
  let G := 1-Real.exp (-T)
  have hg : 0 < G := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hs : T ≤ 2*G := by
    have hh : (T+1)*Real.exp (-T) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      exact Real.add_one_le_exp _
    refine le_trans (b := (T+1)*G) ?_ (mul_le_mul_of_nonneg_right (by linarith only [hu]) hg.le)
    unfold G
    linarith only [hh]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ G⁻¹^2*(M*N*((2*G)^2*(1/N^3)*Y)) := by
      refine mul_le_mul_of_nonneg_left (he.trans ?_) (sq_nonneg _)
      gcongr
    _ = _ := by field_simp; ring

theorem end_feedback {J a b : ℕ} {K C D c v : ℝ}
    (hp : m.EndReady W φ p.i (mesh j p.i hr) (matrixCube_of_upper p.symm p.cube)
      J a b K C D (p.i.y*Real.sqrt p.G.det/N-1))
    (hc : m.EndReading W φ p.i (mesh j p.i hr) hn (matrixCube_of_upper p.symm p.cube)
      J a b K (p.i.y*Real.sqrt p.G.det/N-1) c)
    (hv : m.EndReading W φ p.i (mesh j p.i hr) hn (matrixCube_of_upper p.symm p.cube)
      J a b K (p.i.y*Real.sqrt p.G.det/N-1) v)
    (he : v ≠ c) :
    |(d.s.data j).K⁻¹^2 * (∫ z, h.feedback c v z ∂supply P)| ≤
      4*s.setup.loss.K/(scale j)^2*|v-c| := by
  let r := mesh j p.i hr
  have hu (w : ℝ) (hw : |w-1| ≤ (q.L+1)/p.i.ε^2) :
      h.u w = (q.trialCourse φ W d B s m mesh p j hr hn w).plainVector := by
    funext z
    have hi : ∃ T, IsDomainInverse (q.lineOperator φ W d B s m mesh p j hr hn w z) T :=
      ⟨_,h.inverse w z⟩
    rw [← q.trial_plain φ W d B s m mesh p j hr hn hw,resolved,dif_pos hi,
      hi.choose_spec.unique (h.inverse w z)]
    rfl
  have hi (k : ℕ) (hk : k ∈ Finset.range r.k) :
      EndBill (supply P) (q.insertionPair W φ d B s m mesh p j hr hn h c v k)
        ((r.t r.k)^2*(1/(scale j)^3)*|v-c|) := by
    have h₀ := hp.bill hc hv he (Finset.mem_range.mp hk)
    let a := m.masksAt W φ p.i r p.kinetic (Readout.reference p) hn
    let f (c : ℝ) := (q.trialCourse φ W d B s m mesh p j hr hn c).plainVector
    have eq : q.insertionPair W φ d B s m mesh p j hr hn h c v k =
        endPair s.setup.M (r.t (k+1)) (smoothAt r hn k) (a v) (a c) k (f c) (f v) := by
      funext z
      unfold insertionPair
      dsimp only
      rw [m.insert_eq,m.insert_eq,hu c hc.bound,hu v hv.bound]
      rfl
    rw [eq]
    exact h₀
  have hb := EndBill.sum (q.feedback_sum W φ d B s m mesh p j hr hn h hc.bound hv.bound) hi
  rw [Finset.card_range] at hb
  rw [d.s.K_formula,← r.read_time d.s j]
  exact green_price (r.pos _) hp.short s.setup.loss.pos.le (scale_pos j)
    (abs_nonneg _) r.count hb

end Critical.Trajectory.Chart

