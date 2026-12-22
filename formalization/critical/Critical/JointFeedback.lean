import Critical.JointMoment

/-! Sum the actual mask variations before taking the mass derivative.
The multiplier 1/t is explicit, so the factor t from a bound on the
amplitude increment cancels at each layer. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass InnerProductSpace Topology Interval
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

def FeedbackInput (c v : ℝ) (D H : ℕ → ℝ) : Prop :=
  let r := mesh j p.i hr
  let a := m.decisionAt W φ p.i r B p.kinetic (Readout.reference p) hn
  ∀ k ∈ Finset.range r.k, LayerMoment (supply P) (smoothAt r hn k)
    (a v k) (a c k) (h.u c) (h.u v) (D k) (H k)

theorem feedback_integral {c v : ℝ} (hc : |c-1| ≤ (q.L+1)/p.i.ε^2)
    (hv : |v-1| ≤ (q.L+1)/p.i.ε^2) {D H : ℕ → ℝ}
    (hm : q.FeedbackInput φ W d B s m mesh p j hr hn h c v D H) :
    let r := mesh j p.i hr
    |∫ z, h.feedback c v z ∂(supply P)| ≤
      ∑ k ∈ Finset.range r.k, |s.setup.M/r.t (k+1)| * (3*D k*H k) := by
  intro r
  let a := m.decisionAt W φ p.i r B p.kinetic (Readout.reference p) hn
  let cost := fun k => insertMajorant (smoothAt r hn k)
    (a v k) (a c k) (h.u c) (h.u v) (D k) (H k) s.setup.M (r.t (k+1))
  let term := q.insertionPair W φ d B s m mesh p j hr hn h c v
  have hi : ∀ k ∈ Finset.range r.k, Integrable (cost k) (supply P) :=
    fun k hk => (hm k hk).int _ _
  have he (k : ℕ) : ∀ᵐ z ∂(supply P), k ∈ Finset.range r.k → |term k z| ≤ cost k z := by
    by_cases hk : k ∈ Finset.range r.k
    · filter_upwards [(hm k hk).pairing s.setup.M (r.t (k+1))] with z hz
      intro _
      unfold term insertionPair
      dsimp only
      rw [m.insert_eq,m.insert_eq]
      exact hz
    · exact .of_forall fun _ h' => (hk h').elim
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_finset_sum _ hi) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr he] with z hz
    rw [Real.norm_eq_abs,q.feedback_sum W φ d B s m mesh p j hr hn h hc hv]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k hk => hz k hk))
  · rw [integral_finset_sum _ hi]
    exact Finset.sum_le_sum (fun k hk => (hm k hk).bound _ _)

theorem feedback_scaled {c v D H : ℝ} (hc : |c-1| ≤ (q.L+1)/p.i.ε^2)
    (hv : |v-1| ≤ (q.L+1)/p.i.ε^2)
    (hm : q.FeedbackInput φ W d B s m mesh p j hr hn h c v
      (fun k => (mesh j p.i hr).t (k+1) * D * |v-c|) (fun _ => H)) :
    let r := mesh j p.i hr
    |(d.s.data j).K⁻¹^2 * (∫ z, h.feedback c v z ∂(supply P))| ≤
      (r.k:ℝ) * (3*s.setup.M*D*((d.s.data j).K⁻¹^2*H)) * |v-c| := by
  intro r
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    (q.feedback_integral φ W d B s m mesh p j hr hn h hc hv hm) (sq_nonneg _)).trans_eq ?_
  have he (k : ℕ) :
      |s.setup.M/r.t (k+1)| * (3*(r.t (k+1) * D * |v-c|)*H) =
        3*s.setup.M*D*H*|v-c| := by
    have ht := r.pos (k+1)
    rw [abs_of_nonneg (div_nonneg s.setup.nonneg ht.le)]
    field_simp
    ring
  change ((d.s.data j).K⁻¹)^2 *
    (∑ k ∈ Finset.range r.k, |s.setup.M/r.t (k+1)| * (3*(r.t (k+1) * D * |v-c|)*H)) = _
  simp_rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

end Critical.Trajectory.Chart
