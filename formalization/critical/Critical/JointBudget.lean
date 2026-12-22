import Critical.JointFeedback

/-! The unscaled mask estimate is used on the whole open interval
of allowed mass parameters. The number of layers and both polynomial
losses are absorbed before taking the difference quotient. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Topology Interval
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

theorem open_mass {L N : ℝ} (p : Record.Point N L) {x c : ℝ}
    (hx : |x| ≤ L*Real.exp (2*N)) (hc : c ∈ uIcc x p.c) :
    |c-1| < (L+1)/p.i.ε^2 := by
  have hl := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num : (0:ℝ) < 2) p.i.length_pos)
  have hh : |c| ≤ L*Real.exp (2*N) :=
    abs_le.mpr ⟨(le_min (abs_le.mp hx).1 (abs_le.mp p.mass).1).trans hc.1,
      hc.2.trans (max_le (abs_le.mp hx).2 (abs_le.mp p.mass).2)⟩
  rw [← mul_one_div (L+1),Seed.inv_sq,p.size.length]
  rw [p.size.length] at hl
  exact (abs_sub c 1).trans_lt (by rw [abs_one]; linarith only [hl,hh])

theorem mask_payment (C M p ρ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N in atTop, C*N*(3*M*(N^p*Real.exp (-b*N))*N^p) ≤ N^(-ρ)/8 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+p+p+ρ) b hb).const_mul (3*C*M)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with N hn hh
  rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_add hn,Real.rpow_one] at hh
  rw [Real.rpow_neg hn.le,inv_eq_one_div,div_right_comm,le_div_iff₀ (Real.rpow_pos_of_pos hn _)]
  exact (le_of_eq (by ring)).trans hh

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))
  (h : Response (q.lineOperator φ W d B s m mesh p j hr hn))

def MassMoments (x α S b a : ℝ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let t := (mesh j p.i hr).t
  ∀ᵐ c : ℝ, c ∈ uIcc x p.c →
    |K⁻¹^2 * (∫ z, ‖h.u c z‖^2 ∂(supply P)) - w| ≤ α*w/2 ∧
    ∀ᶠ v : ℝ in 𝓝[≠] c, q.FeedbackInput φ W d B s m mesh p j hr hn h c v
      (fun k => t (k+1) * (S^a*Real.exp (-b*S)) * |v-c|) (fun _ => K^2*S^a)

theorem mark_of_moments {x α S b a : ℝ} (hx : |x| ≤ q.L*Real.exp (2*N)) (hs : 0 < S)
    (budget : s.setup.loss.K*scale j*(3*s.setup.M*(S^a*Real.exp (-b*S))*S^a) ≤
      α*(N/(d.s.β*scale j))^(1/4:ℝ)/2)
    (hm : q.MassMoments φ W d B s m mesh p j hr hn h x α S b a) :
    h.Mark (supply P) (d.s.data j).K (d.s.β*scale j) N α x p.c := by
  have hk : 0 < (d.s.data j).K := by
    rw [d.s.K_formula,sub_pos,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (sq_pos_of_pos (d.s.hd j))
  filter_upwards [hm] with c hc
  intro hi
  obtain ⟨h₁,h₂⟩ := hc hi
  refine ⟨h₁,?_⟩
  have hu := open_mass p hx hi
  have ht : ∀ᶠ v in 𝓝[≠] c, |v-1| < (q.L+1)/p.i.ε^2 :=
    ((continuousAt_id.sub continuousAt_const).abs.eventually
      (gt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₂,ht] with v hv hv'
  have he := q.feedback_scaled φ W d B s m mesh p j hr hn h hu.le hv'.le hv
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [← mul_assoc ((d.s.data j).K⁻¹^2),← mul_pow,inv_mul_cancel₀ hk.ne',one_pow,one_mul]
  have hM := s.setup.nonneg
  exact (mul_le_mul_of_nonneg_right (mesh j p.i hr).count (by positivity)).trans budget

end Critical.Trajectory.Chart
