import Critical.JointHighStrong

/-! Initial regime with a bounded number of mesh changes. All potential
norms here are controlled in observation units. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

variable {ω : ℕ → Space Ω} {R : Point.High.Inverse} {d : ℕ}

theorem Valid.few (h : b.Valid W φ L B J rates e K)
    (hj : b.j ≤ d) :
    radiusTime b.x ≤ (1+q.setup.g)^(d+1) * micro (L+1) B b.a.i := by
  have hg := q.setup.ratio
  have ht (i : ℕ) (hi : i ≤ b.a.r.k) :
      b.a.r.t i ≤ (1+q.setup.g)^i*b.a.r.t 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (b.a.r.step i hi).2.trans ?_
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (by positivity)
  have he := Real.exp_le_exp.mpr h.arc.2
  rw [Mesh.logPoint,Real.exp_log (Real.sqrt_pos.mpr (b.a.r.pos _))] at he
  have hn := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  rw [Real.sq_sqrt (b.a.r.pos _).le] at hn
  rw [← h.record.origin.at_start]
  exact (hn.trans (ht _ (min_le_right _ _))).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) ((min_le_left _ _).trans (Nat.succ_le_succ hj)))
      (b.a.r.pos _).le)

theorem Valid.price (h : b.Valid W φ L B J rates e K)
    (hj : b.j ≤ d) (z : Space Ω) (i : ℕ) (hi : i ≤ b.a.r.k) :
    radiusTime b.x*‖(b.a.pre i).V z‖ ≤ Direct.price q d := by
  have hp := micro_pos h.record.origin.start.hl h.record.origin.start.hb b.a.i
  refine (mul_le_mul (h.few hj) (h.record.origin.bounded _ hi z)
    (norm_nonneg _) ((Mass.pos _).le.trans (h.few hj))).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  rfl

theorem Valid.micro_units (h : b.Valid W φ L B J rates e K) (hj : b.j ≤ d) :
    radiusTime b.x ≤ (1+q.setup.g)^(d+1) * b.a.i.ε^2 := by
  let i := b.a.i
  have hg := q.setup.ratio
  refine (h.few hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hu := Nat.lt_floor_add_one i.length
  have hl := h.record.origin.start.hl
  have hb := h.record.origin.start.hb
  have hm : Real.exp (-2*i.length) = i.ε^2 := by
    rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
  change micro (L+1) B i ≤ i.ε^2
  unfold micro
  exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
    ((Real.exp_le_exp.mpr (by linarith)).trans_eq hm)

theorem negligible_mass (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) {c : ℕ → ℝ}
    (hc : ∀ n, |c n-1| < J*(coupling (v n).a.i.strength (v n).a.i.ε)^2/(v n).a.i.ε^2) :
    Tendsto (fun n => radiusTime (v n).x*(c n-1)) atTop (𝓝 0) := by
  let C := (1+q.setup.g)^(d+1)
  have hC : 0 < C := pow_pos (add_pos zero_lt_one q.setup.ratio) _
  have hs : Tendsto (fun n => C*|J| *(2*Real.pi)^2/(v n).N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hs)
  let i := (v n).a.i
  have he : |c n-1| ≤ |J| *(i.strength/Real.sqrt i.length)^2/i.ε^2 :=
    (hc n).le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self J) (sq_nonneg _)) (sq_nonneg _))
  rw [norm_mul,Real.norm_of_nonneg (Mass.pos _).le,Real.norm_eq_abs]
  refine (mul_le_mul ((h n).micro_units (hj n)) he
    (abs_nonneg _) (mul_nonneg hC.le (sq_nonneg _))).trans ?_
  rw [div_pow,Real.sq_sqrt i.length_pos.le]
  have ha := i.positive
  change C*i.ε^2 * (|J| *(i.strength^2/i.length)/i.ε^2) ≤ _ / i.length
  rw [mul_assoc C, mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.coupling_pos.le (h n).record.strength 2)
      (mul_nonneg hC.le (abs_nonneg J))) i.length_pos.le)
  exact le_of_eq (by ring)

private theorem bare_graph {Z : Type} [MeasurableSpace Z] (p : Sample Z)
    (z : Z) (u : UnitTorusDomain) :
    ‖bareDomainOperator 1 u‖ ≤ 2*(‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖) := by
  have hb : bareDomainOperator 1 u = torusFreeGenerator 1 u := by simp [bareDomainOperator]
  have hc : ‖p.ref.D u‖ ≤ ‖p.A z u‖+‖p.V z‖*‖(u:UnitTorusL2)‖ := by
    refine le_trans ?_ (add_le_add le_rfl ((p.V z).le_opNorm _))
    exact (by rw [Sample.apply,add_sub_cancel_right] : ‖p.ref.D u‖ =
        ‖p.A z u - p.V z u‖).le.trans (norm_sub_le _ _)
  have he := p.ref.near u
  rw [norm_sub_rev] at he
  rw [hb]
  linarith only [he,hc,norm_sub_norm_le (torusFreeGenerator 1 u) (p.ref.D u)]

theorem Limits.strong (hl : Limits v ω R) (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) (f : EuclideanRealL2) :
    Tendsto (fun n => (v n).solution (ω n) f - ((v n).window (ω n)).view.adjoint (R f))
      atTop (𝓝 0) := by
  let A := (1+β⁻¹)*‖f‖
  let B₀ := β⁻¹*‖f‖
  refine Window.strong_of_graph (u := fun n => (h n).response (ω n) f)
    (period h hN ω) (fun n => (h n).response_real _ _)
    (fun n => (h n).bound _ _) (hl.response h f) (fun _ => tight h hN ω f)
    (A := 2*(A+Direct.price q d * B₀)) (.of_forall fun n => ?_)
  let b := v n
  let p := b.a.pre b.j
  let u := (h n).response (ω n) f
  let t := radiusTime b.x
  have ht := Mass.pos b.x
  have hx : t*‖p.A (ω n) u‖ ≤ A := by
    refine (mul_le_mul_of_nonneg_left ((h n).source (ω n) f) ht.le).trans_eq ?_
    have he : ((v n).window (ω n)).L^2 = t⁻¹ := by rw [length_eq,inv_pow]; rfl
    rw [he,mul_inv_cancel_left₀ ht.ne']
  have hv := (h n).price (hj n) (ω n) _ (h n).level
  refine (mul_le_mul_of_nonneg_left (bare_graph p (ω n) u) ht.le).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ),mul_assoc,mul_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add hx
    (mul_le_mul hv ((h n).bound _ f) (norm_nonneg _) ((mul_nonneg ht.le (norm_nonneg _)).trans hv)))
    zero_le_two

end PointCut.Look
end Critical.Shield.Method
