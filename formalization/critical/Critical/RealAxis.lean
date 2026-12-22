import FixedMass.Model
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Return to the real axis, §6.3

The inverses are bounded operators on the four-torus with the common
unbounded Fourier domain of the fixed-mass model. All expectations in
the transfer argument concern bounded tests or a damped trace cost.
-/

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Set
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Hamiltonian := UnitTorusDomain →ₗ[ℂ] UnitTorusL2
abbrev Op := UnitTorusOperator

/-- A small scalar perturbation, including the removal of a damping term.
The inverse is constructed by a Neumann series in the algebra of bounded
operators. Both identities on the unbounded domain are verified. -/
theorem small_shift {A B : Hamiltonian} {R : Op} {a : ℂ} {M : ℝ}
    (hR : IsDomainInverse A R) (hAB : ∀ u, B u = A u - a • (u : UnitTorusL2))
    (hr : ‖R‖ ≤ M) (hs : ‖a‖ * M ≤ 1 / 2) :
    ∃ S : Op, IsDomainInverse B S ∧ ‖S‖ ≤ 2*M ∧ ‖S - R‖ ≤ 2 * ‖a‖ * M^2 := by
  let T : Op := 1 - a • R
  have ht : ‖a • R‖ < 1 := by
    exact (norm_smul_le a R).trans_lt
      ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_lt (by linarith))
  have hu : IsUnit T := (Units.oneSub (a • R) ht).isUnit
  have hfact (x : UnitTorusL2) : B ⟨R x,hR.inDomain x⟩ = T x := by
    rw [hAB, hR.apply_inverse]
    rfl
  let S := R * Ring.inverse T
  have hS : IsDomainInverse B S := by
    refine ⟨fun f => hR.inDomain (Ring.inverse T f), ?_, ?_⟩
    · intro f
      change B ⟨R (Ring.inverse T f), hR.inDomain _⟩ = f
      rw [hfact]
      exact congrArg (fun U : Op => U f) (Ring.mul_inverse_cancel T hu)
    · intro u
      have h : B u = T (A u) := by
        rw [← hfact]
        exact congrArg B (Subtype.ext (hR.inverse_apply u).symm)
      rw [h]
      change R ((Ring.inverse T * T) (A u)) = ↑u
      rw [Ring.inverse_mul_cancel T hu]
      exact hR.inverse_apply u
  have hdiff : S - R = (a • R) * S := by
    ext x : 1
    have h := hS.apply_inverse x
    rw [hAB] at h
    have h' := hR.inverse_apply ⟨S x,hS.inDomain x⟩
    rw [sub_eq_iff_eq_add.mp h, map_add, map_smul] at h'
    change S x - R x = a • R (S x)
    exact sub_eq_iff_eq_add'.mpr h'.symm
  have hn : ‖S - R‖ ≤ ‖a‖ * M * ‖S‖ := by
    rw [hdiff]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_smul_le a R).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hb : ‖S‖ ≤ 2 * M := by
    have h := norm_add_le (S - R) R
    rw [sub_add_cancel] at h
    linarith only [h, hr, hn, mul_le_mul_of_nonneg_right hs (norm_nonneg S)]
  refine ⟨S,hS,hb,hn.trans ?_⟩
  have hM := (norm_nonneg _).trans hr
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖a‖ * M)).trans_eq (by ring)

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Comparison of the pushforward laws on a common probability space. -/
def BLBound (P Q : Measure X) (r : ℝ) : Prop :=
  ∀ f : X → ℝ, Continuous f → (∀ z, |f z| ≤ 1) → (∀ z w, |f z - f w| ≤ dist z w) →
    |(∫ z, f z ∂P) - (∫ z, f z ∂Q)| ≤ r

theorem coupling_bound {x y : Ω → X} {bad : Set Ω} {r : ℝ}
    (hx : Measurable x) (hy : Measurable y) (hb : MeasurableSet bad) (hr : 0 ≤ r)
    (hgood : ∀ ω ∉ bad, dist (x ω) (y ω) ≤ r) :
    BLBound (μ.map x) (μ.map y) (r + 2 * μ.real bad) := by
  intro f hf hf1 hl
  have hint {z : Ω → X} (hz : Measurable z) : Integrable (fun ω => f (z ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.measurable.comp hz).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact hf1 _
  have hind : Integrable (bad.indicator (fun _ => (2 : ℝ))) μ :=
    (integrable_const _).indicator hb
  have hpoint (ω : Ω) : ‖f (x ω) - f (y ω)‖ ≤ r + bad.indicator (fun _ => (2 : ℝ)) ω := by
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ bad
    · rw [indicator_of_mem h]
      linarith only [abs_sub (f (x ω)) (f (y ω)), hf1 (x ω), hf1 (y ω), hr]
    · rw [indicator_of_not_mem h, add_zero]
      exact (hl _ _).trans (hgood ω h)
  rw [integral_map hx.aemeasurable hf.aestronglyMeasurable,
    integral_map hy.aemeasurable hf.aestronglyMeasurable,
    ← integral_sub (hint hx) (hint hy), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono ((hint hx).sub (hint hy)).norm ((integrable_const r).add hind) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add (integrable_const r) hind, integral_indicator_const _ hb] at h
  simpa [mul_comm] using h

/-- Damping by the scalar `a` (in the application `a = iσ`). -/
def damp (A : Hamiltonian) (a : ℂ) : Hamiltonian :=
  A - a • (torusFreeDomain 1).subtype

/-- A coupled sample at one cutoff. W is the short-time heat kernel K,
and P is the exterior multiplier in (inverseheat). -/
structure Sample where
  A : Hamiltonian
  B : Hamiltonian
  H : Hamiltonian
  DA : Op
  DB : Op
  DH : Op
  W : Op
  P : Op

/-- Analytic data on a sample away from clipping and the low original
spectrum. Only the original damped resolvent has a size bound here.
The heat identity is needed only if a real inverse of B exists. -/
structure Regular (z : Sample) (a : ℂ) (h M C : ℝ) (F : Op → X) : Prop where
  dampA : IsDomainInverse (damp z.A a) z.DA
  dampB : IsDomainInverse (damp z.B a) z.DB
  dampH : IsDomainInverse (damp z.H a) z.DH
  gap : ‖z.DA‖ ≤ M
  short : ‖z.W‖ ≤ h
  contract : ‖z.P‖ ≤ 1
  heat : ∀ R, IsDomainInverse z.B R → IsDomainInverse z.H (z.W + z.P * R * z.P)
  exterior : ∀ R : Op, dist (F R) (F (z.P * R * z.P)) ≤ C * h * ‖R‖

/-- M is exp(τN), δ is exp(-3τN), h is the squared insertion radius. -/
structure Budget (a : ℂ) (h M δ : ℝ) : Prop where
  large : 1 ≤ M
  positive : 0 < δ
  threshold : δ ≤ M
  damping : ‖a‖ * M ≤ 1 / 10
  damping_loss : ‖a‖ * M^2 ≤ δ
  scale : h * M ≤ δ

/-- Real-axis conclusions for one coupled sample. -/
def Returned (z : Sample) (M δ : ℝ) : Prop :=
  ∃ U V : Op, IsDomainInverse z.A U ∧ IsDomainInverse z.B V ∧
    ‖U‖ + ‖V‖ ≤ 6 * M ∧ ‖U - V‖ ≤ 11 * δ

variable {a : ℂ} {h M C δ : ℝ} {F : Op → X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem return_good {z : Sample} {x : X} (hr : Regular z a h M C F)
    (hx : ∀ U, IsDomainInverse z.A U → x = F U)
    (hb : Budget a h M δ) (hC : 0 ≤ C)
    (hF : ∀ R S, dist (F R) (F S) ≤ C * ‖R-S‖) (hd : ‖z.DA - z.DB‖ ≤ δ) :
    Returned z M δ ∧ dist x (F z.DH) ≤ 66 * C * δ := by
  have remove {A : Hamiltonian} {R : Op} {L : ℝ} (hR : IsDomainInverse (damp A a) R)
      (hm : ‖R‖ ≤ L) (hl : ‖a‖ * L ≤ 1/2) :
      ∃ U : Op, IsDomainInverse A U ∧ ‖U‖ ≤ 2*L ∧ ‖U - R‖ ≤ 2 * ‖a‖ * L^2 := by
    have hh (u : UnitTorusDomain) : A u = damp A a u - (-a) • (u : UnitTorusL2) := by
      change A u = A u - a • (u : UnitTorusL2) - (-a) • (u : UnitTorusL2)
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
    simpa only [norm_neg] using small_shift hR hh hm (by rw [norm_neg]; exact hl)
  obtain ⟨U,hU,hu,hua⟩ := remove hr.dampA hr.gap (by linarith only [hb.damping])
  have hdb : ‖z.DB‖ ≤ 2*M := by
    rw [norm_sub_rev] at hd
    have h := norm_add_le (z.DB - z.DA) z.DA
    rw [sub_add_cancel] at h
    linarith only [hd, hb.threshold, hr.gap, h]
  obtain ⟨V,hV,hv,hvb⟩ := remove hr.dampB hdb (by linarith only [hb.damping])
  have huv : ‖U - V‖ ≤ 11 * δ := by
    rw [norm_sub_rev] at hvb
    linarith only [norm_sub_le_norm_sub_add_norm_sub U z.DA V,
      norm_sub_le_norm_sub_add_norm_sub z.DA z.DB V, hd, hua, hvb, hb.damping_loss]
  refine ⟨⟨U,V,hU,hV,by linarith only [hu,hv],huv⟩, ?_⟩
  let Q := z.P * V * z.P
  let R := z.W + Q
  have hQ : ‖Q‖ ≤ ‖V‖ := by
    have hh := (norm_mul_le z.P V).trans (mul_le_of_le_one_left (norm_nonneg _) hr.contract)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hr.contract).trans hh)
  have hh : h ≤ δ := (le_mul_of_one_le_right ((norm_nonneg _).trans hr.short) hb.large).trans hb.scale
  have hm : ‖R‖ ≤ 5*M := by
    unfold R
    linarith only [norm_add_le z.W Q, hr.short, hh, hb.threshold, hQ, hv]
  obtain ⟨Y,hY,_,hy⟩ := small_shift (hr.heat V hV) (B := damp z.H a) (a := a)
    (fun _ => rfl) hm (by linarith only [hb.damping])
  have hy' : ‖R - z.DH‖ ≤ 50 * δ := by
    rw [hY.unique hr.dampH] at hy
    change ‖z.DH - R‖ ≤ _ at hy
    rw [norm_sub_rev]
    linarith only [hy,hb.damping_loss]
  have hq : ‖Q - R‖ ≤ δ := by
    rw [norm_sub_rev, show R - Q = z.W from add_sub_cancel_right _ _]
    exact hr.short.trans hh
  have hheat : dist (F V) (F Q) ≤ C * (4 * δ) := by
    refine (hr.exterior V).trans ?_
    have hpos := (norm_nonneg _).trans hr.short
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [mul_le_mul_of_nonneg_left hv hpos,hb.scale]
  rw [hx U hU]
  have bound {T S : Op} {r : ℝ} (ht : ‖T-S‖ ≤ r) : dist (F T) (F S) ≤ C * r :=
    (hF T S).trans (mul_le_mul_of_nonneg_left ht hC)
  linarith only [bound huv, hheat, bound hq, bound hy',
    dist_triangle (F U) (F V) (F z.DH), dist_triangle (F V) (F Q) (F z.DH),
    dist_triangle (F Q) (F R) (F z.DH)]

/-- The probability and bounded-test comparison in (realreturn). The set
`bad` contains the clipping exception and the spectral exception for A.
The trace cost dominates the damped difference off that set. -/
theorem realreturn {z : Ω → Sample} {x : Ω → X} {bad : Set Ω} {cost : Ω → ℝ}
    (hb : Budget a h M δ) (hC : 0 ≤ C)
    (hF : ∀ R S, dist (F R) (F S) ≤ C * ‖R-S‖)
    (hx : Measurable x) (hy : Measurable (fun ω => F (z ω).DH))
    (hbad : MeasurableSet bad) (hcost : Measurable cost) (hint : Integrable cost μ)
    (hpos : ∀ ω, 0 ≤ cost ω)
    (hgood : ∀ ω ∉ bad, Regular (z ω) a h M C F ∧
      (∀ U, IsDomainInverse (z ω).A U → x ω = F U) ∧ ‖(z ω).DA - (z ω).DB‖ ≤ cost ω)
    {p q : ℝ} (hp : μ.real bad ≤ p) (hq : (∫ ω, cost ω ∂μ) ≤ δ * q) :
    (∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ p + q ∧ ∀ ω ∉ E, Returned (z ω) M δ) ∧
    BLBound (μ.map x) (μ.map (fun ω => F (z ω).DH)) (66 * C * δ + 2 * (p + q)) := by
  let large := {ω | δ ≤ cost ω}
  let E := bad ∪ large
  have hm : MeasurableSet E := hbad.union (measurableSet_le measurable_const hcost)
  have hl : μ.real large ≤ q := by
    refine le_of_mul_le_mul_left ?_ hb.positive
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hpos) hint δ).trans hq
  have he : μ.real E ≤ p + q := (measureReal_union_le _ _).trans (add_le_add hp hl)
  have h (ω : Ω) (hω : ω ∉ E) :
      Returned (z ω) M δ ∧ dist (x ω) (F (z ω).DH) ≤ 66 * C * δ := by
    obtain ⟨hr,hu,hv⟩ := hgood ω (fun h => hω (Or.inl h))
    exact return_good hr hu hb hC hF (hv.trans (le_of_not_ge (fun h => hω (Or.inr h))))
  refine ⟨⟨E,hm,he,fun ω hω => (h ω hω).1⟩, ?_⟩
  intro f hf hf1 hlip
  have hδ := hb.positive
  exact (coupling_bound (μ := μ) hx hy hm (by positivity : 0 ≤ 66 * C * δ)
    (fun ω hω => (h ω hω).2) f hf hf1 hlip).trans (by linarith only [he])

/-- Parameters of (opreturn), with `t = τᵥ N` and `s = v N`. -/
theorem budget_exp {t s : ℝ} (ht : 0 ≤ t) (hsmall : Real.log 10 ≤ 4 * t) (hs : 2*t ≤ s) :
    Budget (Complex.I * (Real.exp (-5 * t) : ℂ)) (Real.exp (-s)^2)
      (Real.exp t) (Real.exp (-3*t)) := by
  have hn : ‖Complex.I * (Real.exp (-5 * t) : ℂ)‖ = Real.exp (-5*t) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  constructor
  · exact Real.one_le_exp_iff.mpr ht
  · exact Real.exp_pos _
  · exact Real.exp_le_exp.mpr (by linarith)
  · rw [hn, ← Real.exp_add, one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 10),
      ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith
  · rw [hn, pow_two, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Explicit rate in (realBL). The error threshold in Markov's inequality
is exp(-3t), so an exp(-7t/2) expected cost suffices. -/
theorem realreturn_exp {z : Ω → Sample} {x : Ω → X} {bad : Set Ω} {cost : Ω → ℝ}
    {t s D : ℝ} (ht : 0 ≤ t) (hsmall : Real.log 10 ≤ 4 * t) (hs : 2*t ≤ s)
    (hC : 0 ≤ C) (hF : ∀ R S, dist (F R) (F S) ≤ C * ‖R-S‖)
    (hx : Measurable x) (hy : Measurable (fun ω => F (z ω).DH))
    (hbad : MeasurableSet bad) (hcost : Measurable cost) (hint : Integrable cost μ)
    (hpos : ∀ ω, 0 ≤ cost ω)
    (hgood : ∀ ω ∉ bad,
      Regular (z ω) (Complex.I * (Real.exp (-5 * t) : ℂ)) (Real.exp (-s)^2) (Real.exp t) C F ∧
      (∀ U, IsDomainInverse (z ω).A U → x ω = F U) ∧ ‖(z ω).DA - (z ω).DB‖ ≤ cost ω)
    (hp : μ.real bad ≤ D * Real.exp (-t/2))
    (hq : (∫ ω, cost ω ∂μ) ≤ D * Real.exp (-7*t/2)) :
    (∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ 2*D * Real.exp (-t/2) ∧
      ∀ ω ∉ E, Returned (z ω) (Real.exp t) (Real.exp (-3*t))) ∧
    BLBound (μ.map x) (μ.map (fun ω => F (z ω).DH)) ((66*C+4*D) * Real.exp (-t/2)) := by
  have hh : (∫ ω, cost ω ∂μ) ≤ Real.exp (-3*t) * (D * Real.exp (-t/2)) := by
    refine hq.trans_eq ?_
    rw [show -7*t/2 = -3*t + -t/2 by ring,Real.exp_add]
    ring
  obtain ⟨⟨E,hm,he,hr⟩,hl⟩ := realreturn (budget_exp ht hsmall hs) hC hF hx hy hbad
    hcost hint hpos hgood hp hh
  refine ⟨⟨E,hm,by linarith only [he],hr⟩,?_⟩
  intro f hf hf1 hlip
  refine (hl f hf hf1 hlip).trans ?_
  have h := Real.exp_le_exp.mpr (show -3*t ≤ -t/2 by linarith)
  linarith only [mul_le_mul_of_nonneg_left h hC]

end Critical.RealAxis
