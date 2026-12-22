import Critical.OuterChaosBase
import Critical.StayTrace

/-!
# Fourier approximation for the Gaussian multiplication estimate

The scalar approximation criterion records almost sure convergence and
convergence of second moments. It therefore applies to dominated limits
as well as to subsequences of mean square approximations. The two limit
passages below use Fatou's lemma first for a fixed set of modes and then
for an exhaustion of the Fourier basis.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def ClosedScalar (X : Ω → ℂ) : Prop :=
  ∃ F : ℕ → Ω → ℂ, (∀ n, F n ∈ chaos W) ∧
    (∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n => F n x) atTop (𝓝 (X x))) ∧
    Tendsto (fun n => ∫ x, ‖F n x‖^2 ∂(P : Measure Ω)) atTop
      (𝓝 (∫ x, ‖X x‖^2 ∂(P : Measure Ω)))

def ClosedChaos (U : Ω → UnitTorusL2) : Prop :=
  ∀ k, ClosedScalar W (fun x => (torusOperatorFourierBasis 1).repr (U x) k)

variable {W} {X Y : Ω → ℂ}

theorem ClosedScalar.of_ae (hy : Y ∈ chaos W) (he : X =ᵐ[(P : Measure Ω)] Y) :
    ClosedScalar W X := by
  refine ⟨fun _ => Y,fun _ => hy,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    exact tendsto_const_nhds
  · have h : (∫ x, ‖X x‖^2 ∂(P : Measure Ω)) = ∫ x, ‖Y x‖^2 ∂(P : Measure Ω) :=
      integral_congr_ae (he.fun_comp (fun z => ‖z‖^2))
    rw [h]
    exact tendsto_const_nhds

theorem ClosedScalar.of_dominated {F : ℕ → Ω → ℂ} {D : Ω → ℝ}
    (hy : ∀ n, F n ∈ chaos W)
    (hs : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n => F n x) atTop (𝓝 (X x)))
    (hi : Integrable D (P : Measure Ω))
    (hb : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ‖F n x‖^2 ≤ D x) :
    ClosedScalar W X := by
  refine ⟨F,hy,hs,tendsto_integral_of_dominated_convergence D
    (fun n => ((chaos_measurable W (hy n)).norm.pow_const 2).aestronglyMeasurable)
      hi (fun n => ?_) ?_⟩
  · filter_upwards [hb n] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  · exact hs.mono fun _ h => h.norm.pow 2

theorem ClosedScalar.smul (h : ClosedScalar W X) (z : ℂ) :
    ClosedScalar W (fun x => z * X x) := by
  obtain ⟨F,hF,hs,hm⟩ := h
  refine ⟨fun n x => z * F n x,fun n => (chaos W).smul_mem z (hF n),
    hs.mono (fun _ hx => tendsto_const_nhds.mul hx),?_⟩
  simp_rw [norm_mul,mul_pow,integral_const_mul]
  exact tendsto_const_nhds.mul hm

theorem ClosedScalar.aestronglyMeasurable (h : ClosedScalar W X) :
    AEStronglyMeasurable X (P : Measure Ω) := by
  obtain ⟨F,hF,hs,_⟩ := h
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (chaos_measurable W (hF n)).aestronglyMeasurable) hs

private theorem second_limit {μ : Measure Ω} {U : ℕ → Ω → UnitTorusL2}
    {V : Ω → UnitTorusL2} {C : ℕ → ℝ} {D : ℝ} (hi : ∀ n, Stay.Second μ (U n) (C n))
    (hs : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (V x)))
    (hc : Tendsto C atTop (𝓝 D)) : Stay.Second μ V D := by
  have hd : 0 ≤ D := ge_of_tendsto hc (.of_forall fun n =>
    (integral_nonneg (fun _ => sq_nonneg _)).trans (hi n).bound)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖U n x‖^2) atTop (𝓝 (‖V x‖^2)) :=
    hs.mono fun _ hx => hx.norm.pow 2
  have hm : AEStronglyMeasurable (fun x => ‖V x‖^2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).integrable.aestronglyMeasurable) ht
  have hu : (∫⁻ x, ENNReal.ofReal (‖V x‖^2) ∂μ) ≤ ENNReal.ofReal D := by
    have he : (fun x => ENNReal.ofReal (‖V x‖^2)) =ᵐ[μ]
        (fun x => liminf (fun n => ENNReal.ofReal (‖U n x‖^2)) atTop) :=
      ht.mono fun _ hx => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).integrable.aemeasurable.ennreal_ofReal)).trans ?_
    have hlim : Tendsto (fun n => ENNReal.ofReal (C n)) atTop (𝓝 (ENNReal.ofReal D)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
    refine le_trans ?_ hlim.liminf_eq.le
    refine liminf_le_liminf (.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).integrable (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hi n).bound
  have hz : Integrable (fun x => ‖V x‖^2) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu

/-- A mean square operator bound on finite chaos polynomials in the
Fourier basis extends to every vector satisfying the coordinate criterion.
Only pointwise continuity of the operators is used in taking the limits. -/
theorem ClosedChaos.transfer {U : Ω → UnitTorusL2} {B C : ℝ}
    (h : ClosedChaos W U) (hb : Stay.Second (P : Measure Ω) U B)
    (T : Ω → UnitTorusOperator) (hc : 0 ≤ C)
    (hfin : ∀ (t : Finset (Grid 4)) (Y : Grid 4 → Ω → ℂ), (∀ k, Y k ∈ chaos W) →
      Stay.Second (P : Measure Ω) (fun x => T x (∑ k ∈ t, Y k x • torusOperatorMode 1 k))
        (C * ∑ k ∈ t, ∫ x, ‖Y k x‖^2 ∂(P : Measure Ω))) :
    Stay.Second (P : Measure Ω) (fun x => T x (U x)) (C * B) := by
  let Z (k : Grid 4) (x : Ω) := (torusOperatorFourierBasis 1).repr (U x) k
  have hz (k) : ClosedScalar W (Z k) := h k
  have hi (k) : Integrable (fun x => ‖Z k x‖^2) (P : Measure Ω) := by
    refine hb.integrable.mono'
      ((hz k).aestronglyMeasurable.aemeasurable.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((torusOperatorFourierBasis 1).repr (U x)) k).trans_eq
        ((torusOperatorFourierBasis 1).repr.norm_map (U x))
  have hsum (t : Finset (Grid 4)) :
      (∑ k ∈ t, ∫ x, ‖Z k x‖^2 ∂(P : Measure Ω)) ≤ B := by
    rw [← integral_finset_sum t (fun k _ => hi k)]
    refine (integral_mono (integrable_finset_sum t (fun k _ => hi k))
      hb.integrable (fun x => ?_)).trans hb.bound
    simp only [Z,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    exact (torusOperatorMode_orthonormal 1).sum_inner_products_le _
  unfold ClosedScalar at hz
  choose F hF hs hm using hz
  let V (t : Finset (Grid 4)) (x : Ω) := T x (∑ k ∈ t, Z k x • torusOperatorMode 1 k)
  have hV (t) : Stay.Second (P : Measure Ω) (V t) (C * B) := by
    have hv : Stay.Second (P : Measure Ω) (V t)
        (C * ∑ k ∈ t, ∫ x, ‖Z k x‖^2 ∂(P : Measure Ω)) := by
      refine second_limit (fun n => hfin t (fun k => F k n) (fun k => hF k n))
        ?_ (tendsto_const_nhds.mul (tendsto_finset_sum t (fun k _ => hm k)))
      filter_upwards [ae_all_iff.mpr hs] with x hx
      exact ((T x).continuous.tendsto _).comp
        (tendsto_finset_sum t fun k _ => (hx k).smul tendsto_const_nhds)
    exact ⟨hv.integrable,hv.bound.trans (mul_le_mul_of_nonneg_left (hsum t) hc)⟩
  obtain ⟨v,hv⟩ := (atTop : Filter (Finset (Grid 4))).exists_seq_tendsto
  refine second_limit (fun n => hV (v n)) (.of_forall fun x => ?_) tendsto_const_nhds
  have hU : HasSum (fun k => Z k x • torusOperatorMode 1 k) (U x) := by
    simpa only [Z,torusOperatorFourierBasis_apply] using
      (torusOperatorFourierBasis 1).hasSum_repr (U x)
  exact ((T x).continuous.tendsto _).comp (hU.comp hv)

end Critical.Trajectory.FirstContact.Outer
