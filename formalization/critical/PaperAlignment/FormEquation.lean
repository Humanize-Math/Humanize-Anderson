import PaperAlignment.FormOrder

/-! The form inverse solves the distributional equation. Uniqueness in
the L² ∩ L⁴ class yields the first equality if no added potential survives. -/
noncomputable section
namespace Critical.Form
open FixedMass PAM4D MeasureTheory
open scoped InnerProductSpace Topology ContDiff
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2400

variable {s : ℝ} {hs : 0 < s} {h : H}

def testD (k : RareWeakPDETest) (i : Fin 4) : H :=
  (der_mem k.smooth k.compact i).toLp _

theorem test_grad (k : RareWeakPDETest) :
    hasWeakGradient4 k.asLp (fun i => testD k i) := by
  intro i f hf hc
  refine Eq.trans ?_ ((hasWeakGradient4_of_contDiff_compactSupport k.smooth k.compact i f hf hc).trans ?_)
  · apply integral_congr_ae
    filter_upwards [(k.smooth.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) k.compact).coeFn_toLp] with x hx
    exact congrArg (fun y : ℝ => y * fderiv ℝ f x (Pi.single i 1)) hx
  · congr 1
    apply integral_congr_ae
    filter_upwards [(der_mem k.smooth k.compact i).coeFn_toLp] with x hx
    exact congrArg (fun y : ℝ => y * f x) hx.symm

def test (k : RareWeakPDETest) : V := sectionOf k.asLp (testD k) (test_grad k)

theorem by_parts (u : V) (k : RareWeakPDETest) :
    (∫ x, value u x * k.negativeLaplacian x) =
      ∑ i, ⟪grad i u,grad i (test k)⟫_ℝ := by
  have sm (i) : ContDiff ℝ ∞ (Der i k.value) :=
    rareDirectionalDerivative_contDiff k.smooth _
  have cs (i) : HasCompactSupport (Der i k.value) := k.compact.fderiv_apply (𝕜 := ℝ) _
  have hi (i) : Integrable (fun x => value u x * Der i (Der i k.value) x) :=
    (Lp.memLp (value u)).integrable_mul (der_mem (sm i) (cs i) i)
  rw [← rareStrongNegLaplacian_eq_test]
  change (∫ x, value u x * (-∑ i, Der i (Der i k.value) x)) = _
  simp_rw [mul_neg, Finset.mul_sum, integral_neg, integral_finset_sum _ (fun i _ => hi i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ := weak u i (Der i k.value) (sm i) (cs i)
  change (∫ x, value u x * Der i (Der i k.value) x) =
    -(∫ x, grad i u x * Der i k.value x) at h₁
  rw [h₁,neg_neg,rareL2_test_pairing (grad i u) (der_mem k.smooth k.compact i)]
  exact real_inner_comm _ _

def rhs (hs : 0 < s) (h f u : H) (x : X) :=
  (f - rareEuclideanCorrection hs u : H) x + h x * u x

theorem test_pair (u : H) (k : RareWeakPDETest) :
    (∫ x, u x * k.value x) = ⟪u,k.asLp⟫_ℝ := by
  rw [rareL2_test_pairing u (k.smooth.continuous.memLp_of_hasCompactSupport k.compact)]
  exact real_inner_comm _ _

theorem test_integrable (h f u : H) (k : RareWeakPDETest) :
    Integrable (fun x => rhs hs h f u x * k.value x) := by
  simp only [rhs,add_mul]
  exact ((Lp.memLp _).integrable_mul (k.smooth.continuous.memLp_of_hasCompactSupport
    (p := 2) k.compact)).add
    (integrable_mul_rareWeakPDETest k ((Lp.memLp h).integrable_mul (Lp.memLp u)))

theorem inverse_eqn {P : Op} (hp : IsInverse hs h P) (f : H) :
    hasWeakNegativeLaplacian4 (P f) (rhs hs h f (P f)) := by
  obtain ⟨U,hU,rfl⟩ := hp
  intro k
  let u := U f
  change (∫ x, value u x * k.negativeLaplacian x) = ∫ x, rhs hs h f (value u) x * k.value x
  have hw : raw hs h u (test k) = ⟪f,k.asLp⟫_ℝ := hU f (test k)
  have he : potential h u (test k) = ∫ x, (h x * value u x) * k.value x := by
    apply integral_congr_ae
    have hc : ⇑(value (test k)) =ᵐ[(volume : Measure X)] k.value :=
      (k.smooth.continuous.memLp_of_hasCompactSupport k.compact).coeFn_toLp
    filter_upwards [hc] with x hx
    rw [hx,mul_assoc]
  rw [raw,he,rareEuclideanCorrection_inner_symmetric hs,
    show value (test k) = k.asLp from rfl] at hw
  rw [by_parts]
  simp only [rhs,add_mul]
  have hi : Integrable (fun x => (f - rareEuclideanCorrection hs (value u) : H) x * k.value x) :=
    (Lp.memLp _).integrable_mul (k.smooth.continuous.memLp_of_hasCompactSupport (p := 2) k.compact)
  have hj : Integrable (fun x => h x * value u x * k.value x) :=
    integrable_mul_rareWeakPDETest k ((Lp.memLp h).integrable_mul (Lp.memLp (value u)))
  rw [integral_add hi hj,test_pair,inner_sub_left]
  linarith only [hw]

end Critical.Form