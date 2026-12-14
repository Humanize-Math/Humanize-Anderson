import FixedMass.PhysicalHeatKernelForm
import FixedMass.ScaleResolvent

/-! Heat probes belong to the common Fourier domain. Their free
generator can be approximated in (L^2) by a positive-time difference,
with an explicit estimate uniform in the spatial probe centre. -/

open PAM4D

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

private theorem mul_exp_neg_mul_le_inv {s q : ℝ} (hs : 0 < s) :
    q * Real.exp (-(s*q)) ≤ 1/s := by
  have h := Real.add_one_le_exp (s*q)
  apply (le_div_iff₀ hs).mpr
  rw [show q * Real.exp (-(s*q)) * s = (s*q) * Real.exp (-(s*q)) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (by linarith)

private theorem one_sub_exp_neg_div_error {h q : ℝ} (hh : 0 < h) (hq : 0 ≤ q) :
    0 ≤ q - (1 - Real.exp (-(h*q))) / h ∧
      q - (1 - Real.exp (-(h*q))) / h ≤ h*q^2 := by
  let a := h*q
  have ha : 0 ≤ a := mul_nonneg hh.le hq
  have h₁ : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have h₂ : Real.exp (-a) ≤ (1+a)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (by linarith [Real.add_one_le_exp a])
  have h₃ : a - (1 - Real.exp (-a)) ≤ a^2 := by
    have hp : 0 < 1+a := by positivity
    have heq : a - (1 - (1+a)⁻¹) = a^2 / (1+a) := by
      field_simp [hp.ne']
      ring
    calc
      _ ≤ a - (1 - (1+a)⁻¹) := by linarith
      _ = a^2 / (1+a) := heq
      _ ≤ a^2 := div_le_self (sq_nonneg _) (by linarith)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa only [a,mul_comm] using h₁))
  · apply (le_of_mul_le_mul_right _ hh)
    rw [sub_mul,div_mul_cancel₀ _ hh.ne',
      show q*h = a by dsimp only [a]; ring,
      show h*q^2*h = a^2 by dsimp only [a]; ring]
    exact h₃

private def heatFrequency (k : Grid 4) : ℝ := squareSum (periodicFrequency 1 k)

private theorem heatFrequency_nonneg (k : Grid 4) : 0 ≤ heatFrequency k := by
  unfold heatFrequency squareSum
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem physicalHeatVector_half {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    torusFourierHeat (t/2) (half_pos ht).le (physicalHeatVector (half_pos ht) x) =
      physicalHeatVector ht x := by
  convert physicalHeatVector_add (half_pos ht) (half_pos ht) x using 1
  ring

theorem physicalHeatVector_mem_domain {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    physicalHeatVector ht x ∈ UnitTorusDomain := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  let a (k : Grid 4) := ((1 + heatFrequency k:ℝ):ℂ) * torusHeatSymbol 1 s k
  have hB (k : Grid 4) : ‖a k‖ ≤ 1 + 1/s := by
    have hq := heatFrequency_nonneg k
    dsimp only [a,torusHeatSymbol]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_exp,
      Complex.neg_re,Complex.ofReal_re]
    change (1+heatFrequency k) * Real.exp (-(s*heatFrequency k)) ≤ _
    rw [add_mul,one_mul]
    exact add_le_add (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hq)))
      (mul_exp_neg_mul_le_inv hs)
  let L : UnitTorusOperator := torusFourierMultiplier a (by positivity) hB
  have hEq : bareGreen 1 zero_lt_one (L (physicalHeatVector hs x)) = physicalHeatVector ht x := by
    rw [← physicalHeatVector_half ht x]
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [bareGreen,torusFreeResolvent_repr,torusFourierHeat_repr]
    have hM : (1 + heatFrequency k : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos_of_pos_of_nonneg zero_lt_one (heatFrequency_nonneg k)).ne'
    simp only [L,torusFourierMultiplier_repr,a,torusFreeResolventSymbol, one_div]
    change (1 + (heatFrequency k : ℂ))⁻¹ *
      (((1 + heatFrequency k : ℝ) : ℂ) * torusHeatSymbol 1 s k *
        (torusOperatorFourierBasis 1).repr (physicalHeatVector hs x) k) = _
    push_cast
    field_simp [hM]
    dsimp only [s]
    ring
  rw [← hEq]
  exact (bareGreen_isDomainInverse 1 zero_lt_one).inDomain _

def physicalHeatDomain {t : ℝ} (ht : 0 < t) (x : UnitTorus) : UnitTorusDomain :=
  ⟨physicalHeatVector ht x, physicalHeatVector_mem_domain ht x⟩

def physicalHeatDifference {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (x : UnitTorus) : UnitTorusL2 :=
  (h⁻¹ : ℂ) • (physicalHeatVector ht x - physicalHeatVector (add_pos hh ht) x)

theorem norm_bareDomainOperator_physicalHeatDomain_sub_difference {t h m : ℝ}
    (ht : 0 < t) (hh : 0 < h) (x : UnitTorus) :
    ‖bareDomainOperator m (physicalHeatDomain ht x) -
        ((m : ℂ) • physicalHeatVector ht x + physicalHeatDifference ht hh x)‖ ≤
      (16*h/t^2) * ‖physicalHeatVector (half_pos ht) x‖ := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  let H := physicalHeatVector hs x
  let a (k : Grid 4) :=
    ((heatFrequency k - (1 - Real.exp (-(h*heatFrequency k))) / h : ℝ):ℂ) *
      torusHeatSymbol 1 s k
  have hB (k : Grid 4) : ‖a k‖ ≤ 16*h/t^2 := by
    let q := heatFrequency k
    have hq : 0 ≤ q := heatFrequency_nonneg k
    obtain ⟨h0,h1⟩ := one_sub_exp_neg_div_error hh hq
    have hqE : 0 ≤ q * Real.exp (-((s/2)*q)) := by positivity
    have hqE' := mul_exp_neg_mul_le_inv (q := q) (half_pos hs)
    have hq₂ := pow_le_pow_left₀ hqE hqE' 2
    have hExp : q^2 * Real.exp (-(s*q)) ≤ 16/t^2 := by
      convert hq₂ using 1
      · rw [mul_pow,← Real.exp_nat_mul]
        congr 2
        ring
      · dsimp only [s]
        field_simp [ht.ne']
        ring
    simp only [a,norm_mul,Complex.norm_real,torusHeatSymbol,
      Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
    change ‖q - (1 - Real.exp (-(h*q))) / h‖ * Real.exp (-(s*q)) ≤ _
    rw [Real.norm_of_nonneg h0]
    calc
      _ ≤ (h*q^2) * Real.exp (-(s*q)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = h * (q^2 * Real.exp (-(s*q))) := by ring
      _ ≤ h * (16/t^2) := mul_le_mul_of_nonneg_left hExp hh.le
      _ = _ := by ring
  let L : UnitTorusOperator := torusFourierMultiplier a (by positivity) hB
  have hL : bareDomainOperator m (physicalHeatDomain ht x) -
        ((m : ℂ) • physicalHeatVector ht x + physicalHeatDifference ht hh x) = L H := by
    let e := (torusOperatorFourierBasis 1).repr
    apply e.injective
    ext k
    change e (_ - _) k = e (L H) k
    simp only [map_sub,map_add,map_smul,lp.coeFn_sub,lp.coeFn_add,lp.coeFn_smul,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,physicalHeatDifference]
    rw [show e (bareDomainOperator m (physicalHeatDomain ht x)) k =
      (massiveFrequency m k : ℂ) * e (physicalHeatVector ht x) k from
        bareDomainOperator_repr _ _ _, ← physicalHeatVector_add hh ht x,
      show e (torusFourierHeat h hh.le (physicalHeatVector ht x)) k =
        torusHeatSymbol 1 h k * e (physicalHeatVector ht x) k from torusFourierHeat_repr _ _ _ _]
    rw [← physicalHeatVector_half ht x]
    simp only [e,L,torusFourierHeat_repr,torusFourierMultiplier_repr,a,
      massiveFrequency,torusHeatSymbol,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_inv]
    change _ = _ * (torusOperatorFourierBasis 1).repr H k
    dsimp only [heatFrequency,H,s]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hL]
  exact (L.le_opNorm H).trans (mul_le_mul_of_nonneg_right (torusFourierMultiplier_norm_le a _ hB) (norm_nonneg _))

def regularizedHeatDifference (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (x : UnitTorus) : UnitTorusL2 :=
  (m : ℂ) • physicalHeatVector ht x + physicalHeatDifference ht hh x +
    freeCorrection m τ hm hτ (physicalHeatVector ht x)

theorem norm_regularizedFree_physicalHeatDomain_sub_difference
    {m τ t h : ℝ} (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t) (hh : 0 < h) (x : UnitTorus) :
    ‖regularizedFree m τ hm hτ (physicalHeatDomain ht x) -
        regularizedHeatDifference m τ hm hτ ht hh x‖ ≤
      (16*h/t^2) * ‖physicalHeatVector (half_pos ht) x‖ := by
  change ‖(bareDomainOperator m (physicalHeatDomain ht x) +
      freeCorrection m τ hm hτ (physicalHeatVector ht x)) -
    (((m : ℂ) • physicalHeatVector ht x + physicalHeatDifference ht hh x) +
      freeCorrection m τ hm hτ (physicalHeatVector ht x))‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact norm_bareDomainOperator_physicalHeatDomain_sub_difference ht hh x

end FixedMass
