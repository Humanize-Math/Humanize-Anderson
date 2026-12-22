import Critical.ShortSlots
import Critical.ShortPermutation
import Critical.ShortFeatures

/-! Connected contractions on a common endpoint space. The two
cross pairings are both computed by Fubini, without symmetry or a
factorization hypothesis for the random kernel. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]

namespace Density

def direct (r : Density μ ν) (p : (E × E) × (E × E)) :=
  r.moment₂ (p.1.1,p.2.1) * r.moment₂ (p.1.2,p.2.2)

def exchanged (r : Density μ ν) (p : (E × E) × (E × E)) :=
  r.moment₂ (p.1.1,p.2.2) * r.moment₂ (p.1.2,p.2.1)

def connected (r : Density μ ν) (p : (E × E) × (E × E)) :=
  r.moment₄ p - slotProd r.moment₂ r.moment₂ p - r.direct p - r.exchanged p

theorem connected_int (r : Density μ ν) :
    Integrable r.connected ((ν.prod ν).prod (ν.prod ν)) :=
  (((r.mean_four.sub (r.mean_two.mul_prod r.mean_two)).sub
    (pair_direct_integrable r.mean_two)).sub (pair_exchange_integrable r.mean_two))

theorem third_moment (r : Density μ ν) {A : E → ℝ} (ha : Slot A) :
    (∫ x, r.raw A x ^ 3 ∂μ) =
      ∫ p, slotProd (slotProd A A) A p * r.moment₃ p ∂(ν.prod ν).prod ν := by
  simp_rw [pow_succ _ 2,sq,r.mul_raw]
  exact r.pair_raw (ha.prod ha) ha

end Density

namespace Features
variable {d : Random Ω} {r : Density μ ν} (h : Features d r)

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] in
theorem test_A : Slot h.A := ⟨h.A_meas,h.A_bound⟩

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] in
theorem test_R : Slot h.R := ⟨h.R_meas,h.R_bound⟩

omit [IsProbabilityMeasure μ] [IsFiniteMeasure ν] in
theorem test_L : Slot h.L := ⟨h.L_meas,h.L_bound⟩

omit [IsFiniteMeasure ν] in
theorem center_raw (x : Ω) : Third.center μ d.X x = r.raw h.A x := by
  rw [h.center,Density.raw]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem cubic_eq :
    d.cubic μ = ∫ p, slotProd (slotProd h.A h.A) h.A p * r.moment₃ p ∂(ν.prod ν).prod ν := by
  have he : Third.center μ d.X = r.raw h.A := funext h.center_raw
  rw [Random.cubic,he]
  exact r.third_moment h.test_A

theorem linear_eq (hc : ∀ᵐ y ∂ν, (∫ x, r.w x y ∂μ) = 0) :
    d.mixed μ (d.linear μ) =
      ∫ p, slotProd (slotProd h.A h.A) h.L p * r.moment₃ p ∂(ν.prod ν).prod ν := by
  have hh : d.linear μ = r.raw h.L := funext h.linear
  have hz : (∫ x, d.linear μ x ∂μ) = 0 := by
    obtain ⟨_,hb⟩ := h.L_bound
    rw [hh]
    refine (r.swap h.L h.L_meas hb).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [hc] with y hy
    simp only [hy,mul_zero, Pi.zero_apply]
  have hl (x) : Third.center μ (d.linear μ) x = r.raw h.L x := by
    rw [Third.center,hz,sub_zero,hh]
  have he (x) : Third.center μ d.X x ^ 2 = r.pair (slotProd h.A h.A) x := by
    rw [sq,← r.mul_raw]
    exact congrArg (fun z : ℝ => z*z) (h.center_raw x)
  simp only [Random.mixed,hl,he]
  exact r.pair_raw (h.test_A.prod h.test_A) h.test_L

theorem connected_eq :
    d.connected μ = ∫ p, slotProd (slotProd h.A h.A) h.R p * r.connected p
        ∂(ν.prod ν).prod (ν.prod ν) := by
  let m := (ν.prod ν).prod (ν.prod ν)
  let F := slotProd (slotProd h.A h.A) h.R
  have hh : d.square μ = r.pair h.R := funext h.square
  have he (x) : Third.center μ d.X x ^ 2 = r.pair (slotProd h.A h.A) x := by
    rw [sq,← r.mul_raw]
    exact congrArg (fun z : ℝ => z*z) (h.center_raw x)
  have ht := r.covariance_pair (h.test_A.prod h.test_A) h.test_R
  have hc : d.mixed μ (d.square μ) =
      ∫ p, F p * (r.moment₄ p - slotProd r.moment₂ r.moment₂ p) ∂m := by
    rw [hh,Random.mixed]
    simp_rw [he]
    exact ht
  obtain ⟨_,hA⟩ := h.A_bound
  obtain ⟨_,hR⟩ := h.R_bound
  have hc₂ : Integrable r.moment₂ (ν.prod ν) := r.mean_two
  have hp := pair_direct h.A_meas h.R_meas hA hR hc₂ h.B_eq
  have hq := pair_exchange h.A_meas h.R_meas hA hR hc₂ h.B_eq
  have h₁ : d.form (d.cov μ) (d.cov μ) = ∫ p, F p * r.direct p ∂m :=
    h.covariance.trans hp.2.2
  have h₂ : d.form (d.cov μ) (d.cov μ) = ∫ p, F p * r.exchanged p ∂m :=
    h.covariance.trans hq.2.2
  have hf : Slot F := (h.test_A.prod h.test_A).prod h.test_R
  have hi : Integrable (fun p => F p * (r.moment₄ p - slotProd r.moment₂ r.moment₂ p)) m :=
    hf.int (r.mean_four.sub (hc₂.mul_prod hc₂))
  have ij : Integrable (fun p => F p * r.direct p) m := hp.2.1
  have ik : Integrable (fun p => F p * r.exchanged p) m := hq.2.1
  rw [Random.connected,hc,two_mul]
  change _ = ∫ p, F p * (r.moment₄ p - slotProd r.moment₂ r.moment₂ p - r.direct p - r.exchanged p) ∂m
  simp_rw [mul_sub (F _) (_ - _) (r.exchanged _),mul_sub (F _) (_ - _) (r.direct _)]
  erw [integral_sub (hi.sub ij) ik,integral_sub hi ij,← h₁,← h₂]
  ring

end Features
end Critical.ShortTest
