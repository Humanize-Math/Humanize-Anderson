import Critical.ScalarAverage
import Critical.DampingCharge

/-! Scale a single Bernoulli level and its true overlap measure,
leaving the refreshed law and the activation events unchanged. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {n : ℕ} {w : Fin n → ℝ} {a e Z c t v : ℝ} {F : Cells.Mask n → ℝ}
    {Δ D : Fin n → Cells.Mask n → ℝ}

def TraceOverlap.times (b : TraceOverlap w Z c) (hv : 0 ≤ v) :
    TraceOverlap (fun i => v*w i) Z (v*c) :=
  { b with
    A := v*b.A
    coeff := ⟨b.coeff.1,b.coeff.2.1,b.coeff.2.2.1,mul_nonneg hv b.coeff.2.2.2⟩
    local_cost := fun i => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (b.local_cost i) hv
    budget := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left b.budget hv }

def SiteEstimate.times (b : SiteEstimate F Δ t a e) (hv : 0 < v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (he : ∀ i, 0 ≤ b.err i)
    (hh : ∀ i x, 0 ≤ D i x ∧ D i x ≤ v*Δ i x) :
    SiteEstimate F D t (v*a) (v*e) := by
  letI := b.mΩ
  letI := b.mT
  refine { b with
    w := fun i z => v*b.w i z
    err := fun i => v*b.err i
    c := v*b.c
    weight_measurable := fun i => measurable_const.mul (b.weight_measurable i)
    weight_integrable := fun i => (b.weight_integrable i).const_mul v
    weight_nonneg := fun i z => mul_nonneg hv.le (b.weight_nonneg i z)
    geometry := fun z => (b.geometry z).times hv.le
    single := ?_
    relative := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b.relative hv.le
    additive := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left b.additive hv.le }
  intro i
  simp_rw [mul_left_comm _ v,integral_const_mul]
  refine (b.single i).some.dominated ?_ hv ?_ (he i)
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (Cells.weight_nonneg x ht) (hh i x).1
  unfold Cells.mean
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    rw [mul_left_comm v]
    exact mul_le_mul_of_nonneg_left (hh i x).2 (Cells.weight_nonneg x ht)

end Critical
