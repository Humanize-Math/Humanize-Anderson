import FixedMass.ScreeningPhysicalPartition

/-! A real, smooth square partition on the four-dimensional unit torus.
The finite enumeration preserves the uniform metric and jet estimates. -/
noncomputable section
namespace Critical.Shield
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure Partition (w C : ℝ) where
  n : ℕ
  center : Fin n → UnitTorus
  χ : Fin n → C(UnitTorus, ℂ)
  smooth : ∀ j, ContDiff ℝ ∞ (fun x => χ j (torusProjection4 1 x))
  real : ∀ j x, conj (χ j x) = χ j x
  part : ∀ x, ∑ j, χ j x ^ 2 = 1
  supp : ∀ j, tsupport (χ j : UnitTorus → ℂ) ⊆ Metric.closedBall (center j) (w/8)
  variation : ∀ x y, ∑ j, ‖χ j x - χ j y‖ ^ 2 ≤ (C / w ^ 2) * dist x y ^ 2
  jet : ∀ x, ∑ j, ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2 ≤ 4 * (C / w ^ 2)
  nonneg : 0 ≤ C

theorem partition : ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → Nonempty (Partition w C) := by
  obtain ⟨C,hC,h⟩ := exists_physicalScreeningSquarePartition
  refine ⟨C,hC,?_⟩
  intro w hw h₁
  obtain ⟨N,χ,hχ,hr,hp,hs,hv,hj⟩ := h hw h₁
  let n := Fintype.card (Fin 4 → Fin N)
  let e : Fin n ≃ (Fin 4 → Fin N) := (Fintype.equivFin _).symm
  refine ⟨⟨n,fun j => unitScreeningGridCentre N (e j),fun j => χ (e j),
    fun j => hχ (e j),fun j => hr (e j),?_,fun j => hs (e j),?_,?_,hC⟩⟩
  · intro x
    exact (e.sum_comp (fun j => χ j x ^ 2)).trans (hp x)
  · intro x y
    exact (e.sum_comp (fun j => ‖χ j x - χ j y‖ ^ 2)).trans_le (hv x y)
  · intro x
    exact (e.sum_comp (fun j => ∑ i : Fin 4, ‖unitCutoffJet (χ j) i 1 x‖ ^ 2)).trans_le
      (hj x)

namespace Partition
variable {w C : ℝ} (p : Partition w C)

def θ (j : Fin p.n) (x : UnitTorus) : ℝ := (p.χ j x).re

theorem ofReal_θ (j : Fin p.n) (x : UnitTorus) : (p.θ j x : ℂ) = p.χ j x :=
  Complex.conj_eq_iff_re.mp (p.real j x)

theorem cutoff (j : Fin p.n) : Measurable (p.θ j) :=
  Complex.continuous_re.measurable.comp (p.χ j).continuous.measurable

theorem square (x : UnitTorus) : ∑ j, p.θ j x ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, p.ofReal_θ, Complex.ofReal_one]
    using p.part x

theorem differences (x y : UnitTorus) :
    ∑ j, (p.θ j x - p.θ j y)^2 ≤ (C / w^2) * dist x y ^ 2 := by
  refine le_trans (le_of_eq ?_) (p.variation x y)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← p.ofReal_θ j x, ← p.ofReal_θ j y, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

def localize (j : Fin p.n) (f : UnitTorusDomain) : UnitTorusDomain :=
  unitDomainCutoff (p.χ j) (p.smooth j) f

theorem localized (f : UnitTorusDomain) (j : Fin p.n) :
    ∀ᵐ x ∂(volume : Measure UnitTorus),
      (p.localize j f : UnitTorusL2) x = (p.θ j x : ℂ)*(f : UnitTorusL2) x := by
  unfold localize
  rw [unitDomainCutoff_coe]
  simpa only [p.ofReal_θ] using torusMultiplication_coe (p.χ j) (f : UnitTorusL2)

end Partition
end Critical.Shield

