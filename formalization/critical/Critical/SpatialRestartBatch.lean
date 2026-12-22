import Critical.SpatialRestartSum

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance spatialRestartBatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 120000


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel

local instance spatialRestartBatchSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartBatchBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

namespace Scan

variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : Scan Ω Γ I A) (a : Fin n → Channel)


/-- Scalar norm majorant for an arbitrary subset of the annular pairs. -/
theorem absolute_batch {ρ : Measure Γ} [IsProbabilityMeasure ρ]
    (d : Stencil Γ I n A) {k : ℕ} (hk : k ≠ 0) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ i t, Even.Bound ν₀ (2*k) (b.G i t) M)
    (S : Finset (I × I)) (hs : S ⊆ d.active) :
    Even.Bound ν₀ (2*k) (fun z => ∫ t, ∑ e ∈ S,
      ‖((b.readings W a).motion W d).term t e z‖ ∂ρ) (annularGain A k*M) := by
  let v := b.readings W a
  let V := v.motion W d
  let D := Real.exp (4*A) * ((M+M)+Even.pairCost k*(M+M))
  have hd : 0 ≤ D := by
    have hh := Even.pairCost_one k
    unfold D
    positivity
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  suffices hh : Even.Bound ((ν₀).prod ρ) (2*k)
      (fun z : (ℕ → Ω) × Γ => ∑ e ∈ S, ‖V.term z.2 e z.1‖) (annularGain A k * M) from hh.avg hp
  refine Even.Bound.sections hp (mul_nonneg (annularGain_nn _ _) hm)
    ?_ ?_
  · exact (Finset.stronglyMeasurable_sum (f:=fun e (z : (ℕ → Ω) × Γ) => ‖V.term z.2 e z.1‖) S
        (fun e _ => (Even.Pieces.measured_term W v d e).norm)).aestronglyMeasurable
  intro t
  have he (p : I × I) (h : p ∈ d.active) : Even.Bound ν₀ (2*k) (V.term t p) D := by
    obtain ⟨r,hr,hi,_⟩ := v.single W d t p h
    let c := -d.weight p.1 p.2/d.denom p.1
    have hc : ‖c‖ ≤ Real.exp (4*A) := by
      rw [Real.norm_eq_abs,show c = -(d.weight p.1 p.2/d.denom p.1) from neg_div _ _,abs_neg]
      exact d.coeff p h
    have hu := b.conditional_even W a d p.1 t hp (hb _ _)
    have hh := Even.pair hk r hr hi hu (d.unit t p h) c
    have hnn : 0 ≤ Even.pairCost k := zero_le_one.trans (Even.pairCost_one k)
    exact hh.mono (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (Even.Bound.uniform_sum hp (T:=fun e z => ‖V.term t e z‖) S
    (fun e h => (he e (hs h)).norm)).mono ?_
  have hN := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card hs)
  refine (mul_le_mul_of_nonneg_right (hN.trans d.count) hd).trans_eq ?_
  unfold D annularGain
  ring

end Scan
end Raw
end Critical.Tangent.Cylindrical
