import Critical.TangentSlotNearPrimitive
import Critical.AnnulusBallScan
import Critical.AnnulusBallEnvelope
import Critical.AnnulusEvenAverage

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance slotNearAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000

open Metric

open Channel
variable {n : ℕ}

namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

open scoped Classical
variable {K L j : ℕ} {A R : ℝ} {m : Fin K → ℕ} {level : Fin K → ℕ}
    {r : ℝ} {den : Fin K → ℝ} {hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance slotNearAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 120000

theorem linear_average (h : Prepared m L A R)
    (b : Raw.Scan Ω UnitTorus (Tag m L) A) {c : Fin j → Channel} (a : Fin (n+1) → Channel)
    (hr : 0 < r) (ha : R+2*L+1 ≤ r/2)
    (hw : ∀ i u, (i:Fin j).val ≤ level u → (c i).ε*(c i).φ.radius ≤ r/2/m u)
    {k : ℕ} (hk : k ≠ 0) {M D : ℝ} (hm : 0 ≤ M) (hD : 0 ≤ D)
    (hb : ∀ i t, Even.Bound ν₀ (2*k) (b.G i t) M)
    (hc : ∀ i, |mass L / den i| ≤ D)
    {ρ : Measure UnitTorus} [IsProbabilityMeasure ρ] (hA : 1 ≤ A) :
    let d := (h.pairs level den hd).stencil n
    let V := (b.readings W a).motion W d
    Even.Bound ν₀ (2*k) (fun z => push n c (V.average ρ z))
      ((volumePrice K L r * ‖push n c‖) *
        (Real.exp (8*A/(2*k)) * (D * ((M+M)+Even.linearPair k*(M+M))))) := by
  let d := (h.pairs level den hd).stencil n
  let v := b.readings W a
  let V := v.motion W d
  let C := D * ((M+M)+Even.linearPair k*(M+M))
  have hnn : 0 ≤ Even.linearPair k := zero_le_one.trans (Even.linearPair_one k)
  have hc' : 0 ≤ C := by unfold C; positivity
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  let F (z : (ℕ → Ω) × UnitTorus) := push n c (V.raw z.2 z.1)
  have hF : StronglyMeasurable F :=
    (push n c).continuous.comp_stronglyMeasurable (v.measured_raw W d)
  have hcost : 0 ≤ volumePrice K L r * ‖push n c‖ :=
    mul_nonneg (volumePrice_nn _ _ _) (norm_nonneg (push n c))
  have hs : (d.active.card:ℝ) ≤ Real.exp (8*A/(2*k))^(2*k) := by
    refine d.count.trans_eq ?_
    rw [←Real.exp_nat_mul,Nat.cast_mul,Nat.cast_two,mul_div_cancel₀ _ (by positivity)]
  have he (t : UnitTorus) (p : Tag m L × Tag m L) (hx : p ∈ d.active) :
      Even.Bound ν₀ (2*k) (V.term t p) C := by
    obtain ⟨e,hr,hi,_⟩ := v.single W d t p hx
    let u := -d.weight p.1 p.2/d.denom p.1
    have hu : ‖u‖ ≤ D := by
      rw [Real.norm_eq_abs,show u = -(d.weight p.1 p.2/d.denom p.1) from neg_div _ _,abs_neg]
      exact hc p.1.1.1
    have hw' := b.conditional_even W a d p.1 t hp (hb _ _)
    exact (Even.linear_pair hk e hr hi hw' (d.unit t p hx) u).mono
      (mul_le_mul_of_nonneg_right hu (by positivity))
  have hu : Even.Bound ((ν₀).prod ρ) (2*k) F
      ((volumePrice K L r * ‖push n c‖) * (Real.exp (8*A/(2*k)) * C)) := by
    refine Even.Bound.sections hp (by positivity) hF.aestronglyMeasurable ?_
    intro t
    exact Even.Bound.envelope hp d.active hc' hcost (Real.exp_pos _).le hs (he t)
      (hF.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (packed_norm (level:=level) (den:=den) (hd:=hd) W h v hr ha hw t)
  obtain ⟨q,_⟩ := v.pack W d (ρ:=ρ) hA
  have hw' : (fun z => ∫ t, F (z,t) ∂ρ) =ᵐ[ν₀] (fun z => push n c (V.average ρ z)) := by
    filter_upwards [(q.aggregate.integrable (by norm_num)).prod_right_ae] with z hz
    exact (push n c).integral_comp_comm hz
  have hi := hu.avg hp
  exact ⟨hi.pos,hi.measured.congr hw',(eLpNorm_congr_ae hw'.symm).le.trans hi.upper⟩

end Lattice
end Critical.Tangent.Cylindrical.Local


