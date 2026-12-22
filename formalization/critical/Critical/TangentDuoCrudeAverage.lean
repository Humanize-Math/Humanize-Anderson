import Critical.TangentDuoCrudePair
import Critical.AnnulusEvenAverage

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudeAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

open Critical.Shield.Method.Vary.Gauge.Room
variable {K L : ℕ} {A M B g : ℝ} {m : Fin K → ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Ix" => Tag m L
local instance crudeAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
local instance crudeAverageVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option synthInstance.maxHeartbeats 120000

variable {u : Fin K} {D : GridPairs UnitTorus (Tag m L) A} {δ : ℝ}

theorem crude_average (h : CrudeLevel D u R δ) (hm : 0 < (m u:ℝ)) (hR : 0 < R)
    (hr : R+1 ≤ r*m u) (b : Seed.Cover r) (j : Fin b.n)
    (v : Raw.Scan Ω UnitTorus (Tag m L) A) (a : Fin (n+1) → Channel)
    {p : ℕ} (hp : p ≠ 0) (hM : 0 ≤ M) (hL : 0 < L)
    (hb : ∀ s i t, Bound ν₀ (2*p) (v.G (crudePair (m:=m) u s i).1 t) M) :
    let V := (v.readings W a).motion W (D.stencil n)
    Bound ν₀ (2*p) (fun z => crudeCell b j (crudeSlice V u z))
      (crudeFee p R (r*m u) M / |δ|) := by
  let d := D.stencil n
  let V := (v.readings W a).motion W d
  let S := D.active.filter fun p => p.1.1.1.val = u.val
  let F (z : (ℕ → Ω) × UnitTorus) := crudeCell b j (∑ e ∈ S, V.term z.2 e z.1)
  have he : S = crudePairs u := h.active
  have hme : StronglyMeasurable F :=
    (crudeCell b j).continuous.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_sum (f:=fun e (z : (ℕ → Ω) × UnitTorus) => V.term z.2 e z.1)
        S fun e _ => Pieces.measured_term W (v.readings W a) d e)
  have hp' := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have hnn := zero_le_one.trans (pairCost_one p)
  have hz : Bound ((ν₀).prod (volume : Measure UnitTorus)) (2*p) F
      (crudeFee p R (r*m u) M / |δ|) := by
    refine Bound.sections hp' (by unfold crudeFee; positivity) hme.aestronglyMeasurable ?_
    intro t
    let T (s : Step L) (z : ℕ → Ω) := crudeCell b j (∑ i, V.term t (crudePair (m:=m) u s i) z)
    have hc := Bound.uniform_sum (T:=T) hp' Finset.univ (fun s _ =>
      crude_shift W h hm hR hr b j v a hp hM s t (fun i => hb s i t))
    have ht (z : ℕ → Ω) : F (z,t) = ∑ s, T s z := by
      unfold F T
      rw [he,crudePairs_sum,map_sum]
    simp_rw [ht]
    refine hc.mono (le_of_eq ?_)
    rw [Finset.card_univ,step_card,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_nonneg (by unfold mass;positivity : 0 ≤ mass L),mass]
    push_cast
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have hx : 0 < (2*(L:ℝ))^4 := by positivity
    calc
      _ = ((2*(L:ℝ))^4 * ((2*(L:ℝ))^4)⁻¹) * (crudeFee p R (r*m u) M * |δ|⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx.ne',one_mul]
  have hi (e : (Tag m L) × (Tag m L)) (he : e ∈ S) :
      ∀ᵐ z ∂ν₀, Integrable (fun t => V.term t e z) volume :=
    ((Pieces.term_lp W (v.readings W a) d (ν:=volume) e (Finset.mem_filter.mp he).1 1).integrable
      (by norm_num)).prod_right_ae
  have hw : (fun z => ∫ t : UnitTorus, F (z,t)) =ᵐ[ν₀]
      (fun z => crudeCell b j (crudeSlice V u z)) := by
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr hi] with z h'
    exact (crudeCell b j).integral_comp_comm (integrable_finset_sum S (fun e h => h' e h))
  have hav := hz.avg hp'
  exact ⟨hav.pos,hav.measured.congr hw,(eLpNorm_congr_ae hw.symm).le.trans hav.upper⟩


end Lattice
end Critical.Tangent.Cylindrical.Local
