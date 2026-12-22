import Critical.ScoreNoiseChange

/-!
# Real-line averaging in the original sample law

Build the mask record at the anchor once. The short average changes
only the scalar argument of the test. Its dependence on the record
may include arbitrary measurable activation indicators.
-/
noncomputable section
namespace Critical.ScoreNoise.Protocol
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000

variable {T I : Type*} [MeasurableSpace T] {n : ℕ} {R A L h M : ℝ}
  {P : ProbabilityMeasure T} {v B : ℝ≥0}
  (d : Protocol I n R)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T)) (hv : v ≠ 0)

theorem expectation {C : State I n → ℝ} (hc : Measurable C)
    (hC : ∀ s, C s ∈ Icc 0 M) :
    (∫ z, C (d.displaced W n z) ∂base P v) =
      ∫ x, ∫ t, ((d.line W).run W hv).density x t * C (d.fixed W n (x,t))
        ∂volume ∂(Seed.product P : Measure (ℕ → T)) := by
  let p := (d.line W).run W hv
  letI : IsProbabilityMeasure p.ν := p.probability
  have ha := (d.displaced_measurable W le_rfl).mono ((history T).le _) le_rfl
  have hb := (d.fixed_measurable W n).mono ((history T).le _) le_rfl
  have hi : Integrable (fun z => C (d.fixed W n z)) p.ν := by
    refine (integrable_const M).mono' (hc.comp hb).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hC _).1]
    exact (hC _).2
  obtain ⟨hf,he⟩ := p.transfer hi
  rw [← integral_map ha.aemeasurable hc.aestronglyMeasurable,d.change_law W hv,
    integral_map hb.aemeasurable hc.aestronglyMeasurable]
  exact he.symm.trans (integral_prod _ hf)

theorem anchor_invariant (j : ℕ) (z : Space T) : (d.displaced W j z).2 = z.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [displaced]
    exact ih

include hv in
theorem realave {C : State I n → ℝ} (hc : Measurable C)
    (hC : ∀ s, C s ∈ Icc 0 M) (hm : 0 ≤ M)
    (hb : (v:ℝ)⁻¹ + n*R^2 ≤ (B:ℝ)) (hA : 2*(B:ℝ)+L+1 ≤ A) (ha : 0 ≤ A)
    (hh : 0 < h) (hs : h*A ≤ 1) :
    (∫ z, C (d.displaced W n z) ∂base P v) ≤
      2/h * (∫ z, ∫ u in Ioc 0 h, C ((d.displaced W n z).1,z.2+u) ∂volume ∂base P v) +
        h*M*exp (-L) := by
  let F (x : ℕ → T) (t : ℝ) := C (d.fixed W n (x,t))
  have hf : Measurable (Function.uncurry F) :=
    hc.comp ((d.fixed_measurable W n).mono ((history T).le _) le_rfl)
  let J (s : State I n) := ∫ u in Ioc 0 h, C (s.1,s.2+u)
  have mj : Measurable J := by
    have h' : Measurable (fun z : State I n × ℝ => C (z.1.1,z.1.2+z.2)) :=
      hc.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
    exact h'.stronglyMeasurable.integral_prod_right'.measurable
  have hj (s : State I n) : J s ∈ Icc 0 (h*M) :=
    RealAverage.forward_bound hh (J := fun t => C (s.1,t))
      (hc.comp (measurable_const.prodMk measurable_id)) (fun _ => hC _) s.2
  have hsub (z : Space T) : (∫ u in Ioc 0 h, C ((d.displaced W n z).1,z.2+u)) =
      J (d.displaced W n z) := by
    unfold J
    rw [d.anchor_invariant W n z]
  simp_rw [hsub]
  rw [d.expectation W hv hc hC,d.expectation W hv mj hj]
  exact (d.line W).realave W hv hb hA ha hh hs hm hf (fun _ _ => hC _)

end Critical.ScoreNoise.Protocol
