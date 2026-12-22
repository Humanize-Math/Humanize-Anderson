import Critical.ScoreNoiseWiener
import Critical.Uniqueness

/-! A white noise on any probability space can be represented on a
countable product of real lines. Only finitely many test functions
are used at once when checking the Gaussian law. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology TopologicalSpace
open scoped FixedMass ScoreNoise
local instance countableNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 680000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

private theorem read_dense_noise (f : RealTorusL2) :
    ∃ U : (ℕ → ℝ) → ℝ, Measurable U ∧
    ∀ᵐ ω ∂(P : Measure Ω), U (fun i => W.evaluate (denseSeq RealTorusL2 i) ω) =
      W.evaluate f ω := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq RealTorusL2 f)
  choose a ha using hs
  have hc : Tendsto (fun n => W.linearIsometry (s n)) atTop (𝓝 (W.linearIsometry f)) :=
    (W.linearIsometry.continuous.tendsto f).comp ht
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hc).exists_seq_tendsto_ae
  let V (n : ℕ) (x : ℕ → ℝ) := x (a (p n))
  refine ⟨fun x => limUnder atTop (fun n => V n x),
    (StronglyMeasurable.limUnder (l:=atTop) (f:=V)
      (fun n => (measurable_pi_apply _).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [hp,W.linearIsometry_coeFn f,
    ae_all_iff.mpr (fun n => W.linearIsometry_coeFn (s n))] with ω h he hs'
  rw [← he]
  apply Tendsto.limUnder_eq
  refine h.congr ?_
  intro n
  exact (hs' (p n)).trans (by rw [← ha (p n)])

include W in
theorem countable_white_noise :
    ∃ Q : ProbabilityMeasure (ℕ → ℝ),
      Nonempty (WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure (ℕ → ℝ))) := by
  let F (ω : Ω) (i : ℕ) := W.evaluate (denseSeq RealTorusL2 i) ω
  have hF : Measurable F := measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  choose U hU h using read_dense_noise W
  refine ⟨P.map hF.aemeasurable,⟨⟨U,hU,?_⟩⟩⟩
  intro I _ f
  obtain ⟨d,a,hl,hc⟩ := W.finiteLaw f
  refine ⟨d,a,?_,hc⟩
  have hm : Measurable (fun x i => U (f i) x) :=
    measurable_pi_lambda _ fun i => hU (f i)
  change ((P : Measure Ω).map F).map _ = _
  rw [Measure.map_map hm hF,← hl]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun i => h (f i))] with ω hω
  exact funext hω

end Critical
