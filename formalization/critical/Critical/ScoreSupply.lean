import Critical.MeterMatch

/-! Continuity along any one countable sequence in a fixed room,
on the product probability space with a freshly sampled constant mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

namespace Room

private abbrev Inputs := ℝ × ℝ × ℝ × FieldSample

private def field (p : Inputs) : C(UnitTorus,ℂ) :=
  ⟨fun x => ((max (-p.1) (min p.1 (p.2.1 * (p.2.2.2 x).re)) : ℝ) : ℂ) -
      ((p.2.2.1-1:ℝ):ℂ),
    (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
     (continuous_const.mul (Complex.continuous_re.comp p.2.2.2.continuous))))).sub continuous_const⟩

private theorem field_cont : Continuous field := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : Inputs × UnitTorus => p.1.2.2.2 p.2) :=
    continuous_eval.comp (continuous_fst.snd.snd.snd.prodMk continuous_snd)
  exact (Complex.continuous_ofReal.comp (continuous_fst.fst.neg.max (continuous_fst.fst.min
    (continuous_fst.snd.fst.mul (Complex.continuous_re.comp h))))).sub
      (Complex.continuous_ofReal.comp (continuous_fst.snd.snd.fst.sub continuous_const))

private def inputs (h : s.Room w) (z : Space Ω) : Inputs :=
  (B/h.data.i.ε^2,h.data.g,h.data.c,Resampling.field φ (Seed.copy W 0) h.data.i z)

private theorem eq_seed (h : s.Room w) (z : Space Ω) :
    h.source.V z = -torusMultiplication (field (inputs h z)) := by
  change -initialEffectivePotential B h.data.i.strength h.data.i.ε (h.data.c-1)
    (Resampling.field φ (Seed.copy W 0) h.data.i z) = _
  unfold initialEffectivePotential
  congr 2
  ext x : 1
  simp only [clampedPotential,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
    ContinuousMap.const_apply,field,inputs,neg_div]
  rfl

variable (h : s.Room w) {b : ℕ → Input} (g : ∀ i, s.Room (b i))

theorem source_limit (hb : Tendsto b atTop (𝓝 w)) :
    ∀ᵐ z ∂supply P, Tendsto (fun n => (g n).source.V z) atTop (𝓝 (h.source.V z)) := by
  have he : Tendsto (fun n => dist (b n) w) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hb
  have hε : Tendsto (fun n => (g n).data.i.ε) atTop (𝓝 h.data.i.ε) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (g n).scale_dist h) he)
  let D : Set ℝ := Insert.insert h.data.i.ε (Set.range fun n => (g n).data.i.ε)
  have hc : D.Countable := (countable_range _).insert _
  have hx : ∀ᵐ z ∂supply P, ContinuousOn
      (fun t => φ.sample (Seed.copy W 0) t z.1) D := by
    refine Measure.quasiMeasurePreserving_fst.ae
      (RollingNoise.sample_cont φ (Real.exp_pos (-(A+2))) (Seed.copy W 0)
        (h.indexScale.property.1.trans h.indexScale.property.2) hc (ε := id) continuousOn_id ?_)
    rintro t (rfl|⟨n,rfl⟩)
    · exact h.indexScale.property
    exact (g n).indexScale.property
  have h₀ : Tendsto (fun n => B/(g n).data.i.ε^2) atTop (𝓝 (B/h.data.i.ε^2)) :=
    tendsto_const_nhds.div (hε.pow 2) (sq_pos_of_pos h.data.i.positive).ne'
  have h₁ : Tendsto (fun n => (g n).data.g) atTop (𝓝 h.data.g) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (g n).coupling_dist h) he)
  have h₂ : Tendsto (fun n => (g n).data.c) atTop (𝓝 h.data.c) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (g n).mass_dist h) he)
  filter_upwards [hx] with z hz
  have ht := (hz _ (mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hε,.of_forall fun n => Or.inr ⟨n,rfl⟩⟩)
  have hn : Tendsto (fun n => inputs (g n) z) atTop (𝓝 (inputs h z)) :=
    h₀.prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds
      ((ht.sub_const _).add_const _)))
  simp only [eq_seed]
  exact ((torusMultiplicationCLM.continuous.tendsto _).comp
    ((field_cont.tendsto _).comp hn)).neg

end Room
end Gauge
end Critical.Shield.Method.Vary
