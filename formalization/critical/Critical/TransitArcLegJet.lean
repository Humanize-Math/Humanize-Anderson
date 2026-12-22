import Critical.TransitArcLegReader
import Critical.FastCurveCosts

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegJetSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}


open scoped NNReal
variable {H : ℝ → (ℕ → Ω) → Op} {L₁ : ℝ≥0} {r : ℝ}

namespace Tight.Estimates

theorem strong_jet (h : Tight.Estimates H L₁) (hr : r ∈ Ioo (0:ℝ) 1)
    (hm : ∀ u ∈ Icc (0:ℝ) 1, StronglyMeasurable (H u)) :
    StronglyMeasurable (Tight.jet H r) := by
  let G (u : ℝ) (z : ℕ → Ω) := slope (fun s => H s z) r u
  let F (u : ℝ) := if u ∈ Icc (0:ℝ) 1 then (points H r).indicator (G u) else 0
  refine stronglyMeasurable_of_tendsto (f:=F) (𝓝[≠] r) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [F,if_pos hu]
      refine StronglyMeasurable.indicator ?_ (points_meas h.meas h.lip hr)
      simp only [G,slope_def_module]
      exact stronglyMeasurable_const.smul ((hm u hu).sub (hm r (Ioo_subset_Icc_self hr)))
    simp only [F,if_neg hu]
    exact stronglyMeasurable_const
  intro z
  have he : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  by_cases hz : z ∈ points H r
  · refine (hasDerivAt_iff_tendsto_slope.mp (h.deriv_point hr hz)).congr' ?_
    filter_upwards [he] with u hu
    simp only [F,if_pos hu,indicator_of_mem hz,G]
  simp only [jet,indicator_of_not_mem hz]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with u hu
  simp only [F,if_pos hu,indicator_of_not_mem hz]

private theorem strong_sequence_limit {X B : Type} [MeasurableSpace X] [NormedAddCommGroup B]
    [CompleteSpace B] {F : ℕ → X → B} (h : ∀ n, StronglyMeasurable (F n)) :
    StronglyMeasurable (fun x => limUnder atTop (fun n => F n x)) :=
  StronglyMeasurable.limUnder (l:=atTop) (f:=F) h

theorem reader_jet (h : Tight.Estimates H L₁) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : ∀ u ∈ Icc (0:ℝ) 1, KernelReader W (H u))
    (hd : ∀ᵐ z ∂μ₀, HasDerivAt (fun s => H s z) (jet H r z) r) :
    Nonempty (KernelReader W (jet H r)) := by
  let T (u : ℝ) : localNoise univ → Op :=
    if hu : u ∈ Icc (0:ℝ) 1 then (hs u hu).T else 0
  have ht (u) : StronglyMeasurable (T u) := by
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [T,dif_pos hu]
      exact (hs u hu).read
    simp only [T,dif_neg hu]
    exact stronglyMeasurable_const
  have he (u) : ∀ᵐ z ∂μ₀, u ∈ Icc (0:ℝ) 1 → T u (rawRead W univ z) = H u z := by
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [T,dif_pos hu]
      exact (hs u hu).law.mono fun _ hz _ => hz
    exact .of_forall fun _ h' => (hu h').elim
  obtain ⟨θ,hθ⟩ := (𝓝[≠] r).exists_seq_tendsto
  let F (n : ℕ) (u : localNoise univ) := slope (fun s => T s u) r (θ n)
  have hf (n) : StronglyMeasurable (F n) := by
    simp only [F,slope_def_module]
    exact stronglyMeasurable_const.smul ((ht _).sub (ht _))
  obtain ⟨_,_,C,_,hC⟩ := h.mark hr
  refine ⟨KernelReader.fromBound (strong_sequence_limit hf)
    ?_ (h.strong_jet hr (fun u hu => (hs u hu).strong)) (.of_forall hC)⟩
  filter_upwards [hd,he r,ae_all_iff.mpr (fun n => he (θ n))] with z hz hz₀ hz₁
  refine Tendsto.limUnder_eq (((hasDerivAt_iff_tendsto_slope.mp hz).comp hθ).congr' ?_)
  have ha : ∀ᶠ u in 𝓝[≠] r, u ∈ Icc (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  filter_upwards [hθ.eventually ha] with n hn
  simp only [Function.comp_apply,F,slope_def_module,hz₀ (Ioo_subset_Icc_self hr),hz₁ n hn]

end Tight.Estimates
end Critical.LinearFlow.Meter
