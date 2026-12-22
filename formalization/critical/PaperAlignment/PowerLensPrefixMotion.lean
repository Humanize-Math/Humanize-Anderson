import PaperAlignment.PowerLensPrefixNoise
import PaperAlignment.PowerLensPrefixRow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
open Even.Pieces Alarm.OffBall.Collar
open Board
set_option Elab.async false
set_option maxRecDepth 3700
variable {l : ℕ}

open Channel
open Tangent.Cylindrical.Local
open scoped ScoreNoise
local instance prefixMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance prefixMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem prefix_joint {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ l) (z : (ℕ → Ω) × (ℕ → Ω)) :
    h.jointRate π j (prefixJoin l z) = h.jointRate π j z.1 := by
  have he : h.tape j (prefixJoin l z) = h.tape j z.1 := by
    funext i
    have hi := (Nat.le_of_lt_succ i.isLt).trans hj
    simp only [tape,Channel.record,prefixJoin,if_pos hi]
  unfold jointRate
  split
  · simp only [Inputs.rate,jointInput,he]
  · rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)

theorem RawMotion.prefix_raw (ho : d.off (l+1)) (t : Γ) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.perturb.raw t (prefixJoin l z) = d.perturb.raw t z.1 := by
  have he (p) (hp : p ∈ d.pairs.active) :
      ∀ᵐ z ∂(ν₀).prod ν₀, d.perturb.term t p (prefixJoin l z) = d.perturb.term t p z.1 := by
    refine d.measures.prefix_term W (d.pairs.stencil j) t p ?_ ?_
    · intro u i hi
      exact (d.pairs.after j i (fun q hq => (ho q hq).trans_le hi) t p hp).2 u
    · intro i hi
      exact (d.pairs.after j i (fun q hq => (ho q hq).trans_le hi) t p hp).1
  filter_upwards [(ae_ball_iff d.pairs.active.countable_toSet).mpr he] with z hz
  exact Finset.sum_congr rfl hz

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem integrate_prefix {V : Type} [NormedAddCommGroup V] [SecondCountableTopology V]
    [NormedSpace ℝ V] [CompleteSpace V] {ξ : Measure Γ} [IsFiniteMeasure ξ]
    (F : (ℕ → Ω) × Γ → V) (hf : StronglyMeasurable F)
    (hu : ∀ t, ∀ᵐ z ∂(ν₀).prod ν₀, F (prefixJoin l z,t) = F (z.1,t)) :
    ∀ᵐ z ∂(ν₀).prod ν₀, (∫ t, F (prefixJoin l z,t) ∂ξ) = ∫ t, F (z.1,t) ∂ξ := by
  letI : MeasurableSpace V := borel _
  letI : BorelSpace V := ⟨rfl⟩
  let J (z : (ℕ → Ω) × (ℕ → Ω)) (t : Γ) := F (prefixJoin l z,t) - F (z.1,t) ∈ ({0} : Set V)
  have he : MeasurableSet {z : ((ℕ → Ω) × (ℕ → Ω)) × Γ | J z.1 z.2} := by
    have hh : Measurable (fun z : ((ℕ → Ω) × (ℕ → Ω)) × Γ => (prefixJoin l z.1,z.2)) :=
      ((prefixJoin_law P l).measurable.comp measurable_fst).prodMk measurable_snd
    have hh' : Measurable (fun z : ((ℕ → Ω) × (ℕ → Ω)) × Γ => (z.1.1,z.2)) := by fun_prop
    exact (measurableSet_singleton (0 : V)).preimage ((hf.measurable.comp hh).sub (hf.measurable.comp hh'))
  have hm := (Measure.ae_ae_comm (μ:=(ν₀).prod ν₀) (ν:=ξ) (p:=J) he).mpr
    (.of_forall fun t => (hu t).mono fun _ hz => sub_eq_zero.mpr hz)
  filter_upwards [hm] with z hz
  exact integral_congr_ae (hz.mono fun _ ht => sub_eq_zero.mp ht)

theorem RawMotion.prefix_average (ho : d.off (l+1)) :
    ∀ᵐ z ∂(ν₀).prod ν₀,
      d.perturb.average (d.offset : Measure Γ) (prefixJoin l z) =
      d.perturb.average (d.offset : Measure Γ) z.1 := by
  exact integrate_prefix (ξ:=(d.offset : Measure Γ)) (l:=l)
    (fun z : (ℕ → Ω) × Γ => d.perturb.raw z.2 z.1)
    (d.measures.measured_raw W (d.pairs.stencil j)) (d.prefix_raw ho)

theorem RawMotion.prefix_response (ho : d.off (l+1)) {i : ℕ} (hi : i ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.response i (prefixJoin l z) = d.response i z.1 := by
  filter_upwards [d.prefix_average ho] with z hz
  simp only [response,jointResponse,h.prefix_joint _ hi,hz]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
