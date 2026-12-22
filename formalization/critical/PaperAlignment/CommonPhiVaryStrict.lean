import PaperAlignment.CommonPhiVaryVelocity

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVaryStrictFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


namespace PhiPlane
variable (h : PhiPlane s hₐ w) (hj : j < s.grid.k) (z : Space Ω)
  {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)

open RollingNoise.Six
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)
private theorem moving_base_cont {b : ℕ → Input} {z : Space Ω} (hs : h.toPosition.Dry z)
    (g : ∀ i, PhiPlane s (hH i) (b i)) (ht : Tendsto b atTop (𝓝 w))
    (hf : Tendsto (fun i => (g i).toPosition.raw z) atTop (𝓝 (h.toPosition.raw z))) :
    Tendsto (fun i => (g i).phase 0 z) atTop (𝓝 (h.phase 0 z)) := by
  let c := fun i => (g i).toPosition
  have hh : Tendsto (fun i => (b i).2.1.1) atTop (𝓝 w.2.1.1) := ht.snd_nhds.fst_nhds.fst_nhds
  change Tendsto (fun i => (c i).allowed.base.V z) atTop (𝓝 (h.toPosition.allowed.base.V z))
  rw [h.toPosition.dry_value hs]
  refine ((Gauge.multiplication.continuous.tendsto _).comp
    ((((hh.sub_const 1).smul (tendsto_const_nhds (x := (1:Gauge.Field)))).sub hf))).congr' ?_
  filter_upwards [h.toPosition.dry_near hs c ht hf] with i hi
  exact ((c i).dry_value hi).symm
variable (ha : ∀ n, PhiPlane s (hH n) (a n)) (hb : ∀ n, PhiPlane s (hH n) (b n))
  (ch : Chord θ a b w v)
include hm ch in
theorem moving_chord (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂Q₀, h.Safe j z →
      Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
        (h.phase j z) (h.jet j v s.surface z) := by
  let c := fun n => (ha n).toPosition
  let l := fun n => (hb n).toPosition
  filter_upwards [h.toPosition.raw_chord s.surface_coupled c l ch] with z hs
  intro hg
  have he := h.toPosition.initial_chord c l ch hg.1 hs
  exact h.moving_velocity_chord z hm ha hb ch
    ⟨ch.ne,h.moving_base_cont hg.1 ha ch.fst hs.fst,
      h.moving_base_cont hg.1 hb ch.snd hs.snd,he⟩ hj hg.2

include hm ch in
theorem moving_restored_chord (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂(P₀).restrict (h.safeSet j),
      Chord θ (fun n => (ha n).phase j (restore W z)) (fun n => (hb n).phase j (restore W z))
        (h.phase j (restore W z)) (h.rate j v z) := by
  let c := fun n => (ha n).toPosition
  let l := fun n => (hb n).toPosition
  filter_upwards [ae_restrict_mem (h.safeSet_meas hj),
    ae_restrict_of_ae (h.toPosition.restored_chord s.surface_coupled c l ch)] with z hz hs
  have hg := h.safe_good (show restore W z ∈ h.safe j from hz)
  have he := h.toPosition.initial_chord c l ch hg.1 hs
  exact h.moving_velocity_chord (restore W z) hm ha hb ch
    ⟨ch.ne,h.moving_base_cont hg.1 ha ch.fst hs.fst,
      h.moving_base_cont hg.1 hb ch.snd hs.snd,he⟩ hj hg.2

#print axioms moving_chord
#print axioms moving_restored_chord

end PhiPlane
end Critical.Shield.Prescribed
