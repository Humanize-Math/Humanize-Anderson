import Critical.OriginNoiseRefined

/-! The two mixed terms are paid for by the uncut Gaussian on
a single mode. No supremum of the microscopic field is required. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseVectorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

theorem symmetric_clip (z : ℕ → Ω) (f g : H) :
    ⟪h.clippedJet z f,g⟫_ℂ = ⟪f,h.clippedJet z g⟫_ℂ := by
  rw [clippedJet]
  split
  · rw [roughAt,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      inner_neg_left,inner_neg_right]
    exact congrArg Neg.neg (torusMultiplication_symmetric (h.raw z)
      (fun x => by rw [h.raw_apply]; simp) f g).symm
  · simp

theorem single_clip (k : I) (hi : h.data.i.ε * φ.radius < 1 / 2) :
    Tested (ν₁) (fun z => h.clippedJet z (e k)) h.startCost := by
  obtain ⟨f,hf,he⟩ := free_test k φ (Seed.copy W 0) h.data.i hi h.data.g
  refine Tested.mono (A := Real.sqrt (h.data.g^2*(Outer.energyPrice φ/h.data.i.ε^4))) (B := h.startCost) ⟨f,hf,?_⟩ (le_add_of_nonneg_right (abs_nonneg _))
  intro z
  change ‖h.clippedJet z (e k)‖ ≤ f z
  rw [clippedJet]
  split
  next hz =>
    have hh : clampedPotential B h.data.i.strength h.data.i.ε (h.noise z) = h.raw z := by
      rw [(clampedPotential_eq_iff (s.start 0).hb.le _).mpr
        (fun x => ((h.dry_iff z).mp hz x).le)]
      exact ContinuousMap.ext fun x => (h.raw_apply z x).symm
    have hc := h.clip_contraction z (e k)
    dsimp only at hc
    rw [hh] at hc
    rw [roughAt,ContinuousLinearMap.neg_apply,norm_neg]
    exact hc.trans (he z)
  next =>
    rw [ContinuousLinearMap.zero_apply,norm_zero]
    exact hf.nn z

theorem clip_shifts (k : I) (hi : h.data.i.ε * φ.radius < 1 / 2) (r : ℝ) (hr : 0 ≤ r) :
    Shot.ShiftTests (ν₁) h.clippedJet k r h.startCost := by
  have hz (c : ℝ) (hc : 0 ≤ c) : Tested (ν₁) (fun _ => 0) c :=
    ⟨fun _ => 0,⟨hc,fun _ => le_rfl,measurable_const,integrable_const _,by simp [sq_nonneg]⟩,
      fun _ => (norm_zero).le⟩
  refine ⟨h.single_clip k hi,?_,?_⟩
  · simp only [h.clip_commute,ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg hr h.startCost_nn)
  · simp only [double,h.clip_commute,show Outer.Modulation.bracket
      (Outer.Modulation.shift (-k)) 0 = 0 by simp [Outer.Modulation.bracket],
      ContinuousLinearMap.zero_apply]
    exact hz _ (mul_nonneg (sq_nonneg _) h.startCost_nn)

theorem noise_refined (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hr : 0 ≤ R) (ha : h.Activation j R) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    let C := h.liftCost j R a.S
    Majorized (ν₁) (Shot.deltaC (Shot.sandwiched a h.clippedJet) k)
      (16*a.S*(B/h.data.i.ε^2)*C^2+8*a.S*h.startCost*C) := by
  intro a C
  have ht := a.positive
  have hp : 0 ≤ prefactor s a.S := le_trans (by norm_num) (prefactor_le s ht).1
  have hn (l : I) (hl : squareSum (periodicFrequency 1 l) ≤ 128) :
      Shot.ShiftTests (ν₁) (Shot.liftOp a) l (Real.sqrt a.S) C :=
    Shot.lift_tested a (by positivity) (h.bare_tests hj.le hy hr ha hi l hl)
      (h.green_shifts hj hy (-l) (negative_small l hl)) (Real.sqrt_nonneg _)
  have hb := (s.start 0).hb
  have he := Shot.mixed_test a (Real.sqrt_nonneg _) (by positivity)
    h.clippedJet_bound (fun z => h.clip_commute z (-k)) h.symmetric_clip (hn k hk) (hn _ (negative_small _ hk))
    (h.clip_shifts k hi _ (Real.sqrt_nonneg _)) (h.clip_shifts (-k) hi _ (Real.sqrt_nonneg _))
  rwa [Real.sq_sqrt ht.le] at he

end Room
end Gauge
end Critical.Shield.Method.Vary
