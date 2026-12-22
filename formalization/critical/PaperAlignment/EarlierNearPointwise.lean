import PaperAlignment.EarlierNearPair

/-! Separable costs for the two copies permit local recovery on the safe set alone. -/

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

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance iEarlierNearPointwiseMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearPointwiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}



theorem earlier_motion_sides (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (hc : D ≤ κ*(m₀/2))
    (b : Seed.Cover r) (u : (ℕ → Ω) → Directions n)
    (p : Atom) (hu : ∀ i, Bound μ d (fun w => crudeCell b i (u w)) Y) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound μ d U ((G*Real.exp (-(D/2))) * (packing (κ/2) * Y)) ∧
      ∀ z z', h.LocalJump n k z a κ r G → h.LocalJump n k z' a κ r G →
      (∀ t : Directions n, ‖Reading.jump a z (h.jointRate (coord n) k z t) p -
        Reading.jump a z' (h.jointRate (coord n) k z' t) p‖ ≤ G * ‖t‖ * Real.exp (-D)) →
      (∀ i, dist (b.center i) p.1 ≤ m₀*r/2 → crudeCell b i (u z) = crudeCell b i (u z')) →
      ‖Reading.jump a z (h.jointRate (coord n) k z (u z)) p -
        Reading.jump a z' (h.jointRate (coord n) k z' (u z')) p‖ ≤ U z + U z' := by
  let c (i : Fin b.n) := Real.exp (-(κ/2)*(dist (b.center i) p.1/r))
  have hc' (i) : 0 ≤ c i := (Real.exp_pos _).le
  have hf (i) : Bound μ d (fun w => c i * ‖crudeCell b i (u w)‖) (c i * Y) := by
    simpa only [Real.norm_of_nonneg (hc' i)] using (hu i).norm.scale (c i)
  let F := G*Real.exp (-(D/2))
  have hF : 0 ≤ F := by unfold F; positivity
  have hs := (Bound.sum (C:=fun i => c i * Y) (T:=fun i w => c i * ‖crudeCell b i (u w)‖)
    hd Finset.univ (fun i _ => hf i)).scale F
  rw [Real.norm_of_nonneg hF,← Finset.sum_mul] at hs
  refine ⟨_,hs.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (crudeCell_weight b hr hr' (by positivity : 0 < κ/2) p.1) (hu (b.label p.1)).pos) hF),?_⟩
  intro z z' hz hz' ht he
  rw [motion_split b h k z,motion_split b h k z',← Finset.sum_sub_distrib,
    smul_eq_mul,smul_eq_mul,← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [←mul_add]
  exact motion_gradient_change hG hr hk.le hc hz hz' ht _
    (motion_supported hr b i (u z)) (motion_supported hr b i (u z')) (he i)

end Room
end Gauge
end Critical.Shield.Method.Vary