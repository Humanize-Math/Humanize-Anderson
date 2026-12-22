import Critical.AnnulusFreeCrudeApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance crudeHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



local notation "Z₀" => ℕ → Ω
variable {i : ℕ} {σ g δ H : ℝ} {E : Set (ℕ → Ω)}

/-- Moving an entire initial segment commutes with the linear response.
No exceptional set depending on the observation point is needed. -/
theorem history_jump (a : Contact (ℕ → Ω) β) (h : s.Room w)
    (k : ℕ) (u : Directions n) (U : ℕ → Directions n)
    (hu : u = ∑ j ∈ Finset.range i, U j) (σ : ℝ) (p : Atom) :
    Reading.jump a z (σ • h.jointRate (coord n) k z u) p =
      ∑ j ∈ Finset.range i, Reading.jump a z (h.jointRate (coord n) k z (σ • U j)) p := by
  rw [← map_smul,hu,Finset.smul_sum]
  simp only [Reading.jump,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]

/-- The factor from the local derivative cancels the denominator of the motion.
The fixed packing constant uses one third of the permitted exponent. -/
theorem history_price (hN : 0 < N) (hg : 0 < g) (hc : packing κ ≤ N^(δ/3))
    {R Z : ℝ} (hZ : 0 ≤ N^(δ/3)/g * R^2 * Z) :
    g*N^(δ/3) * (packing κ * (N^(δ/3)/g * R^2 * Z)) ≤
      N^δ * (R^2 * Z) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hZ) (by positivity)).trans_eq ?_
  have hpow : N^δ = N^(δ/3) * N^(δ/3) * N^(δ/3) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN,show δ/3+δ/3+δ/3=δ by ring]
  rw [hpow]
  field_simp
  ring

theorem history_packing (κ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, packing κ ≤ N^(δ/3) :=
  (tendsto_rpow_atTop (show 0 < δ/3 by positivity)).eventually (eventually_ge_atTop _)

theorem LocalJump.capped_history (hN : 0 < N) (hg : 0 < g)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (hc : packing κ ≤ N^(δ/3))
    (hE : MeasurableSet E)
    (hh : ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E → h.LocalJump n k z a κ r (g*N^(δ/3)))
    (u : Z₀ → Directions n) (U : ℕ → Z₀ → Directions n)
    (hu : ∀ᵐ z ∂ν₀, u z = ∑ j ∈ Finset.range i, U j z)
    (R D : ℕ → ℝ)
    (hb : ∀ j < i, ∀ b : Seed.Cover r, ∀ l,
      Capped ν₀ 128 (fun z => crudeCell b l (σ • U j z))
        (N^(δ/3)/g * (r/R j)^2 * (D j+H)))
    (p : Atom) :
    Capped ((ν₀).restrict (h.safe k ∩ Eᶜ)) 128
      (fun z => Reading.jump a z (σ • h.jointRate (coord n) k z (u z)) p)
      (N^δ * ∑ j ∈ Finset.range i, (r/R j)^2 * (D j+H)) := by
  classical
  let μ := (ν₀).restrict (h.safe k ∩ Eᶜ)
  have hμ : μ ≤ ν₀ := Measure.restrict_le_self
  have hh' : ∀ᵐ z ∂μ, h.LocalJump n k z a κ r (g*N^(δ/3)) := by
    filter_upwards [ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl) hh,
      ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl)
        (ae_restrict_mem hE.compl)] with z hz hz'
    exact hz hz'
  obtain ⟨b⟩ := Seed.cover hr
  let T (j : ℕ) (z : Z₀) := Reading.jump a z (h.jointRate (coord n) k z (σ • U j z)) p
  let C (j : ℕ) := N^δ * ((r/R j)^2 * (D j+H))
  have hs : ∀ j ∈ Finset.range i, Capped μ 128 (T j) (C j) := by
    intro j hj
    have h₁ := hb j (Finset.mem_range.mp hj) b
    exact (LocalJump.capped_cells (by decide : (128:ℕ) ≠ 0) (by positivity) hr hr' hk
      hh' p b (fun z => σ • U j z) (fun l => (h₁ l).mono_measure hμ)).mono
      (history_price hN hg hc (h₁ (b.label 0)).pos)
  unfold Capped at hs
  choose! f hf hmaj using hs
  rw [Finset.mul_sum]
  refine ⟨_,Bound.sum (C:=C) (T:=f) (by decide) (Finset.range i) hf,?_⟩
  filter_upwards [ae_mono hμ hu,(ae_ball_iff (Finset.range i).countable_toSet).mpr hmaj]
    with z hz he
  rw [history_jump a h k _ (fun j => U j z) hz σ p]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum he)

end Room
end Gauge
end Critical.Shield.Method.Vary
