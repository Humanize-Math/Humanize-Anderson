import Critical.TransitArcSideRaw

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcRawCutSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcRawCutOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}


omit [MeasurableSpace Ω] in
theorem raw_slice (p : Cover ρ) (i : Fin p.n) (P : Ω → Op) (z : Ω) :
    |sideRaw p P i z| ≤ ‖P z‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) ((slice_norm p i _).trans_eq replay_unit)).trans
    (replay_unit_le le_rfl)

def RawOn (p : Cover ρ) (μ : Measure Ω) (S : Set Ω) (P : Ω → Op) (σ A : ℝ) : Prop :=
  ∀ i, (∫ z in S, (sideRaw p P i z)^4 ∂μ) ≤ (ρ^6*σ*A)^4

theorem raw_fourth_cut {S : Set Ω} (hs : MeasurableSet S)
    (hi : Integrable (fun z => (X z)^4) μ)
    (hg : (∫ z in S, (X z)^4 ∂μ) ≤ (D*A)^4)
    (hb : ∀ᵐ z ∂μ, |X z| ≤ D*B^8) (hc : μ.real Sᶜ*B^32 ≤ 1) (ha : 2 ≤ A) :
    (∫ z, (X z)^4 ∂μ) ≤ (D*A^2)^4 := by
  have he : (∫ z in Sᶜ, (X z)^4 ∂μ) ≤ ∫ _ in Sᶜ, (D*B^8)^4 ∂μ := by
    refine integral_mono_ae hi.integrableOn (integrable_const _) ?_
    filter_upwards [ae_restrict_of_ae hb] with z hz
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) hz 4
  rw [setIntegral_const,smul_eq_mul] at he
  have h₀ : A^4+1 ≤ (A^2)^4 := by
    have hh := pow_le_pow_left₀ (by norm_num) ha 4
    nlinarith only [hh,sq_nonneg (A^4-1)]
  rw [← integral_add_compl hs hi]
  refine (add_le_add hg he).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ D^4 by positivity),
    mul_le_mul_of_nonneg_left h₀ (show 0 ≤ D^4 by positivity)]

theorem RawOn.full {S : Set Ω} (h : RawOn p μ S P σ A) (hs : MeasurableSet S)
    (hp : Mark P) (hb : ∀ᵐ z ∂μ, ‖P z‖ ≤ ρ^6*σ*B^8)
    (hc : μ.real Sᶜ*B^32 ≤ 1) (ha : 2 ≤ A) :
    RawMoment p μ P σ (A^2) := by
  intro i
  exact raw_fourth_cut hs (side_raw_integrable p i hp) (h i)
    (hb.mono fun z hz => (raw_slice p i P z).trans hz) hc ha

end Drop
end Critical.LinearFlow.Meter
