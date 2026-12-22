import Critical.AnnulusBallPieces

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularRadiusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem rawInfo_mono {U V : Set UnitTorus} (h : U ⊆ V) :
    (rawInfo W U).space ≤ (rawInfo W V).space := by
  let g (i : ℕ × RawTest U) : ℕ × RawTest V :=
    (i.1,⟨i.2.val,i.2.property.mono fun _ hy hn => hy (fun hu => hn (h hu))⟩)
  let f (z : ℕ × RawTest V → ℝ) (i : ℕ × RawTest U) := z (g i)
  have hm : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  rintro X ⟨S,hs,rfl⟩
  exact ⟨_,hs.preimage hm,rfl⟩

open Tangent Even

theorem pieces_mono {ρ ρ' a b r : ℝ} {p : ℕ} {X : (ℕ → Ω) → ℝ}
    (h : Pieces W ρ p X a b r) (he : ρ ≤ ρ') : Pieces W ρ' p X a b r := by
  obtain ⟨Λ,u,π,Y,R,hY,hy,hl,h'⟩ := h
  refine ⟨Λ,u,π,Y,R,hY,hy,?_,h'⟩
  intro t
  obtain ⟨x,hx⟩ := hl t
  exact ⟨x,hx.mono (rawInfo_mono (Metric.closedBall_subset_closedBall he)) le_rfl⟩

theorem ball_power {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ A : ℝ in atTop, ∀ t : ℝ, Real.sqrt t / A^20 ≤ κ * Real.sqrt t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop κ⁻¹] with A ha he t
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by positivity) hκ).mpr
    (he.trans (le_self_pow₀ ha (by decide)))) (Real.sqrt_nonneg _)

end Critical.Shield.Alarm.OffBall

