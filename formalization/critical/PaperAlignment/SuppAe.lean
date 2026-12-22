import PaperAlignment.SuppPhysical

/-! The local decomposition is stable under modifications on null sets. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppAeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable {κ n H c ρ : ℝ} {D p v o : ℕ}


open Set

theorem polynomial_union_ae (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hp : 2 ≤ p) (hκ : 0 < κ) (D v o : ℕ) :
    ∀ᶠ n in atTop, ∀ {ρ H c : ℝ} {Z : (ℕ → Ω) → ℂ}, 0 ≤ H → AEStronglyMeasurable Z ν₀ →
      LocalPieces W p D v o n ρ c H Z →
      ∀ {ι : Type} (I : Finset ι) (S : ι → Set (ℕ → Ω)), (I.card:ℝ) ≤ n^o →
        (∀ i ∈ I, BallEvent W p n ρ κ c (S i)) →
        Bound ν₀ p ((⋃ i ∈ I, S i).indicator Z) ((n^v)⁻¹*H) := by
  filter_upwards [polynomial_union W hp hκ D v o] with n he
  intro ρ H c Z hH hZ hl ι I S hI he'
  have hu : LocalPieces W p D v o n ρ c H (hZ.mk Z) := by
    obtain ⟨Λ,u,π,Y,R,hY,hy,hw,h₁,h₂,hr,h⟩ := hl
    refine ⟨Λ,u,π,Y,R,hY,hy,hw,h₁,h₂,hr,?_⟩
    filter_upwards [h,hZ.ae_eq_mk] with z h' hz
    rw [←hz];exact h'
  have hh := he hH hZ.stronglyMeasurable_mk.measurable hu I S hI he'
  refine hh.major (hZ.indicator (I.measurableSet_biUnion (fun i hi => (he' i hi).1))) ?_
  filter_upwards [hZ.ae_eq_mk] with z hz
  by_cases hs : z ∈ ⋃ i ∈ I, S i <;> simp [hs,hz]

end Critical.Shield.Method
