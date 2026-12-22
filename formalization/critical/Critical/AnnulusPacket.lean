import Critical.AnnulusChannelLocal
import Critical.AnnulusSlot

/-! Local energy packets for motions of the full recorded noise. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularPacketFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Channel

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Fin n → Channel) (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)

def localField := (localized W a k).choose

theorem local_square : MemLp (localField W a k) 2 ν₀ := (localized W a k).choose_spec.1

theorem local_test : (joint W n).Test (localField W a k)
    (((inject a).comp k.toContinuousLinearMap).comp k.toContinuousLinearMap.adjoint) :=
  (localized W a k).choose_spec.2

def localizedSlot {v : Directions n} (hv : ‖v‖ = 1) (hk : ∀ u, ⟪k u,v⟫_ℝ = 0) :
    Projection (joint W n) (record W a) (inject a) v k
      (localField W a k) ((inject a).comp k.toContinuousLinearMap) where
  test := test W a
  localTest := local_test W a k
  norm := hv
  orthogonal := hk
  F := ContinuousLinearMap.id ℝ _
  directions _ := rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]

def primitive (g : Bundle a → ℝ) : (ℕ → Ω) → Directions n :=
  (local_test W a k).ou W (local_square W a k) g

structure Packet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Fin n → Channel) (k : RealTorusL2 →ₗᵢ[ℝ] Directions n)
    (Y : (ℕ → Ω) → ℝ) (U : (ℕ → Ω) → Directions n) where
  g : Bundle a → ℝ
  observed : Y =ᵐ[(Seed.product P : Measure (ℕ → Ω))] fun z => g (localField W a k z)
  measured : Measurable g
  local_measured : Measurable Y
  second : Integrable (fun z => Y z^2) (Seed.product P : Measure (ℕ → Ω))
  center : (∫ z, Y z ∂(Seed.product P : Measure (ℕ → Ω))) = 0
  identity : U =ᵐ[(Seed.product P : Measure (ℕ → Ω))] primitive W a k g

variable {W a k} {Y N : (ℕ → Ω) → ℝ} {U : (ℕ → Ω) → Directions n}

theorem Packet.region (e : Packet W a k Y U) {v : Directions n}
    (hv : ‖v‖ = 1) (hk : ∀ u, ⟪k u,v⟫_ℝ = 0)
    (hm : Measurable N) (hn : N =ᵐ[ν₀] (joint W n).read v) :
    ∃ b : Tangent.Region ν₀ Y N U, b.Regular ∧ (∀ w, ‖b.includeLocal w‖ = ‖w‖) ∧ Nonempty (Spin b (record W a) (inject a) v) := by
  let p := localizedSlot W a k hv hk
  have ht := (local_test W a k).measured
  have hs : Integrable (fun x => e.g x^2) ((ν₀).map (localField W a k)) := by
    refine (integrable_map_measure (e.measured.pow_const 2).aestronglyMeasurable
      ht.aemeasurable).mpr (e.second.congr ?_)
    exact e.observed.mono fun _ hz => congrArg (· ^2) hz
  have hc : (∫ x, e.g x ∂(ν₀).map (localField W a k)) = 0 := by
    rw [integral_map ht.aemeasurable e.measured.aestronglyMeasurable]
    exact (integral_congr_ae e.observed.symm).trans e.center
  exact p.slot_norm W (local_square W a k) e.measured hs hc e.local_measured hm e.observed hn e.identity

end Channel
end Critical.Tangent.Cylindrical

