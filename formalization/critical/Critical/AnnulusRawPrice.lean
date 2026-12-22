import Critical.AnnulusRawGrid

/-! Prefix bounds of a raw Gaussian annulus, including the whole unsafe set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularRawCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
local instance annularRawCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularRawCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local


namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)

local notation "γ" => gaussianReal 0 1

theorem fourth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ l ≤ s.grid.k, Integrable (fun z => ‖d.response l z‖^4)
          (Seed.product P : Measure (ℕ → Ω)) ∧ (∫ z, ‖d.response l z‖^4
            ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (2*crudePrice m*A) := by
  filter_upwards [coord_small (W:=W) (B:=B) φ m,eventually_ge_atTop (2:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (∫ x, Tangent.Motion.unitCost x ∂γ))]
    with A ha hA hu
  intro s w j h hc Γ I _ d l hl
  obtain ⟨hi,hd⟩ := d.measures.fourth W (d.pairs.stencil j) (ρ:=(d.offset : Measure Γ)) hA hu
  exact h.fourth_response (b:=d.perturb) (ρ:=(d.offset : Measure Γ)) d.measured hi hd hl (ha h hc _ _ hl)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem second_of_fourth {F : (ℕ → Ω) → ℝ} {a : ℝ} (hi : Integrable (fun z => F z ^ 4) ν₀)
    (hh : (∫ z, F z ^ 4 ∂ν₀) ≤ Real.exp (2*a)) :
    Integrable (fun z => F z ^ 2) ν₀ ∧ (∫ z, F z ^ 2 ∂ν₀) ≤ Real.exp a := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he : (fun z => F z^2) = fun z => Real.sqrt (F z^4) := by
    funext z
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul,Real.sqrt_sq (sq_nonneg _)]
  have hs : Integrable (fun z => F z ^ 2) ν₀ := by
    refine ((integrable_const (1:ℝ)).add hi).mono' (he.symm ▸ hm) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply]
    nlinarith only [sq_nonneg (F z^2 - 1),sq_nonneg (F z)]
  have hu := (convexOn_pow 2).map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_Ici (.of_forall fun z => sq_nonneg (F z)) hs
    (by simpa only [Function.comp_def,← pow_mul] using hi)
  simp only [← pow_mul] at hu
  refine ⟨hs,le_of_sq_le_sq (hu.trans (hh.trans_eq ?_)) (Real.exp_pos _).le⟩
  rw [← Real.exp_nat_mul]
  norm_num

theorem size (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        ∀ l ≤ s.grid.k, Integrable (fun z => ‖d.response l z‖^2)
          (Seed.product P : Measure (ℕ → Ω)) ∧ (∫ z, ‖d.response l z‖^2
            ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (crudePrice m*A) := by
  filter_upwards [fourth W φ m B] with A ha
  intro s w j h hc Γ I _ d l hl
  obtain ⟨hi,hb⟩ := ha h hc d l hl
  rw [mul_assoc] at hb
  exact second_of_fourth (F:=fun z => ‖d.response l z‖) hi hb

theorem window_response (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {j : ℕ}
      (h : s.Room w), (∀ᶠ u in 𝓝 w, s.Room u) → h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I),
        WindowResponse h d.response d.off := by
  filter_upwards [eventually_ge_atTop (1:ℝ),size W φ m B] with A ha hg
  intro s w j h hw he Γ I _ d
  constructor
  · intro l hl
    have hh := hg h he d l hl
    have hp : 0 ≤ crudePrice m := by
      have h₀ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
      linarith only [h₀,historyExponent_nonneg m]
    exact ⟨hh.1,hh.2.trans (le_self_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hp s.pos.le))
      (by decide))⟩
  · intro i hi a X _
    have hl : i ≤ s.grid.k := (Nat.le_succ i).trans hi.le
    have hm := d.moment (by decide : (2:ℕ) ≠ 0) hl
    have hf := s.first_full hi
    have ht := (s.full_trial hi).blockRow_mem h (a:=a) (X:=X) (U:=d.response i)
      hw (by decide : (2:ℕ) ≠ 0) (by rwa [hf])
    rw [hf] at ht
    exact ht.aestronglyMeasurable
  intro i l hl hh v
  exact h.propagates _ _ _ _ hw hl (fun k hk => d.silent ha (hh k hk))

end RawMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

