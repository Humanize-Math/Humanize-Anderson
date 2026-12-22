import Critical.TangentSlotDrive
import Critical.AnnulusFrozenObstacle
import Critical.AnnulusProduct

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace
local instance rawShiftOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {n : ℕ} {E : Fin n → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
variable {Ω : Type} [MeasurableSpace Ω]

theorem allowed_tape (P : ProbabilityMeasure Ω) {X : ∀ i, Ω → E i}
    (hm : ∀ i, Measurable (X i)) {u : ∀ i, E i}
    (h : ∀ i, Allowed ((P : Measure Ω).map (X i)) (u i)) :
    Allowed ((Seed.product P : Measure (ℕ → Ω)).map (fun z i => X i (z i))) u := by
  have he := ((Seed.projections_independent P).precomp (Fin.val_injective (n:=n))).comp X hm
  have hh := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hm i).comp (measurable_pi_apply _)).aemeasurable)).mp he
  change (Seed.product P : Measure (ℕ → Ω)).map (fun z i => X i (z i)) =
    Measure.pi (fun i => (Seed.product P : Measure (ℕ → Ω)).map (X i ∘ (fun z => z i))) at hh
  have heq : ∀ i, (Seed.product P : Measure (ℕ → Ω)).map (X i ∘ (fun z => z i)) =
      (P : Measure Ω).map (X i) := by
    intro i
    rw [← Measure.map_map (hm i) (measurable_pi_apply _),Seed.projection_law]
  simp_rw [heq] at hh
  rw [hh]
  letI : ∀ i, IsProbabilityMeasure ((P : Measure Ω).map (X i)) :=
    fun i => isProbabilityMeasure_map (hm i).aemeasurable
  exact allowed_pi h

open scoped ContinuousMap
local instance rawShiftTMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rawShiftTBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
theorem channel_allowed {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (c : Channel) (v : RealTorusL2) :
    Allowed ((P : Measure Ω).map (c.sample W)) (c.lift v) :=
  ((sampleNoise W c.φ c.pos).restricted (realSample_two W c.φ c.pos)).allowed v
end Critical.Tangent.Cylindrical
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rawShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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
local instance rawShiftMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rawShiftBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

theorem combined_allowed (j : ℕ) (d : H) (π : ℕ → H →L[ℝ] RealTorusL2) :
    Cylindrical.Allowed ((ν₀).map (h.tape j)) (h.combined π j d) :=
  allowed_tape P (X:=fun i => (h.channels j i).sample W) (u:=h.combined π j d)
    (fun i => (h.channels j i).measured W)
    (fun i => channel_allowed W _ (π i d))

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem exact_chord (j : ℕ) (d : H) (π : ℕ → H →L[ℝ] RealTorusL2)
    {p : (ℕ → Ω) → Prop} (hp : ∀ᵐ z ∂ν₀, p z) :
    ∀ᵐ z ∂ν₀, ∃ (θ : ℕ → ℝ) (u : ℕ → ℕ → Ω), Tendsto θ atTop (𝓝 0) ∧
      (∀ n, p (u n)) ∧ Chord θ (h.tape j ∘ u) (fun _ => h.tape j z) (h.tape j z) (h.combined π j d) ∧
      ∀ n, h.tape j (u n) = h.tape j z + θ n • h.combined π j d := by
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n) : θ n ≠ 0 := by unfold θ; positivity
  have hh : ∀ᵐ z ∂ν₀, ∀ n, ∃ u, h.tape j u = h.tape j z + θ n • h.combined π j d ∧ p u := by
    refine ae_all_iff.mpr fun n => ?_
    have hf := h.measured_tape j
    exact ae_of_ae_map hf.aemeasurable (((h.combined_allowed j d π) (θ n)).ae (lift_visible hf hp))
  filter_upwards [hh] with z hz
  choose u hu hp' using hz
  refine ⟨θ,u,ht,hp',⟨.of_forall hn,?_,tendsto_const_nhds,?_⟩,hu⟩
  · have hh := (tendsto_const_nhds (x:=h.tape j z)).add (ht.smul (tendsto_const_nhds
      (x:=h.combined π j d)))
    rw [zero_smul,add_zero] at hh
    exact hh.congr fun n => (hu n).symm
  exact tendsto_const_nhds.congr fun n => by
    rw [Function.comp_apply,hu,add_sub_cancel_left,inv_smul_smul₀ (hn n)]
end Room
end Gauge
end Critical.Shield.Method.Vary
end
