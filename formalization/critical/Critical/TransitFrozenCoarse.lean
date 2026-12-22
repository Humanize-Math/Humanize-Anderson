import Critical.AnnulusFrozenState
import Critical.TransitFrozenMotion
import Critical.TransitFrozenMoments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)





def frozenState (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (r : ℕ) :=
  (h₀).frozenJet (passing w A (r₀) X) s.surface r z + d.frozenMotion hk X r z

theorem frozen_evolution (hk : k ≤ endIndex) (X : TangentV) (ha : 1 ≤ A)
    {i l j : ℕ} (hj : j ≤ s.grid.k) (hl : l ≤ j)
    (hi : ∀ a < k, level s N θ a ≤ i) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).frozenSafe j), (h₀).FrozenFollows z
      (passing w A (r₀) X) (d.frozenState hk X z) i l := by
  have he (r : ℕ) (hr : r ∈ Finset.Ico i l) : (d.motion hk X).off (r+1) :=
    (d.motion_off hk X _).mpr fun a h₁ => Nat.lt_succ_of_le ((hi a h₁).trans (Finset.mem_Ico.mp hr).1)
  exact ((d.motion hk X).frozen_later ha hj hl he).mono
    fun z hz => (h₀).frozen_augmented (hl.trans hj) z (passing w A (r₀) X) _ hz

open Room

theorem frozen_coarse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, 13 ≤ c ∧ ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*Y →
        ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {i l}, l ≤ s.grid.k →
        ∀ {μ : Measure (ℕ → Ω)}, μ ≤ ν₀ →
          FrozenCoarse (P:=P) i l μ (d.frozenState hk X)
            (scaling w A (Tangent.Radii.radius N A θ 0) X) (Real.exp (c*A)*Y) := by
  obtain ⟨c,hc,he⟩ := frozen_jet_high (by decide : 0 < 128) W φ m B hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large 64).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := c+historyExponent m+52
  have hc' := historyExponent_nonneg m
  refine ⟨v,by unfold v;linarith only [hc,hc'],?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw X Y hf hs
  obtain ⟨hjet,hgain,hcoord⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*Y ≤ Real.exp (v*A)*Y :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) hy
  intro k hk i l hℓ μ hμ j hj
  let r := Tangent.Radii.radius N A θ 0
  let σ := scaling w A r X
  let u := passing w A r X
  have hσ : 0 < σ := Shot.factor_pos A r w.2.1.2.1 X
  have h₀' : σ*‖u‖ = ‖forward r w.2.1.2.1 X‖ := by
    change σ*‖-σ⁻¹ • forward r w.2.1.2.1 X‖ = _
    rw [_root_.norm_smul (-σ⁻¹) _,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
      ←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
  have hj' := (Finset.mem_Icc.mp hj).2.trans hℓ
  have h₁ := hjet d.room.self_of_nhds d.room hl hw u σ hσ.le j hj'
  rw [h₀'] at h₁
  have h₂ : Even.Capped ν₀ 128 (fun z => σ • d.room.self_of_nhds.frozenJet u s.surface j z)
      (Real.exp (v*A)*Y) := h₁.mono ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans (by
    rw [←mul_assoc,←Real.exp_add,show c*A+13*A=(c+13)*A by ring]
    exact hm (by unfold v;linarith only [hc'])))
  have h₃ : Even.Capped ν₀ 128 (d.frozenScaled hk X j) (Real.exp (v*A)*Y) :=
    (d.frozen_ceiling (by decide : (64:ℕ) ≠ 0) hk X
    (hcoord _ heps _) hgain j hj').mono ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans (by
      rw [←mul_assoc,←Real.exp_add,show (historyExponent m+39)*A + 13*A =
        (historyExponent m+52)*A by ring]
      exact hm (by unfold v;linarith only [hc])))
  obtain ⟨Z,hZ,hz⟩ := h₂.add h₃ (by decide)
  refine ⟨Z,hZ,ae_mono hμ (hz.mono fun z hh => ?_)⟩
  change σ * ‖d.frozenState hk X z j‖ ≤ Z z
  rw [←Real.norm_of_nonneg hσ.le,←_root_.norm_smul σ (d.frozenState hk X z j),frozenState,smul_add]
  exact hh

end Board

end Gauge
end Critical.Shield.Method.Vary
