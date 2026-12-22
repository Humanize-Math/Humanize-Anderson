import PaperAlignment.PowerLensMildWindows
import PaperAlignment.PowerLensMildInitial
import PaperAlignment.EarlierTrialStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPulliEarlierTrialStart7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}
variable {τ T S F₀ : ℝ} {a₀ : PulseInitial q} {g₁ g₂ : ℕ}


variable {σ : ℝ} (hσ : 0 < σ)

theorem mild_from_origin {e : s.Shot y} {l : ℕ} (hl : l ≤ endIndex)
    (hA : 1 ≤ A) (hH : 0 ≤ H₁)
    (hglobal : Bound ν₀ 256 (d.shortRowEntry hσ hl X e.bound e.arc p)
      (Real.exp ((historyExponent m+56)*A)*H₁))
    (hrisk : (ν₀).real (d.jumpAllowed y ∅ ∅)ᶜ ≤ Real.exp (-256*((historyExponent m+60)*A)))
    (h : d.MildMotionFull e hσ 0 l k X H₁ κ η Z K₀)
    (hu : 0 ≤ u)
    (hi : let V := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
          (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V T) ∧
          ∀ U : ℝ, u*Real.exp y ≤ U →
            Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) T) :
    let V := d.shortRowEntry hσ hl X e.bound e.arc p
    let L := d.motionAmount X H₁ κ η Z K₀ u k
    (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V (L + T + Real.exp (-2*A)*H₁)) ∧
    ∀ U : ℝ, u*Real.exp y ≤ U →
      (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
      Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z)
        (2*(L+T) + Real.exp (-2*A)*H₁) := by
  intro V L
  let S₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let S₁ := d.jumpAllowed y ∅ ∅
  have hS : S₁ ⊆ S₀ := Set.inter_subset_left
  have hm : MeasurableSet S₁ := d.jumpAllowed_meas e MeasurableSet.empty MeasurableSet.empty
  have hz := d.shortAnnularEntry_eq hσ e (Nat.zero_le l) hl X p
  let V₀ := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  constructor
  · intro hd
    have hc := (rawInfo W (testing 0 p.1)).le
    refine Twin.jump_point_transfer (hm:=hc) hA hH hm hrisk hglobal ?_
    have hj := ((h p u hu).1 hd).mono_measure (Measure.restrict_mono hS le_rfl)
    have ht := (hi.1 hd).mono_measure (Measure.restrict_le_self (s:=S₁))
    have hb : Capped ((ν₀).restrict S₁) 128 V (L+T) := by
      refine (hj.add ht (by decide)).capped.major ?_
      filter_upwards [ae_restrict_of_ae hz] with z h'
      change ‖V z‖ ≤ ‖d.shortAnnularEntry hσ e 0 l X p z + V₀ z‖
      rw [h',sub_add_cancel]
    exact cap_marginal (Twin.first ν₀ hc) hm (fun _ hz => hz.1) hb
  intro U hU hW
  have hc := (rawInfo W (testing U p.1)).le
  obtain ⟨Y,hY,hy⟩ := (h p u hu).2 U hU (fun hbound j hj => hW hbound j (Finset.mem_Ico.mp hj).2)
  let Z₁ := (ν₀)[V₀ | (rawInfo W (testing U p.1)).space]
  have hZ₁ : Measurable[(rawInfo W (testing U p.1)).space] Z₁ :=
    stronglyMeasurable_condExp.measurable
  have hj := hy.mono_measure (Measure.restrict_mono hS le_rfl)
  have ht := (hi.2 U hU).mono_measure (Measure.restrict_le_self (s:=S₁))
  have hb : Capped ((ν₀).restrict S₁) 128 (fun z => V z - (Y z + Z₁ z)) (L+T) := by
    refine (hj.add ht (by decide)).capped.major ?_
    filter_upwards [ae_restrict_of_ae hz] with z h'
    change ‖V z - (Y z + Z₁ z)‖ ≤ ‖d.shortAnnularEntry hσ e 0 l X p z - Y z + (V₀ z - Z₁ z)‖
    rw [h']
    change ‖V z - (Y z + Z₁ z)‖ ≤ ‖V z - V₀ z - Y z + (V₀ z - Z₁ z)‖
    apply le_of_eq
    congr 1
    abel
  refine Twin.jump_local_transfer (hm:=hc) hA hH hm hrisk hglobal ?_
  refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hm hb).major ?_
  filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hY),
    ae_restrict_of_ae (Twin.same ν₀ hc hZ₁)] with z h₁ h₂
  rw [h₁,h₂,sub_sub_sub_cancel_right]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
