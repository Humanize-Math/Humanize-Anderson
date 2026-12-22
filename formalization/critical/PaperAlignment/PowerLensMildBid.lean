import PaperAlignment.PowerLensMildMist
import PaperAlignment.EarlierFocusedSee
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildBidearlierFocusedBidUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν C₀ C₁ : ℝ} {hk₀ : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))

variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
def MildAssessed (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (z z' : ℕ → Ω) (R E Y K : ℝ) :=
  ∃ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower ν) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) a.val).trans hk₀.le
    Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad i ∧
    rad i ≤ Real.exp y/(n₀)^ν ∧
    (∀ D γ T E' : ℝ, 0 ≤ D → 0 ≤ E' → E' ≤ 1 → E ≤ E' →
      Real.exp (-(lensDecay q hτ huτ*(R/Real.exp y/10))) ≤ E' →
      Real.exp (-(γ/2*(T/Real.exp y))) ≤ E' → dist p.1 p.2 ≤ T/240 →
      d.MildNearInputs e hτ 0 p.1 T (D*Real.exp (-(γ*(T/Real.exp y)))) z z' →
      ‖d.shortJumpEdge e hτ hi X z p - d.shortJumpEdge e hτ hi X z' p‖ ≤ focusJumpChange (lensRawC q hτ huτ) D K*Y*E') ∧
    ∀ v, v = z ∨ v = z' →
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant v u
        (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
      ‖d.shortJumpEdge e hτ hi X v p‖ ≤ 3*(lensRawC q hτ huτ)^2*Y ∧
      (∀ r E' : ℝ, Real.exp y ≤ r → r ≤ A^2*Real.exp y → r ≤ dist p.1 p.2 →
        Real.exp (-A) ≤ E' → E' ≤ 1 → Real.exp (-(lensDecay q hτ huτ*(r/Real.exp y/10))) ≤ E' →
        ‖d.shortJumpEdge e hτ hi X v p‖ ≤ 9*(lensRawC q hτ huτ)^2*Y*E') ∧
      ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
        Reading.shortReport (d.point e).positive hτ (d.pointRow e hl X v) p =
        d.shortPointOld e hτ hi X v p - Reading.shortJump (d.point e) hτ v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
          ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hτ (d.pointMotion e j X v) p

theorem mild_assess {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV} {T : (ℕ → Ω) → ℝ}
    (hs : Alarm.Thermal.Slender y) (hR : 0 ≤ R) (hS : R ≤ A^2*Real.exp y)
    (hE : Real.exp (-A) ≤ E)
    (h : d.FocusRealized e hk₀ X ν n p p.2 z z' R E Z G L C₀ C₁)
    (hrow : ∀ v, v = z ∨ v = z' →
      ∀ (i : ℕ) (hi : i ≤ k) (l : ℕ) (_hil : i ≤ l) (hl : l ≤ endIndex) (u : PT),
      Reading.shortReport (d.point e).positive hτ (d.pointRow e hl X v) u =
        d.shortPointOld e hτ (hi.trans hk₀.le) X v u -
          Reading.shortJump (d.point e) hτ v
            (-(scaling w A (r₀) X) • d.changeSum y (hi.trans hk₀.le) X v) u +
        ∑ j ∈ Finset.Ico i l, Reading.shortReport (d.point e).positive hτ (d.pointMotion e j X v) u)
    (ht : ∀ v, v = z ∨ v = z' → ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk₀.le
      d.mildMist hτ huτ y hi X v ≤ ‖T v‖ * Real.exp (-A)) :
    d.MildAssessed hτ huτ e hk₀ X ν n p z z' R E
      (‖focusGrowth q.setup.M G L C₀ n‖*‖Z‖+(‖T z‖+‖T z'‖))
      ‖focusChange q.setup.M G L C₁ n‖ := by
  obtain ⟨j,hl,hu,_,hd,hv⟩ := h
  let i := candidate θ (chosenPower ν) k j
  have hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk₀.le
  let g := focusGrowth q.setup.M G L C₀ n
  let c := focusChange q.setup.M G L C₁ n
  let Y := ‖g‖*‖Z‖+(‖T z‖+‖T z'‖)
  have hc : 0 ≤ c := by unfold c focusChange;rw [pow_mul];positivity
  have hY : 0 ≤ Y := by unfold Y;positivity
  have hg : g*Z ≤ Y := by
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [←norm_mul,Real.norm_eq_abs]
    exact le_abs_self _
  have h₁ (v) (h : v = z ∨ v = z') : ‖T v‖ ≤ Y := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rcases h with rfl | rfl
    · exact le_add_of_nonneg_right (norm_nonneg _)
    exact le_add_of_nonneg_left (norm_nonneg _)
  have h₂ (v) (h : v = z ∨ v = z') (E' : ℝ) (he : Real.exp (-A) ≤ E') :
      d.mildMist hτ huτ y hi X v ≤ Y*E' :=
    (ht v h j).trans (mul_le_mul (h₁ v h) he (Real.exp_pos _).le hY)
  have h₃ (v) (h : v = z ∨ v = z') :=
    jump_scaled (e:=e) ((hv v h).2.1 _ le_rfl) hg
  refine ⟨j,hl,hu,?_,?_⟩
  · intro D γ T' E' hD hE' he hd' hδ hγ hp hn
    rw [Real.norm_of_nonneg (show 0 ≤ focusChange q.setup.M G L C₁ n from hc)]
    exact mild_edge_local hτ huτ hY hR hS hD hc hE' he hδ hγ hp hn
      (fun v h => ⟨h₃ v h,h₂ v h _ (hE.trans hd')⟩)
      (jump_scaled_change (e:=e) (hd _ le_rfl) hg hY hc ((Real.exp_pos _).le.trans hE) hd')
  intro v hw
  have ha := Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.pos.le)
  refine ⟨(hv v hw).1,mild_edge_size hτ huτ hs hY (h₃ v hw) ((h₂ v hw 1 ha).trans_eq (mul_one Y)),
    ?_,fun l hil hl => hrow v hw i (candidate_le _) l hil hl p⟩
  intro r E' hr hr' hd he he' hδ
  exact mild_edge_separated hτ huτ hs hY hr hr' hd ((Real.exp_pos _).le.trans he) he' hδ
    (h₃ v hw) (h₂ v hw _ he)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildTwinsearlierFocusedSeeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT} {ν C₀ C₁ : ℝ} {hk₀ : k < endIndex}
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))

variable {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100)
def MildTwins (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (b : UnitTorus) (U E Z K : ℝ)
    (D D' : Set (ℕ → Ω)) :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U b)).restrict (S ×ˢ S)
  ∃ V : pairμ → ℝ, Bound μ 128 V Z ∧
    ∀ᵐ z ∂μ, z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ D → z.2 ∉ D → z.1 ∉ D' → z.2 ∉ D' →
      d.MildAssessed hτ huτ e hk₀ X ν n p z.1 z.2 (U/focusDivisor n) E (V z) K

theorem mild_collect {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV} {H₁ : ℝ}
    {D D' : Set (ℕ → Ω)}
    (hchanges : d.BriefChangesAt e hτ hk₀ X)
    (hs : Alarm.Thermal.Slender y) (hU : 0 ≤ U) (hS : U ≤ A^2*Real.exp y)
    (hE : Real.exp (-A) ≤ E) (hm : d.MildMistPaid hτ huτ y hk₀ X ν n H₁)
    (h : d.FocusTwins e hk₀ X ν n p p.2 b U E Z G L C₀ C₁ D D') :
    d.MildTwins hτ huτ e hk₀ X ν n p b U E
      (jumpAmount n (focusGrowth q.setup.M G L C₀ n) Z H₁)
      ‖focusChange q.setup.M G L C₁ n‖ D D' := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨T,hT,ht⟩ := hm
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  have hc := (rawInfo W (testing U b)).le
  have h₁ := Twin.first ν₀ hc
  have h₂ := Twin.second ν₀ hc
  have hb := (hT.norm.lift _ h₁).add (hT.norm.lift _ h₂) (by decide)
  rw [←two_mul] at hb
  have hh := (hV.norm.scale (focusGrowth q.setup.M G L C₀ n)).norm.add
    (hb.mono_measure (Measure.restrict_le_self (s:=S ×ˢ S))) (by decide)
  have hS' := d.room.self_of_nhds.safe_meas e.bound
  have hrow := d.short_point_restart e hτ hk₀ hchanges
  refine ⟨_,hh,?_⟩
  filter_upwards [hv,ae_restrict_mem (hS'.prod hS'),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae ht),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae ht),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hrow),
    ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hrow)] with z hv hz ht ht' hr hr' h₃ h₄ h₅ h₆ h₇ h₈
  have hR := div_nonneg hU (focus_divisor_pos n).le
  have hR' := (div_le_self hU (by linarith only [focus_divisor n] : 1 ≤ focusDivisor n)).trans hS
  rw [norm_smul,norm_norm]
  refine mild_assess hτ huτ hs hR hR' hE (hv h₃ h₄ h₅ h₆ h₇ h₈) (T:=T) ?_ ?_
  · intro v h
    rcases h with rfl | rfl
    · exact hr h₃ hz.1
    exact hr' h₄ hz.2
  · intro v h
    rcases h with rfl | rfl
    · exact ht hz.1
    exact ht' hz.2

end Board
end Gauge
end Critical.Shield.Method.Vary
end

