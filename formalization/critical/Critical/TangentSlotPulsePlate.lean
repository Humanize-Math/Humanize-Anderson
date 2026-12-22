import Critical.TangentSlotPulseParticle
import Critical.TangentSlotSurveyClip
import Critical.TangentThermalSlotPlate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulsePlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

variable {t γ : ℝ} {D : ℕ}

open Alarm.OffBall

local instance slotPulsePlateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulsePlateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Spatial

variable {η : ℝ}

def PulseCharge (c η : ℝ) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(c+16)*A)) ∧
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l), z ∉ E →
      (h₀).frozenGood l z ∧ (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z ∧
      (h₀).EnergyBound (π₀) l (Real.exp (η*A)) z ∧
      HeatCharge ((h₀).contact hl ht) z s.startTime A (Real.exp (η*A)) pulseConst



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem clip_pulse_pair {c A : ℝ} (hc : 0 ≤ c) (hA : 1 ≤ A) :
    Real.exp (-(8*(plateDepth c).val)*A)+Real.exp (-(5*(plateDepth c).val)*A) ≤
      Real.exp (-256*(2*(c+16)*A)) := by
  let t := (plateDepth c).val
  have ht : 1 ≤ t := (plateDepth c).property
  have h₁ : 1 ≤ t*A := one_le_mul_of_one_le_of_one_le ht hA
  have h₂ : 2 ≤ Real.exp (t*A) := by linarith only [h₁,Real.add_one_le_exp (t*A)]
  have he : Real.exp (-(8*t)*A) ≤ Real.exp (-(5*t)*A) := by
    rw [Real.exp_le_exp]
    linarith only [h₁]
  refine (add_le_add he le_rfl).trans ?_
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hw : 256*(c+12) ≤ t := le_max_right _ _
  have hh : 2*256*(c+16) ≤ 4*t := by linarith only [hw,hc]
  linarith only [mul_le_mul_of_nonneg_right hh (zero_le_one.trans hA)]



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_event (hc : 0 ≤ c) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hp : DecisionJets W φ m B)
    {E F : Set (ℕ → Ω)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (he : (ν₀).real E ≤ Real.exp (-(8*(plateDepth c).val)*A))
    (hf : (ν₀).real F ≤ Real.exp (-(5*(plateDepth c).val)*A))
    (ha : ∀ z ∉ E,
      HeatCharge ((h₀).contact hl ht) z s.startTime A (Real.exp (η*A)) pulseConst)
    (hb : ∀ᵐ z ∂ν₀, z ∉ F → z ∈ (h₀).frozenSafe l →
       (h₀).EnergyBound (π₀) l (Real.exp (η*A)) z) :
    d.PulseCharge c η hl ht := by
  obtain ⟨_,hs,hn⟩ := hp (h₀) hl
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add he hf).trans (clip_pulse_pair hc (by linarith only [s.large]))),?_⟩
  filter_upwards [ae_restrict_mem ((h₀).safe_meas hl),ae_restrict_of_ae hb] with z hz hv hnot
  rw [←hs] at hz
  exact ⟨(h₀).frozenSafe_good hz,hn _ z,hv (fun h => hnot (.inr h)) hz,
    ha z (fun h => hnot (.inl h))⟩



def PulsePrices (c η : ℝ) :=
  ∀ {l} (hl : l ≤ s.grid.k) {t} (ht : t ∈ s.grid.arc l), t ≤ -A/100 →
    d.PulseCharge c η hl ht

theorem pulse_plates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hs : DecisionJets W φ m B) (hK : Gauge.sensorWidth W φ m B K ≤ m.C)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η → ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        d.PulsePrices (frozenExponent q m.H K) η := by
  have he := hc
  have hw := Room.heat_on_plate W φ m hB family he hT hh hδ hβ hg
  have hv' := Room.given_plate W φ q hB m.H zero_lt_one K (m:=m)
    rfl hK hloc family he hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hw,ht.eventually hv'] with R hw hv
  filter_upwards [hw,hv] with J hw hv
  intro η hη
  filter_upwards [hw hη pulse_const_nonneg,hv hη] with A hw hv
  intro N θ M s w d hP hThrough l hℓ t ht ht'
  have hc : ∀ y ≤ -A/100, Through (s.rolling (-w.1) w.2.1) P y (2*R) :=
    fun _ hy i hi t hu h => hThrough i hi t hu (h.trans hy)
  have he := ht.1.trans ht'
  obtain ⟨E,hE,he',hy⟩ := hw d.room hℓ ht hP ht' (hc _ ht')
  obtain ⟨F,hF,hf,_,hp⟩ := hv d.room hℓ hP he (fun g => (hs g hℓ).1) (hc _ he)
  refine d.pulse_event (c:=frozenExponent q m.H K) (by linarith only [slot_exponent m K]) hℓ ht hs hE hF he' hf hy ?_
  exact (hp (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _)).mono
    fun _ hz h₁ h₂ => (hz h₁ h₂).2

end Board
end Gauge
end Critical.Shield.Method.Vary
