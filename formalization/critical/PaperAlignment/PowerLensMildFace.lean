import PaperAlignment.PowerLensMildRows
import PaperAlignment.EarlierNearFace
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildHeattransitHeatPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {b K : ℝ} {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a : Contact Y δ)

set_option Elab.async false
def MildPulseWeight (σ b K : ℝ) : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ {t : ℝ} (ht : 0 < t), σ*s ≤ t → t ≤ σ*s →
    ∀ x : UnitTorus, ‖Decay.weight (screeningDistanceWeight x (Real.sqrt s) b)
      ((s:ℂ) • physicalHeatVector ht x)‖ ≤ K

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include hσ uσ in
theorem mild_pulse_weight (hb : 0 ≤ b) : ∃ K : ℝ, 0 ≤ K ∧ MildPulseWeight σ b K := by
  obtain ⟨C,hC,h⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := σ) hσ hb
  refine ⟨C,hC,?_⟩
  intro s hs hs' t ht h₁ h₂ x
  have hr := Real.sqrt_pos.mpr hs
  have hu := Real.sqrt_le_one.mpr hs'
  have he := Real.sq_sqrt hs.le
  have hp := h hr ht hu (by linarith only [hs',h₂,mul_le_mul_of_nonneg_right uσ hs.le]) (by rw [he]; linarith only [h₁])
    (by rw [he]; linarith only [h₂]) x Set.univ MeasurableSet.univ
  rw [restrictedTorusL2_univ] at hp
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left hp hs.le).trans_eq ?_
  rw [inv_pow,he]
  field_simp
end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance ulMildRadialphysicalColumnsGrownFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


open Shot.Backheat

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
theorem mild_weighted_source (hβ : 0 < β) (hr : 0 < r) (hu : r ≤ 1)
    (hb : 0 ≤ b) (hk : 3*κ ≤ 2*b/3) (hg : a.WeightedGreen r b z)
    (hS : a.S = r^2) (hw : MildPulseWeight σ b C)
    (hτ : σ*a.S ≤ t) (hτ' : t ≤ σ*a.S) (x : UnitTorus) :
    ‖weightedColumn κ r x (column a z ht x)‖ ≤ 2/β*C := by
  have ha := a.positive
  have hs : a.S ≤ 1 := hS.le.trans (pow_le_one₀ hr.le hu)
  have he := hw ha hs ht hτ hτ' x
  rw [show Real.sqrt a.S = r by rw [hS,Real.sqrt_sq hr.le],
    map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,hS] at he
  refine (weightedColumn_green hβ hr hu hb hk hg x (physicalHeatVector ht x)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

open RealAxis.HeatSymbol

include hσ uσ in
theorem mild_radial_columns (Ω : Type) [MeasurableSpace Ω] (q : Plan β) :
    ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 →
      let a := h.contact hl ht
      ∀ {τ : ℝ} (hτ : 0 < τ), σ*a.S ≤ τ → τ ≤ σ*a.S →
        ∀ {κ : ℝ}, κ ≤ b → ∀ z x,
          ‖weightedColumn κ (Real.exp t) x (column a z hτ x)‖ ≤ C := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨b,hb,_,_,h⟩ := Contact.weighted_green (Ω:=ℕ → Ω) q.beta hc zero_lt_one
  obtain ⟨C,hC,hw⟩ := mild_pulse_weight hσ uσ hb.le
  have hp := q.beta
  refine ⟨b/8,2/β*C,by positivity,by positivity,?_⟩
  intro P W φ B A m s w h₀ l hl t ht hu hπ a τ hτ h₁ h₂ κ hk z x
  have hr := Real.exp_pos t
  have hy : a.S = (Real.exp t)^2 := by change time (-t) = _;rw [time,neg_neg]
  have hg := h hr hu hπ h₀.cube a z rfl hy (h₀.prior_prepared hl ht hr hy z)
  exact mild_weighted_source hp hr hu hb.le (by linarith only [hk,hb]) hg hy hw h₁ h₂ x

end Gauge.Room
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance ulMildSinglesphysicalColumnsSinglesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}


set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include uσ in
theorem mild_single_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 → ∀ {κ : ℝ}, 0 < κ → κ ≤ b →
        ∀ {z}, h.MildUnweightedRows hσ (h.contact hk ht) k (Real.exp t) (N^(inputPower θ n)) z →
          h.MildSingleRows hσ (h.contact hk ht) k n κ (Real.exp t) N θ z := by
  obtain ⟨b₁,C₁,hb₁,_,hw⟩ := mild_radial_columns hσ uσ Ω q
  obtain ⟨b₂,C₂,hb₂,_,hw'⟩ := radial_sensors W φ m B hp
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 hw'
  refine ⟨min b₁ b₂/64,by positivity,?_⟩
  intro θ hθ hu n
  filter_upwards [eventually_ge_atTop A₀,input_allowance hθ hu n C₁,input_allowance hθ hu n C₂]
    with N hn hn₁ hn₂ A hNA s w h₀ k hk t ht hl hπ κ hκ hb z hz
  obtain ⟨hs,hx⟩ := hz
  have hb' : 64*κ ≤ min b₁ b₂ := by linarith
  let Z := N^(inputPower θ n)
  have hZ : 0 < Z := hn₁.1
  refine ⟨?_,?_⟩
  · intro j hj hlt x l
    let r := Real.sqrt (s.grid.t (j+1))
    have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
    have hg := hA A (hn.trans hNA) h₀ hj ((show 14*(2*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_right _ _))) z x l
    have hu := hs j hj hlt x l
    have he : r^4 = (r^2)^2 := by ring
    change ScaledSixteenth _ x 0 r (Z*r^4) at hu
    rw [he] at hu
    have hd := ScaledSixteenth.interpolate hr (le_refl (14*(2*κ))) hZ
      (sq_pos_of_pos hr) hu hg hn₂.2.2.2.1
    rw [← he] at hd
    exact hd
  · intro x
    let a := h₀.contact hk ht
    have ht₀ := a.positive
    have ht' := mul_pos hσ ht₀
    have h₁ := hw h₀ hk ht hl hπ ht' le_rfl le_rfl ((show 14*(4*κ) ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    have h₂ := hw h₀ hk ht hl hπ ht' le_rfl le_rfl ((show 16*κ ≤ 64*κ by linarith).trans
      (le_trans hb' (min_le_left _ _))) z x
    refine ⟨?_,(hx x).mono (Real.exp_pos _) hZ.le hn₁.2.1,h₂.trans hn₁.2.2.1⟩
    have h := ScaledSixteenth.interpolate (u:=column a z ht' x) (x:=x) (C:=C₁) (Real.exp_pos t) (le_refl (14*(4*κ))) hZ
      zero_lt_one (by simpa only [one_pow,mul_one] using hx x)
      (by simpa only [mul_one] using h₁) hn₁.2.2.2.2
    simpa only [one_pow,mul_one] using h

end Gauge.Room
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildFaceearlierMotionFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel


variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include uσ in
theorem mild_face (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, ∀ {κ' : ℝ}, 0 < κ' → κ' ≤ κ →
            h.MildSingleRows hσ (h.contact hk ht) k n κ' (Real.exp t) (A^θ) 1 z := by
  intro ζ₀
  obtain ⟨b,hb,hb'⟩ := mild_single_columns hσ uσ W φ m B hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  let κ := min b (1/(2*m.C))
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [mul_comm 2 κ,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [mild_horizon hσ W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc] with R hr
  filter_upwards [hr] with J hJ
  intro θ hθ hθ' n
  refine ⟨κ,hk,hκ,?_⟩
  have hχ := mul_pos hθ (inputPower_pos zero_lt_one n)
  filter_upwards [hJ hχ,(tendsto_rpow_atTop hθ).eventually (hb' zero_lt_one le_rfl n),eventually_ge_atTop (2*Real.pi/β)]
    with A ha hb hA s x h k hk t ht hy hface hx hf
  obtain ⟨E,hE,hp,he⟩ := ha h hk ht hy hface hx hf
  have ht' : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb := (div_le_iff₀ q.beta).mp hA
    linarith only [hb,Real.add_one_le_exp (β*A)]
  have hs₀ : A^(θ*inputPower 1 n) ≤ (A^(θ*inputPower 1 n))^8 :=
    le_self_pow₀ (Real.one_le_rpow (by linarith only [s.large]) hχ.le) (by decide)
  refine ⟨E,hE,hp,?_⟩
  intro z hz κ' h₁ h₂
  apply hb (Real.rpow_le_self_of_one_le (by linarith only [s.large]) hθ') h hk ht ht' hπ h₁
    (h₂.trans (min_le_left _ _))
  rw [←Real.rpow_mul s.pos.le]
  exact (he z hz).mild_rows h hσ uσ ht' hs₀
end Room
end Gauge
end Critical.Shield.Method.Vary
end

