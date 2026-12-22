import Critical.AnnulusPowerFirstFace
import Critical.AnnulusPowerColumns
import Critical.AnnulusFreeGradientSingles
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance ulMildRowsphysicalColumnsSingleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

variable {θ : ℝ} {n : ℕ}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def MildUnweightedRows (h : s.Room w) (a : Contact (ℕ → Ω) β) (k : ℕ) (r Z : ℝ)
    (z : ℕ → Ω) : Prop :=
  (∀ j, ∀ hj : j < s.grid.k, j < k → ∀ x l,
    let t := Real.sqrt (s.grid.t (j+1))
    ScaledSixteenth (h.selected hj z ((m.probes t).p l x)) x 0 t (Z*t^4)) ∧
  ∀ x, ScaledSixteenth (column a z (mul_pos hσ a.positive) x) x 0 r Z

def MildSingleRows (h : s.Room w) (a : Contact (ℕ → Ω) β) (k n : ℕ) (κ r N θ : ℝ)
    (z : ℕ → Ω) : Prop :=
  h.FullMoments k z κ (probeMoment N θ n) ∧
  ∀ x, let p := column a z (mul_pos hσ a.positive) x;
    ScaledEighth p x (4*κ) r (Board.gradientSize N θ) ∧
    ScaledSixteenth p x 0 r N ∧ ‖weightedColumn (16*κ) r x p‖ ≤ N
end Gauge.Room
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance ulMildUnweightedordinaryPowerColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

variable {θ : ℝ} {n : ℕ}


open Spatial.Quartic

set_option Elab.async false
def mildPulseCost (σ : ℝ) := 1+σ⁻¹*exists_physicalHeatVector_norm_le_inverse.choose

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include hσ in

theorem mildPulseCost_pos : 0 < mildPulseCost σ :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) exists_physicalHeatVector_norm_le_inverse.choose_spec.1)

include uσ in
theorem mild_power_column {D : ℝ} (hr : 0 < r) (he : a.S = r^2) (hr' : r ≤ 1)
    (hd : D ≤ Z^8) (ha : PowerArc16 a z D (mildPulseCost σ)) :
    ScaledSixteenth (column a z (mul_pos hσ a.positive) x) x 0 r Z := by
  have h₀ := mul_pos hσ a.positive
  let f := physicalHeatVector (L:=1) h₀ x
  have hh : a.S ≤ 1 := by rw [he]; nlinarith
  have hf : ‖(a.S:ℂ) • f‖ ≤ mildPulseCost σ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a.positive]
    have hb := exists_physicalHeatVector_norm_le_inverse.choose_spec.2 h₀
      (mul_le_one₀ (uσ.trans (by norm_num)) a.positive.le hh) x
    refine (mul_le_mul_of_nonneg_left hb a.positive.le).trans ?_
    unfold mildPulseCost
    have := a.positive
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left zero_le_one)
    field_simp
    ring
  have h₁ := ha _ hf
  rw [map_smul,he] at h₁
  exact unscale16 hr hd h₁

include uσ in
theorem Gather16.mild_rows {D : ℝ} {hk : k ≤ s.grid.k} {hy : t ∈ s.grid.arc k}
    (ht : Real.exp t ≤ 1) (hd : D ≤ Z^8)
    (hp : h.Gather16 hk hy z D (mildPulseCost σ)) :
    h.MildUnweightedRows hσ (h.contact hk hy) k (Real.exp t) Z z := by
  refine ⟨?_,fun x => mild_power_column hσ uσ (Real.exp_pos _) (h.true_arc_time hk hy) ht hd hp.2⟩
  intro j hj hj' x l
  exact plain_probe16 (Real.sqrt_pos.mpr (s.grid.pos _)) hd (hp.1 j hj' x l)

end Gauge.Room
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildHorizonpowerSixteenFirstFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Board

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include hσ in
theorem mild_horizon (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.Gather16 hk ht z (A^η) (mildPulseCost σ) := by
  intro ζ₀
  obtain ⟨l,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  have hw := watch16 W φ q hB zero_lt_one K (le_max_left 0 (historyExponent m+22))
    hK hloc family hpow hc hT hh hδ hβ
  filter_upwards [hw,hin] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro η hη
  filter_upwards [hj hη,hj',base_arc16 (hsc J) hη (mildPulseCost_pos hσ)]
    with A he ha hb s x h k hk t ht hy hlog hx hf
  have hc : Through (s.rolling A x) P (s.grid.logPoint k) R := by
    apply (s.through s x le_rfl rfl hlog).mpr
    exact fun i hi t ht₀ ht₁ => hf i hi t ht₀ (ht₁.trans hlog.le)
  have he₀ := he h
  simp only [neg_neg] at he₀
  obtain ⟨E,hE,hp',he'⟩ := he₀ s hk le_rfl trivial hlog hx (hs h hk).1 hc
  have hv := s.valid hx
  obtain ⟨F,hF,hq',hf'⟩ := hb h hk ht hy hv (ha _ (s.at_length x) hv) hf
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ?_,?_⟩
  · have hb : 1+1 ≤ Real.exp (ζ₀.val*A) := by
      linarith only [s.large,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    have hx : Real.exp (-8*(ζ₀.val*A)) ≤ Real.exp (-(6*ζ₀.val)*A) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (Spatial.Deep.depth_pos ζ₀).le s.pos.le]
    refine (add_le_add hp' (hq'.trans hx)).trans ?_
    rw [← two_mul,show (2:ℝ)=1+1 by norm_num]
    change (1+1)*Real.exp (-(6*ζ₀.val)*A) ≤ Real.exp (-(5*ζ₀.val)*A)
    exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro z hz
  exact ⟨he' z (fun he => hz (.inl he)),hf' z (fun hf => hz (.inr hf))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

