import Critical.AnnulusFreeCrudeLength
import Critical.AnnulusPowerActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMomentChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


/-- The mask estimate holds pointwise off the exceptional set, including
the final observation time. No restriction to the safe set is needed here. -/
theorem trial_sparse {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ γ : ℝ, 0 < γ ∧ ∃ n : ℕ,
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (hrm : ∀ᶠ u in 𝓝 w, s.Room u) {t : ℝ} (_y : s.Shot t),
      t ≤ -A/100 → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ z ∉ E, Spatial.Gate.Sparse (fun i => hrm.self_of_nhds.frozenMask i z) (diameterAt s) k n
          (rangeFactor s) (Real.exp (2*γ*A)^2) := by
  obtain ⟨hc,_⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hfixed := Room.charged_bands W φ q hB (le_max_left 0 (historyExponent m+22))
    zero_lt_one K hK g.localized family hc hT hh hδ hβ hgauge
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hfixed] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨n,γ,c,C,hγ,_,_,hp⟩ := hj
  refine ⟨γ,hγ,n,?_⟩
  filter_upwards [hp,eventually_ge_atTop (1:ℝ)] with A hcore hA
  intro s w hrm t y hy hP hrun k
  have hl := y.arc.1.trans hy
  obtain ⟨E,hE,hμ,hz⟩ := hcore hrm y.bound hP hl (fun g => (hs g y.bound).1)
    (fun i hi t' hu ht' => hrun i hi t' hu (ht'.trans hl))
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  exact ⟨E,hE,hμ.trans ((le_add_of_nonneg_right (Real.exp_pos _).le).trans (terminal_fee hA hc')),
    fun z he => (hz z he).2.1.active.1⟩

theorem trial_chain {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (hrm : ∀ᶠ u in 𝓝 w, s.Room u) {t : ℝ} (_y : s.Shot t),
      t ≤ -A/100 → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ z ∉ E, ∀ q₀ : ℝ, ∀ j < k,
          Spatial.Gate.zone (fun i => hrm.self_of_nhds.frozenMask i z) (diameterAt s) (rangeFactor s) q₀ n j = Set.univ := by
  filter_upwards [trial_sparse g hB family hT hh hδ hβ hgauge] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨γ,hγ,n,hs⟩ := hj
  obtain ⟨L,hL⟩ := exists_nat_gt (1/γ)
  have hl := (div_lt_iff₀ hγ).mp hL
  refine ⟨(n+1)*L,?_⟩
  filter_upwards [hs, Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))))] with A he hA
  intro s w hrm t y hy hP hrun k
  obtain ⟨E,hE,hμ,hz⟩ := he hrm y hy hP hrun
  exact ⟨E,hE,hμ,fun z hnot => short_chains y.bound hγ (grid_window s hA hl) (hz z hnot)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
