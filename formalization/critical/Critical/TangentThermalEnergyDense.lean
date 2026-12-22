import Critical.TangentThermalEnergyClosed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalEnergyDenseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



variable {Y : ℝ} (a : s.Account Y) {z : ℕ → Ω} {b : ℕ → Input}
  (g : ∀ i, s.Room (b i))


open Spatial
open scoped ENNReal

theorem uniform_failure {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {s : ℕ → Set Z} {u : Set Z} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᵐ z ∂μ, z ∈ u → ∀ᶠ n in atTop, z ∈ s n)
    (hc : ∀ n, μ.real (s n) ≤ B) : μ.real u ≤ B := by
  let t (j : ℕ) := {z | ∀ n ≥ j, z ∈ s n}
  have ht : Monotone t := fun _ _ he _ hz n hn => hz n (he.trans hn)
  have he : u ≤ᵐ[μ] ⋃ i, t i :=
    h.mono fun _ hz h₀ => Set.mem_iUnion.mpr (eventually_atTop.mp (hz h₀))
  have hs : μ u ≤ ENNReal.ofReal B := by
    refine (measure_mono_ae he).trans ?_
    rw [ht.measure_iUnion]
    refine iSup_le fun i => (measure_mono (show t i ⊆ s i from fun _ hz => hz i le_rfl)).trans ?_
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal (hc i)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hb)


include a in
theorem heat_closed {C D T : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, A ≤ -u.1 ∧ ∃ E : Set (ℕ → Ω),
      (ν₀).real E ≤ T ∧ ∀ z ∉ E,
      HeatCharge (d.contact hj hy) z s.startTime (-u.1) D C) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ T ∧ ∀ z ∉ E,
      HeatCharge (h.contact hj hy) z s.startTime A D C := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose g hA E he hh using hg
  let F := {z | ¬ HeatCharge (h.contact hj hy) z s.startTime A D C}
  have hx : (ν₀).real F ≤ T := by
    refine uniform_failure ht ?_ he
    filter_upwards [h.sample_move (Y:=Y) g hb] with z hz h'
    filter_upwards [h.heat_charge_open a g hj hy hd h' hA hz] with n hn
    exact Classical.byContradiction fun hed => hn (hh n z hed)
  refine ⟨toMeasurable (ν₀) F,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) F hn)

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem heat_on_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 ≤ C →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
        {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        w ∈ Plate β J A → t ≤ -A/100 → Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(8*ζ₀.val)*A) ∧
          ∀ z ∉ E, HeatCharge (hw.self_of_nhds.contact hj ht) z s.startTime A (Real.exp (η*A)) C := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (physical_heat W φ m hb hf hc hT hh hδ hu),eventually_gt_atTop 0]
    with R hr hr'
  filter_upwards [ht.eventually hr,eventually_gt_atTop 0] with J hJ hJ'
  intro η C hη hC
  obtain ⟨M,hd⟩ := eventually_atTop.mp hg
  filter_upwards [hJ hη hC,Gauge.account W φ m B,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop M]
    with A he ha hl hm s w hw j t hj hx hP hy hf'
  refine hw.self_of_nhds.heat_closed (ha s) (Real.exp_pos _).le (Real.exp_pos _).le hj hx ?_
  refine (dense_modes hw hJ' hl hr' hP hf').mono ?_
  rintro u ⟨d,h₁,h₂,h₃,h₄⟩
  obtain ⟨v⟩ := hd _ (hm.trans h₁)
  have hy' : t < -β*(-u.1) := by
    have hh : -u.1 ≤ A+1 := by
      have h := Nat.lt_floor_add_one (-u.1)
      rw [h₂] at h
      exact h.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hh q.beta.le,hy,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,s.large]
  obtain ⟨E,_,he',hh'⟩ := he d v hj hx h₁ h₂ hy' h₃ h₄
  exact ⟨d,h₁,E,he',hh'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
