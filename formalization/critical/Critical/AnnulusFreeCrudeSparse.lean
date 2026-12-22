import Critical.AnnulusPowerActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem jump_sparse {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ γ : ℝ, 0 < γ ∧ ∃ n : ℕ,
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {t : ℝ} (_y : s.Shot t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A →
      Through (s.sample x) P (-β*A) (2*R) →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ z ∉ E, Spatial.Gate.Sparse (fun i => h.frozenMask i z) (diameterAt s) k n
          (rangeFactor s) (Real.exp (2*γ*A)^2) := by
  obtain ⟨hc,_⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK g.localized
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hfixed] with R hr
  filter_upwards [ht.eventually hr] with J hj
  obtain ⟨n,γ,c,C,hγ,_,_,hp⟩ := hj
  refine ⟨γ,hγ,n,?_⟩
  filter_upwards [hp,eventually_ge_atTop (1:ℝ)] with A hcore hA
  intro s x h t y hy hP hrun k
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  obtain ⟨E,hE,hμ,hz⟩ := hcore h y.bound (face_before_end hB hy rfl) hx hrun
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  exact ⟨E,hE,hμ.trans ((le_add_of_nonneg_right (Real.exp_pos _).le).trans (terminal_fee hA hc')),
    fun z he => (hz z he).2.1.active.1⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
