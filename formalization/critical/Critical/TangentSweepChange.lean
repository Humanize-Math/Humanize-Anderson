import Critical.TangentSweepWarm
import Critical.TangentSweepTime
import Critical.TangentSlotPulseCapped
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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



variable {k n r o : ℕ} {u₀ c₀ : ℝ}
open Shot.Backheat Room Even.Pieces Shot
local notation "PT" => UnitTorus × UnitTorus
open scoped Classical

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_estimate (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (p : PT)
    (U V : (ℕ → Ω) → Op) {D γ L : ℝ} (hd : 0 < D) (hγ : 0 < γ) (hl : 0 ≤ L)
    (ha : a.S ≤ 1) (hx : SweepLeg a u₀ c₀ z p.1 A D γ) (hy : SweepLeg a u₀ c₀ z p.2 A D γ)
    (he : ∀ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) p.2) →
      ‖(V z - U z) (u:H₀)‖ ≤ L/a.S*‖(u:H₀)‖) :
    ‖sweepChange a u₀ c₀ U V p z‖ ≤ (2*D^2*L+D^2*Real.exp (-(γ*A^2))*‖V z-U z‖)/a.S^3 := by
  let f := fun y => a.G z (Alarm.Thermal.warmPulse u₀ c₀ y)
  let ε := Real.exp (-(γ*A^2))
  have hs := a.positive
  have hh : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨hb,u,hu,hu'⟩ := hy
  have hn : ‖(u:H₀)‖ ≤ 2*D/a.S := by
    calc
      _ ≤ ‖f p.2 - (u:H₀)‖ + ‖f p.2‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (f p.2) (f p.2 - (u:H₀)) |>.trans_eq
          (add_comm _ _)
      _ ≤ D/a.S*ε+D/a.S := add_le_add hu' hb
      _ ≤ D/a.S*1+D/a.S := add_le_add_right (mul_le_mul_of_nonneg_left hh (show 0 ≤ D/a.S by positivity)) _
      _ = _ := by ring
  have hh' : ‖(V z - U z) (f p.2)‖ ≤ L/a.S*(2*D/a.S)+‖V z-U z‖*(D/a.S*ε) := by
    rw [←sub_add_cancel (f p.2) (u:H₀),map_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    exact add_le_add ((he _ hu).trans (mul_le_mul_of_nonneg_left hn (by positivity)))
      (((V z-U z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)))
  refine (norm_inner_le_norm (f p.1) ((V z-U z) (f p.2))).trans ?_
  refine (mul_le_mul hx.1 hh' (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2*D^2*L+D^2*ε*‖V z-U z‖*a.S)/a.S^3 := by field_simp; ring
    _ ≤ _ := by
      have hp : 0 ≤ ε := (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_of_le_one_right (show 0 ≤ D^2*ε*‖V z-U z‖ by positivity) ha) _) (by positivity)

theorem sweep_line (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, SweepLeg ((h₀).contact hl ht) u₀ c₀ z x A D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → ∀ (p : PT) (Y : ℕ → ℝ),
    (∀ k ∈ Finset.Ico (indices i) l, 0 ≤ Y k) →
    (∀ k ∈ Finset.Ico (indices i) l, ∀ a,
      dist a p.2 ≤ gateWidth A o*Real.sqrt (s.grid.t (k+1)) → |d.pastRate hi X k z a| ≤ Y k) →
    let a := (h₀).contact hl ht
    let T := d.supplied X hi l z-d.force hi hi X z
    ‖sweepChange a u₀ c₀ (d.force hi hi X) (d.supplied X hi l) p z‖ ≤
      (2*D^2*(q.setup.M*A^o*(∑ k ∈ Finset.Ico (indices i) l, Y k))+
        D^2*Real.exp (-(γ*A^2))*‖T‖)/a.S^3 := by
  filter_upwards [d.past_sum hi X h hl hil] with z hz
  intro hs p Y hY hQ a T
  have ha : 1 ≤ A := by linarith only [s.large]
  have hS : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hn := mul_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg s.pos.le o))
    (Finset.sum_nonneg hY)
  have he := sweep_estimate a z p (d.force hi hi X) (d.supplied X hi l) hd hγ hn
    ((h₀).observation_time hl ht) (hw z p.1) (hw z p.2)
  refine he ?_
  intro u hu'
  rw [hz hs]
  exact d.pulse_sum hi X z hl ha a.positive (hS.trans_le hu) p.2 Y hY hQ u hu'

theorem sweep_capped (hs : d.DecisionSignals) (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, SweepLeg ((h₀).contact hl ht) u₀ c₀ z x A D γ)
    {E : Set (ℕ → Ω)} (he : E ⊆ (h₀).safe l) (hL : 0 ≤ L)
    (hgr : ∀ k ∈ Finset.Ico (indices i) l,
      Guard ((ν₀).restrict E) ((h₀).frozen_touch k) (d.frozenSensor hi X k) L)
    (hscale : d.Scalable X H c) (p : PT) :
    Capped ((ν₀).restrict E) 128
      (sweepChange ((h₀).contact hl ht) u₀ c₀ (d.force hi hi X) (d.supplied X hi l) p)
      (((2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L))+
        D^2*Real.exp (-(γ*A^2))*(4*(Real.exp (c*A)*H)))/((h₀).contact hl ht).S^3) := by
  have ha := s.pos
  have hw' : 0 ≤ gateWidth A o := by unfold gateWidth; positivity
  obtain ⟨Y,hY,hb,hy⟩ := d.pulse_guards hs hi X hl he p.2 hw' hL hgr
  have h₁ := hscale.supplied128 hi hl
  have h₂ := hscale.supplied128 hi (s.scheduled d.fit d.small hi).bound
  rw [d.supplied_level] at h₂
  obtain ⟨U,hU,hU'⟩ := (h₁.sub h₂ (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hb.scale (2*D^2*(q.setup.M*A^o))
  have hC := hU.scale (D^2*Real.exp (-(γ*A^2)))
  have hM := q.setup.nonneg
  rw [Real.norm_of_nonneg (by positivity)] at hB
  rw [Real.norm_of_nonneg (by positivity),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  have hS := ((h₀).contact hl ht).positive
  have hz := (hB.add hC (by decide)).scale (((h₀).contact hl ht).S^3)⁻¹
  rw [Real.norm_of_nonneg (by positivity),←div_eq_inv_mul] at hz
  refine ⟨_,hz,?_⟩
  have hh : ∀ᵐ z ∂(ν₀).restrict E, z ∈ (h₀).safe l :=
    ae_mono (Measure.restrict_mono he le_rfl) (ae_restrict_mem ((h₀).safe_meas hl))
  filter_upwards [hh,hU',ae_restrict_of_ae (d.sweep_line hi X h hl ht hil hu hd hγ hw)]
    with z hz hz' hz''
  refine (hz'' hz p (fun k => Y k z) (fun k hk => hY k hk z)
    (fun k hk => hy k hk z)).trans ?_
  rw [←mul_assoc (2*D^2),smul_eq_mul,←div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by positivity))


end Board
end Gauge
end Critical.Shield.Method.Vary
