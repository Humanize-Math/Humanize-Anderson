import Critical.TangentSweepNoise
import Critical.TangentSweepWarm
import Critical.TangentSlotPulseLocal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sweepLocalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepLocalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)


variable {γ t u₀ c₀ : ℝ} {D : ℕ} {c' χ price : ℝ}

set_option maxHeartbeats 710000

theorem sweep_silent (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : d.ThermalRadii hk i l D (pulseRadius s l ((h₀).contact hl ht).S))
    (hγ : 0 < γ) (hL₀ : 0 < L) (hp : ∀ z x, SweepLeg ((h₀).contact hl ht) u₀ c₀ z x A L γ) :
    ∀ᵐ z ∂ν₀, (h₀).frozenGood l z →
      (h₀).frozenNoise (π₀) l z = (h₀).jointRate (π₀) l z →
      let a := (h₀).contact hl ht
      let V := d.changeResponse X (hi.trans hk) hk l
      let U := (h₀).jointRate (π₀) l z
      let H := scaling w A (r₀) X*d.hitSum hk X i D p.2 z
      ‖sweepChange a u₀ c₀ 0 V p z‖ ≤ ‖d.sweepLine a u₀ c₀ l z p‖*H +
        3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2)))*(‖V z‖+‖U‖*H) := by
  filter_upwards [d.shifted_support (l:=l) (s.grid.onArc hl ht).before hk X hi hl hn p hg, d.slice_bound hk X i D p.2] with z hz he
  intro hs hm a V U H
  let σ := scaling w A (r₀) X
  have hσ : 0 ≤ σ := (Shot.factor_pos _ _ _ _).le
  let e := d.heatSlice hk X i D p.2 z
  obtain ⟨hb₁,f,hf,hf'⟩ := hp z p.1
  obtain ⟨hb₂,g,hg,hg'⟩ := hp z p.2
  have hx : ⟪(f:H₀),(V z+(σ:ℂ) • U e) (g:H₀)⟫_ℂ = 0 := by
    have hu : ⟪(f:H₀),(h₀).jointRate (π₀) l z (d.heatRemainder hk hi X D p.2 z)
        (g:H₀)⟫_ℂ = 0 := by
      rw [←hm]
      exact hz hs f g hf hg
    unfold V σ U e
    rw [d.split_response]
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,hu,mul_zero]
  have hS := a.positive
  have hL : (L/a.S)*Real.exp (-(γ*A^2)) ≤ (L/a.S) :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := silent_total_fee (L:=(L/a.S)) (E:=(L/a.S)*Real.exp (-(γ*A^2)))
    (by positivity) (by positivity) hL hb₁ hb₂ hf' hg' σ (V z) (U e) hσ hx
  rw [sweepChange,Pi.zero_apply,sub_zero]
  refine hb.trans (add_le_add ?_ ?_)
  · change σ*‖d.sweepLine a u₀ c₀ l z p e‖ ≤ _
    exact (mul_le_mul_of_nonneg_left (((d.sweepLine a u₀ c₀ l z p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
        (by unfold H σ;ring)
  have he' : σ*‖U e‖ ≤ ‖U‖*H :=
    (mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hσ).trans_eq
      (by unfold H σ;ring)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖V z‖) he')
    (show 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) by positivity))

theorem sweep_broad (hs : d.DecisionSignals) (h : d.FrozenHigh X 256 (σ₀) c)
    (hi : i ≤ endIndex) (hk : k ≤ endIndex) (hl : l < s.grid.k)
    (ha : 1 ≤ A) (hc : 0 ≤ c) (hw : (σ₀) ≤ Real.exp (13*A)*H)
    (a : Contact (ℕ → Ω) β) (p : PT) (hL : 0 < L)
    (hp : ∀ z x, SweepLeg a u₀ c₀ z x A L γ) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (2*Real.exp ((c+16)*A)*H) ∧
      ∀ᵐ z ∂(ν₀).restrict ((h₀).safe l),
        ‖sweepChange a u₀ c₀ 0 (d.changeResponse X hi hk l) p z‖ ≤ (L/a.S)^2 * Z z := by
  obtain ⟨U,hU,hu⟩ := d.paused_amplitude hi hl ha hc h
  obtain ⟨V,hV,hv⟩ := d.paused_amplitude hk hl ha hc h
  have hn : 0 < (σ₀) := Shot.factor_pos _ _ _ _
  refine ⟨_,((hV.norm.add hU.norm (by decide)).scale (σ₀)).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hn.le,show (c+16)*A = 13*A+(c+3)*A by ring,Real.exp_add]
    exact (mul_le_mul_of_nonneg_right hw (by positivity :
      0 ≤ Real.exp ((c+3)*A)+Real.exp ((c+3)*A))).trans_eq (by ring)
  filter_upwards [d.supplied_scale hi X hl.le,d.supplied_scale hk X hl.le,
    ae_restrict_of_ae hu,ae_restrict_of_ae hv] with z h₁ h₂ hu' hv'
  have hb : ‖d.changeResponse X hi hk l z‖ ≤ (σ₀)*(‖V z‖+‖U z‖) := by
    unfold changeResponse
    rw [←d.updated_direction,h₁,h₂,←hs.state hl.le hi,←hs.state hl.le hk,
      ←smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hn.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((le_add_of_nonneg_left (by positivity)).trans hv')
        ((le_add_of_nonneg_left (by positivity)).trans hu'))) hn.le
  rw [sweepChange,Pi.zero_apply,sub_zero]
  have hS := a.positive
  refine (norm_inner_le_norm _ _).trans ?_
  have hq := (d.changeResponse X hi hk l z).le_opNorm (a.G z (Alarm.Thermal.warmPulse u₀ c₀ p.2))
  refine (mul_le_mul (hp z p.1).1 (hq.trans (mul_le_mul hb (hp z p.2).1
    (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  change L/a.S*((σ₀)*(‖V z‖+‖U z‖)*(L/a.S)) = (L/a.S)^2 * ((σ₀)*(‖V z‖+‖U z‖))
  ring
theorem sweep_local (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (hn : 1 ≤ (⌊A⌋₊:ℝ))
    (p : PT) (hg : d.ThermalRadii hk i l D (pulseRadius s l ((h₀).contact hl.le ht).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, SweepLeg ((h₀).contact hl.le ht) u₀ c₀ z x A L γ)
    (hI : SweepInput ((h₀).contact hl.le ht) u₀ c₀)
    (hY : Bound ν₀ 128 (fun z => scaling w A (r₀) X * d.hitSum hk X i D p.2 z)
      (A^o*H))
    (hV : d.Scalable X H c)
    (hU : ∀ z, ‖(h₀).jointRate (π₀) l z‖ ≤ Real.exp (c'*A))
    (ha : d.PulseCharge price (offsetGain χ/8) hl.le ht)
    (hv : d.FrozenHigh X 256 (scaling w A (r₀) X) price) (hprice : 0 ≤ price)
    (hw : (scaling w A (r₀) X) ≤ Real.exp (13*A)*H)
    (hK : PulseCost q o A χ c c' γ L price) (hχ : 0 < χ) (hH : 0 ≤ H) :
    let a := (h₀).contact hl.le ht
    Capped ((ν₀).restrict ((h₀).safe l)) 128
      (sweepChange a u₀ c₀ 0 (d.changeResponse X (hi.trans hk) hk l) p)
      (strip χ A * H/2 / a.S^3) := by
  intro a
  obtain ⟨E,hm,he,ha⟩ := ha
  have h₁ : s.grid.t l ≤ a.S := (s.grid.onArc hl.le ht).before
  have hu : a.S ≤ 1 := (h₀).observation_time hl.le ht
  let F := Real.exp (offsetGain χ/8*A)
  have hc : 1 ≤ F := Real.one_le_exp_iff.mpr (mul_nonneg
    (div_nonneg (offset_pos hχ).le (by norm_num)) s.pos.le)
  have hy : ∀ᵐ z ∂ν₀, 0 ≤ scaling w A (r₀) X*d.hitSum hk X i D p.2 z := by
    filter_upwards [d.slice_bound hk X i D p.2] with z hz
    exact mul_nonneg (Shot.factor_pos _ _ _ _).le ((norm_nonneg _).trans hz)
  have hS := a.positive
  have hfee : 0 ≤ pulseLinePrice q l F F /a.S^3 := by
    have hβ := q.beta
    have hM := q.setup.nonneg
    have hP := pulse_const_nonneg
    unfold pulseLinePrice
    positivity
  obtain ⟨Z,hZ,hz⟩ := d.sweep_broad hs hv (hi.trans hk) hk hl (by linarith only [s.large])
    hprice hw a p hL hp
  have hx : 0 ≤ 3*(L/a.S)*((L/a.S)*Real.exp (-(γ*A^2))) := by positivity
  refine (pulse_moment hY (hV.change128 (hi.trans hk) hk hl.le) hm he hy ?_
    hZ hz hfee hx (Real.exp_pos (c'*A)).le (sq_nonneg _)).mono
    (hK ((Nat.cast_le.mpr hl.le).trans s.grid.count) hS hu hH)
  filter_upwards [ha,ae_restrict_of_ae hy,ae_restrict_of_ae
    (d.sweep_silent hk X hi hl.le ht hn p hg hγ hL hp)] with z hz hy' hh he'
  obtain ⟨hF,hR,hE,hC⟩ := hz he'
  have hg' := d.sweep_line_bound a p z hI hE hl.le (Nat.floor_le s.pos.le) hn h₁ hu hc
    (zero_le_one.trans hc) hC hR
  exact (hh hF hR).trans (add_le_add (mul_le_mul_of_nonneg_right hg' hy')
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU z) hy')) hx))


end Board
end Gauge
end Critical.Shield.Method.Vary
