import Critical.AnnulusFreeRareRelay
import Critical.TangentSlotNearExponent
import Critical.TangentSlotPulseFinish
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped ENNReal FixedMass NNReal InnerProductSpace
local instance rareRecallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

local instance rareRecallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rareRecallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



theorem prior_idle {X : TangentV} {i : ℕ} (hi : i ≤ endIndex) (hj : j ≤ endIndex) (hx : forward (r₀) w.2.1.2.1 X = 0) :
    d.current hi hj X =ᵐ[ν₀] 0 := by
  have ht : Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ i) z
      (forward (r₀) w.2.1.2.1 X)) 0 := by
    simpa only [hx,map_zero] using (Bound.zero (μ:=ν₀) (p:=256) (H:=Op)).capped
  have h : Capped ν₀ 256 (d.current hi hj X) 0 := by
    simpa only [hx,norm_zero,mul_zero,add_zero] using d.current_256 hi hj X ht
      (d.idle_charge hx hj _ (s.scheduled d.fit d.small hi).bound)
  obtain ⟨Y,hY,he⟩ := h
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  filter_upwards [he,hZ] with z h₁ h₂
  exact norm_le_zero_iff.mp (h₁.trans_eq h₂)

theorem prior_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (M c : ℝ) (hθ : 0 < θ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified →
      Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H : ℝ},
      d.Scalable X H c → ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.PulseSlope i (frozenExponent q m.H K)) →
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.physicalReadings.D i X ≤ H) →
      d.BackBudget X hj H (κ/12000) := by
  let o := pdepth θ 32+1
  let L := historyExponent m+16
  have hp : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  obtain ⟨D,γ,hD,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((Room.coord_small (W:=W) (B:=B) φ m).and (eventual_price (4*(o+2)+3) 16))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    retention W φ m B hh,paused_high W φ m B zero_lt_one hloc,count_length θ,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|,
    earlier_pulse_exponent hθ hκ o D,eventually_ge_atTop (c/γ),eventually_ge_atTop (L/γ)]
    with N hN hn hr hu hlen hφ hm hd hM hfee hc hL A C J w s d hjets hs hP j hj hsafe hcert
      h hw X H hv hX hE hprev i hi₀ hik p
  let k := j
  have hk : k ≤ j := le_rfl
  have hi := hik.trans hj.le
  have hi' := d.level_open hi
  have hl' : A/2 ≤ -w.1 := by linarith only [hP.1,s.pos]
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hX) (Real.exp_pos _)
  have hA₁ : 1 ≤ A := by linarith only [d.fit.low,hn]
  by_cases hne : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have he := d.prior_idle hi hj.le hne
    refine ((Bound.zero (p:=128) (H:=ℂ)).capped.mono
      (show 0 ≤ Real.exp (κ/12000*N^(θ/2))*H by positivity)).major ?_
    filter_upwards [ae_restrict_of_ae he] with z hz
    rw [hz]
    simp [Reading.report,physicalHeatSmoothedKernel]
  obtain ⟨hcoord,hA⟩ := h₀' A (hN.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let g := d.room.self_of_nhds
    have hu : g.data.i.ε = Real.exp (-(-w.1)) := record_scale g.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl',Real.add_one_le_exp (-w.1)]
  have hU (z : ℕ → Ω) : ‖d.room.self_of_nhds.jointRate
      (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (level s N θ i) z‖ ≤ Real.exp (L*A) := by
    refine ((d.room.self_of_nhds.jointRate_bound
      (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) hi'.le z).trans
      (hcoord _ heps _ _ hi'.le)).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
  have hprev : ∀ b, i ≤ b → b ≤ j → d.physicalReadings.D b X ≤ A^o*H :=
    fun b hb' hb'' => (hprev b (hi₀.trans hb') hb'').trans
      (le_mul_of_one_le_left hH (one_le_pow₀ hA₁))
  have hcost (c : ℝ) (hc : c/γ ≤ N) : c*A ≤ γ*A^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ((div_le_iff₀' hγ).mp
      (hc.trans d.fit.low)) s.pos.le) ?_
    exact le_of_eq (by ring)
  obtain ⟨E,hme,he,hz⟩ := hE i hi₀ hik hi p
  have hh' := d.live_estimate (i:=i) (k:=k) (o:=o) hs hjets hsafe hcert hP (hr d hl' hw)
    h hj.le hik hi' (by linarith only [hφ,d.fit.low,s.pos]) (hm.trans d.fit.low)
    (hd.trans d.fit.low) (by linarith only [hn,d.fit.low]) (hM.trans d.fit.low)
    ((Nat.cast_le.mpr (hk.trans hj.le)).trans (hlen d.fit)) hA p hγ hD
    (hy d.room.self_of_nhds hi'.le (s.scheduled d.fit d.small hi).arc
      (d.narrow hn hi le_rfl)) hv hX hne
    (fun b hb' hb'' => hprev b hb' (hb''.le.trans hk)) hU (hu d hl' hw X) hp
    (hcost _ hc) (hcost _ hL) hme he (Real.exp_pos _).le hz
  have h₁ := hprev i le_rfl (hik.trans hk)
  rw [d.reading_charge i hi] at h₁
  exact hh'.mono ((add_le_add h₁ le_rfl).trans (hfee hA₁ d.fit.high hH))


end Board
end Gauge
end Critical.Shield.Method.Vary
