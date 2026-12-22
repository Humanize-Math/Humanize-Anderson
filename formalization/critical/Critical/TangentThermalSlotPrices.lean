import Critical.TangentThermalSlotCosts
import Critical.TangentThermalUnit
import Critical.AnnulusConstantUse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSlotPricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ArcPrices (c : ℝ) : Prop :=
  ∀ {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l), t ≤ -A/100 →
    d.ActiveCharge c hl ht

def PastView (n r : ℕ) (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, l ∈ Set.Icc (indices (j+1)) (indices (j+2)) → ∀ b, b ∈ s.grid.arc l →
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      ∀ p : Ends, ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
        let hi' : i ≤ endIndex := hi.trans (by omega)
        let E := ((h₀).safe l \ d.outage n r) ∩ {z | d.absent hi' l b p z}
        d.GateRates X hi' E l p.2 (4*(2*n*r+2)) (Real.exp (A/8000)*H)

def SlotMoments (n r : ℕ) (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  d.LocalTests X hj g H c d' ∧ match j with
    | 0 => True
    | i+1 => 2*n*r ≤ i → d.PastView n r X hj H

def SlotPrices (C : ℝ) (n r : ℕ) : Prop :=
  d.Certified → d.SafeCost → w ∈ Plate β J A → d.ArcPrices (2*historyExponent m+60) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < endIndex,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, d.SlotMoments n r X hj p.g H c F → d.HotMoments n r X hj p.g H c F


theorem slot_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : Collar.normalized m) (hh : 103 < m.H) (n r : ℕ) (θ M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.SlotPrices (J:=J) C n r := by
  let c := 2*historyExponent m+60
  let L := historyExponent m+16
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((switch_ready W φ m B).and (hy.and ((silent_costs q (slotPower (2*n*r)) hγ c L).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and (eventual_price (4*(2*n*r+2)+3) 16)))))
  have hv := unit_128 W φ m B hp (by linarith only [hh])
  dsimp only at hv
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    retention W φ m B hh,hv,count_length θ,gate_prices W φ m B n r c,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|]
    with N hN hn hr hu hlen hgate hφ hm hd hM
  intro A C J w s d hc hs hP hE h hg hq a b ha hb x j hj z p X H u F hf
  refine ⟨hf.1,?_⟩
  cases j with
  | zero => trivial
  | succ k =>
    intro he
    have hH : 0 ≤ H := by
      refine d.request_pos p ?_ x X hj.le
      have hh := zero_lt_one.trans_le h.ready.large
      change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
      positivity
    have hw : ‖w.2.1.2.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact (matched_bounds h hg hq ha hb d.fit.low).2.2
    have hl : A/2 ≤ -w.1 := by linarith only [hP.1,s.pos]
    have hV := hu d hs hl h hg hq ha hb x hj.le
    have hX := d.trial_request h hg hq ha hb x hj.le
    obtain ⟨hstep,hport,hK,hcoord,hA⟩ := h₀' A (hN.trans d.fit.low)
    have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
      let g := d.room.self_of_nhds
      have hu : g.data.i.ε = Real.exp (-(-w.1)) := record_scale g.pos w.2.1
      rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
    refine hgate d h hj he hH hV ?_
    intro l hl' t ht ht' h₁ a' p' i hi hi' hi'' E
    refine ⟨hf.2 he l hl' t ht ht' p' i hi hi',?_⟩
    have hk : (k : ℝ) ≤ A :=
      (Nat.cast_le.mpr (by omega : k ≤ Tangent.Radii.count N A θ)).trans (hlen d.fit)
    have he' := hE h₁ ht (ht'.2.trans (d.radius_upper hj))
    have hY := hport d.room.self_of_nhds h₁ ht (hstep s) (d.narrow hn hj ht'.2)
    have hU (z : ℕ → Ω) : ‖d.room.self_of_nhds.jointRate (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) l z‖ ≤ Real.exp (L*A) := by
      refine ((d.room.self_of_nhds.jointRate_bound (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) h₁ z).trans (hcoord _ heps _ _ h₁)).trans ?_
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
    have hprev : ∀ a, i ≤ a → a < k → d.physicalReadings.D a X ≤ A^(2*n*r+1)*H := by
      intro a ha' ha''
      exact d.nearby_charge h hg hq x X hj.le (k:=a) (r:=2*n*r+1) (by omega) (by omega)
    have hfee := d.active_entry hs hc hP (hr d hl hw) h hj hi hi' h₁ ht ht' p'
      (by linarith only [hφ,d.fit.low,s.pos]) (hm.trans d.fit.low) (hd.trans d.fit.low)
      (by linarith only [hn,d.fit.low]) (hM.trans d.fit.low) hk hA hγ.le hY hV hX hH hprev hU he' hK
    exact hfee.mono_measure (Measure.restrict_mono (fun _ hz => hz.1.1) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
