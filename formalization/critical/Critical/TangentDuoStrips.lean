import Critical.TangentDuoPanels
import Critical.TangentDuoSupply
import Critical.TangentThermalSlotPrices
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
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

theorem flat_hot (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
  (n r : ℕ) (θ M : ℝ) :
  ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    d.Certified → d.SafeCost → w ∈ Plate β J A → Regime C N θ →
    ‖w.2.1.2.1‖ ≤ 1 → ∀ {i : ℕ} (hj : i+1 < Tangent.Radii.count N A θ),
      i < 2*n*r → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → d.LateStrip X hj n r H := by
  let o := initialWidth (2*n*r)
  obtain ⟨p,hp'⟩ := flat_supply W φ m hB hp o θ M
  have hh : ∀ᶠ A in atTop, A^p ≤ Real.exp (A/25600) := by
    have hz := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑p:ℝ) (1/25600) (by norm_num)
    filter_upwards [hz.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with A h
    rw [Real.rpow_natCast,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at h
    exact h.trans_eq (by congr 1;ring)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp (hp'.and (hh.and (early_budget β o)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B)] with N hN hR
  intro A C J w s d hc hs hP h hw i hj hi X H hF
  have hH := hF.nonneg
  obtain ⟨hm,hcost,hk'⟩ := h₀' A (hN.trans d.fit.low)
  intro l hl t hx hu h₁ u
  have hu' := d.early_interval h hj hi (hR.trans d.fit.low) hl.2 hx hu
  have he := hl.2.trans_lt (d.level_open hj)
  obtain ⟨Y,hY,hY'⟩ := hm d hP hj hl.1 he hu' hs (fun j _ => hc j) h hw hF
  have hU : Capped ((ν₀).restrict (d.room.self_of_nhds.safe l)) 16
      (d.supplied X (lagged hj) l) (2*Real.exp (A/25600)*H/s.startTime) := by
    have hS := d.room.self_of_nhds.safe_meas h₁
    refine ⟨_,(((hY.indicator hS).limit (by decide : 16 ≤ 128)).mono_measure
        Measure.restrict_le_self).mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)) hH)
          s.startTime_pos.le),?_⟩
    filter_upwards [hY',ae_restrict_mem hS] with z hz hz'
    rwa [Set.indicator_of_mem hz']
  let V := d.supplied X (lagged hj) l
  let a := d.room.self_of_nhds.contact h₁ hx
  have hp : a.S ≤ 1 := d.room.self_of_nhds.observation_time h₁ hx
  have htime : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hbound : radiusTime t ≤ A^o*s.startTime := by
    rw [s.grid.start] at hu'
    have hR : RealAxis.HeatSymbol.time (-t) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (l+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx.2) 2
    rw [s.grid.logPoint_time,min_eq_left he,RealAxis.HeatSymbol.time,neg_neg] at hR
    exact hR.trans hu'
  refine ⟨fun _ => ?_,fun hn => False.elim (not_le_of_gt hi hn)⟩
  have hMark := release_supply a hp V u hU
  rw [htime] at hMark
  exact (hMark.mono (hk' s.startTime_pos (Alarm.Mass.pos t) hH hbound)).mono_measure
    (Measure.restrict_mono Set.diff_subset le_rfl)

theorem flat_slots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hh : 103 < m.H) (n r : ℕ) (θ M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.Certified → d.SafeCost → w ∈ Plate β J A → d.ArcPrices (2*historyExponent m+60) →
      Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 → ∀ {k : ℕ} (hj : k+1 < Tangent.Radii.count N A θ),
        2*n*r ≤ k → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
          d.Scalable X H (2*historyExponent m+60) →
          d.PastView n r X hj H → d.LateStrip X hj n r H := by
  let c := 2*historyExponent m+60
  let L := historyExponent m+16
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((switch_ready W φ m B).and (hy.and ((silent_costs q (slotPower (2*n*r)) hγ c L).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and (eventual_price (4*(2*n*r+2)+3) 16)))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    retention W φ m B hh,count_length θ,gate_prices W φ m B n r c,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|]
    with N hN hn hr hlen hgate hφ hm hd hM
  intro A C J w s d hc hs hP hE h hw k hj he X H hF hV hf
  have hH := hF.nonneg
  have hl : A/2 ≤ -w.1 := by linarith only [hP.1,s.pos]
  have hX := hF.velocity
  obtain ⟨hstep,hport,hK,hcoord,hA⟩ := h₀' A (hN.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let g := d.room.self_of_nhds
    have hu : g.data.i.ε = Real.exp (-(-w.1)) := record_scale g.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  refine hgate d h hj he hH hV ?_
  intro l hl' t ht ht' h₁ a' p' i hi hi' hi'' E
  refine ⟨hf l hl' t ht ht' p' i hi hi',?_⟩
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
    exact hF.all (2*n*r+1) a (by omega)
  have hfee := d.active_entry hs hc hP (hr d hl hw) h hj hi hi' h₁ ht ht' p'
    (by linarith only [hφ,d.fit.low,s.pos]) (hm.trans d.fit.low) (hd.trans d.fit.low)
    (by linarith only [hn,d.fit.low]) (hM.trans d.fit.low) hk hA hγ.le hY hV hX hH hprev hU he' hK
  exact hfee.mono_measure (Measure.restrict_mono (fun _ hz => hz.1.1) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary
