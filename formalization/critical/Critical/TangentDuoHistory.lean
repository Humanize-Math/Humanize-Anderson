import Critical.TangentDuoStrips
import Critical.TangentSlotHistory
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance duoHistorySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoHistoryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

theorem flat_limited (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) :
    let c := historyExponent m+60
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), d.SafeCost → A/2 ≤ -w.1 →
      ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → d.Scalable X H c := by
  intro v
  let c := historyExponent m + 10
  have hc' := historyExponent_nonneg m
  have hc : 10 ≤ c := le_add_of_nonneg_left hc'
  have he := unit_jet W φ m B hp hh
  dsimp only at he
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and ((Gauge.account W φ m B).and
    ((annularGain_large 64).and ((Room.coord_small (W:=W) (B:=B) φ m).and
      (Real.tendsto_exp_atTop.eventually
        (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hs hl hw X H hb
  obtain ⟨hjet,hacc,hgain,hcoord,hr⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have h₀' := hb.nonneg
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*H ≤ Real.exp (v*A)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) h₀'
  have hf : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H :=
    hb.velocity
  have hi : initialBill s (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X)
      (Real.exp (c*A)) ≤ Real.exp (v*A)*H := by
    refine (mul_le_mul (bill_price (hacc s) hc) hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add,show (c+1)*A+13*A=(c+14)*A by ring]
    exact hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc'])
  have ht' := hjet d hl hw X
  refine ⟨hf.trans (hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc,hc'])),fun l hℓ =>
    (ht' l hℓ).mono ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (kineticCost_nn s)) (norm_nonneg _)).trans hi),?_⟩
  exact fun {k} hk l hℓ => d.local_128 X h₀' ht' (Real.exp_pos _).le hs
    (hcoord _ heps _) hr hgain (fun i hi => (hb.readings i hi).trans (le_mul_of_one_le_left h₀'
      (Real.one_le_exp_iff.mpr (by linarith only [s.pos]))))
    (hm (by unfold v; dsimp only [c] at hc ⊢; linarith only [hc])) hi hk l hℓ

def FlatViews (X : TangentV) (H : ℝ) (b : ℕ) : Prop :=
  ∀ j, ∀ hj : j < endIndex, ∀ k ∈ between s N θ j,
    ∀ i, ∀ hi : i ≤ j+1, j ≤ i+b →
      Guard (d.frozenPointLaw (j+1)) ((h₀).frozen_touch k)
        (d.frozenSensor (hi.trans hj) X k)
        (Real.exp (A/32000)*H)

theorem flat_history (h : d.DecisionSignals) (hs : d.SafeCost)
    (hp : RateProbes s K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : s.Account (Real.exp (2*A)))
    (X : TangentV) (hj : j+1 < endIndex)
    (hcover : Real.exp (A/32000)+1 ≤ Real.exp (A/8000))
    (hH : 0 ≤ H) :
    d.Scalable X H (historyExponent m+60) →
    d.FlatViews X H (2*n*r+1) → d.PastView n r X hj H := by
  intro hy hv l hl b _ _ y i hi hgap hi' E k hk
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hk
  obtain ⟨a,hai,haj,ha'⟩ := slot_interval (i:=i) (j:=j+1) (N:=N) (θ:=θ) s hl₁
    (hl₂.trans_le hl.2) (by omega)
  have he : a < endIndex := haj.trans_lt hj
  have hh := hv a he k ha' i (show i ≤ a+1 by omega) (by omega)
  have hw : E ⊆ (h₀).safe k := fun z hz => Shot.later_safe (h₀) hl₂.le hz.1.1
  refine d.gate_from_guard h hi' X (d.between_lt he ha') he hs hp hm ha hH hy hh hw ?_ _ _
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hcover hH


/-- Recover the coarse sixteenth-moment error using the earlier probes
at active sites. The initial interval uses only the clipped noise bounds. -/
theorem flat_strip (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (hnorm : Collar.normalized m) (hh : 103 < m.H) (n r : ℕ) {θ : ℝ} (M : ℝ)
    (hr : 2 ≤ θ*r) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SafeCost → d.Certified → w ∈ Plate β J A →
      Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 → d.Sound n r → d.ArcPrices (2*historyExponent m+60) →
      ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H → d.FlatViews X H (2*n*r+1) →
      ∀ j, ∀ hj : j+1 < Tangent.Radii.count N A θ, d.RoughStrip X hj H := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((slot_discount 0).and ((Gauge.account W φ m B).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (sensorCost q 1)))))
  have hv := flat_limited W φ m B hnorm (by linarith only [hh])
  have hu := flat_128 W φ m B hnorm (by linarith only [hh])
  dsimp only at hv hu
  filter_upwards [eventually_ge_atTop A₀,hv,hu,flat_panels W φ m B n r,
    flat_hot W φ m hB hp n r θ M,flat_slots W φ m B hh n r θ M]
    with N hN hv hu hpanels hearly hlate
  intro A C J w s d hsig hs hc hP h hw hsound hE X H hf hV j hj
  have hl : A/2 ≤ -w.1 := by linarith only [s.pos,hP.1]
  have hsc := hu d hs hl hw hf
  refine hpanels d h hsound hr hj hf hsc ?_
  rcases lt_or_ge j (2*n*r) with he|he
  · exact hearly d hc hs hP h hw hj he hf
  have hprobe : RateProbes s 1 := by
    intro i hi y k
    refine hnorm _ (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ k y
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  obtain ⟨hd,hacc,hK⟩ := h₀' A (hN.trans d.fit.low)
  rw [pow_zero,mul_one] at hd
  exact hlate d hc hs hP hE h hw hj he hf hsc
    (d.flat_history hsig hs hprobe hK (hacc s) X hj hd hf.nonneg (hv d hs hl hw hf) hV)

end Board
end Gauge
end Critical.Shield.Method.Vary

