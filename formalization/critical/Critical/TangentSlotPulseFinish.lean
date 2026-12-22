import Critical.TangentSlotPulseFrontier
import Critical.TangentSlotPulseActive
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseFinishFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseFinishSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseFinishBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
local notation "size₀" => A^3*(rad k)




theorem active_rotated (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (r n b : ℕ) (θ M c : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → d.Certified → d.PulsePrices (frozenExponent q m.H K) (offsetGain χ/8) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b' : ℝ}, |a| ≤ N →
        |b'| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.trial a b' d₀.g x
      let H := d.request d₀ e.size x X j
      d.Scalable X H c → ∀ {f u E}, 5 ≤ f →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
          d.OldWindows j l (j-r) u
            (A^(r+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X) X) →
      d.RotatedSlices hj X r f n b u H χ E := by
  let o := r+2*n*b+2
  let L := historyExponent m+16
  have hp : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  obtain ⟨D,γ,hD,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((pulse_cost q (pausePower o) hχ hγ c L D hp).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and (eventual_price (4*(o+2)+3) 16)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    retention W φ m B hh,paused_high W φ m B zero_lt_one hloc,count_length θ,
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop |M|]
    with N hN hn hr hu hlen hφ hm hd hM A C J w s d hs hP j hj hsafe hcert hE
      h hg hq a b' ha hb x e d₀ X H hv f u E hf hold hne l hl hgap
  refine ⟨hold hne l hl hgap,?_⟩
  intro _ i hi hi' hmin _ k hk hband p
  have he := d.before_pulse h hj hl hi hf hmin
  have hw : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (matched_bounds h hg hq ha hb d.fit.low).2.2
  have hl' : A/2 ≤ -w.1 := by linarith only [hP.1,s.pos]
  have hX := d.trial_request h hg hq ha hb x hj.le
  obtain ⟨hK,hcoord,hA⟩ := h₀' A (hN.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let g := d.room.self_of_nhds
    have hu : g.data.i.ε = Real.exp (-(-w.1)) := record_scale g.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl',Real.add_one_le_exp (-w.1)]
  have hU (z : ℕ → Ω) : ‖d.room.self_of_nhds.jointRate
      (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) i z‖ ≤ Real.exp (L*A) := by
    refine ((d.room.self_of_nhds.jointRate_bound
      (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) hi'.le z).trans
      (hcoord _ heps _ _ hi'.le)).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])
  have hprev : ∀ a, k ≤ a → a < j → d.physicalReadings.D a X ≤ A^o*H := by
    intro a ha' ha''
    exact d.nearby_charge h hg hq x X hj.le (k:=a) (r:=o)
      ((Nat.sub_le_iff_le_add.mpr hband.2.1).trans ha') ha''.le
  have hℓ := (s.grid.logPoint_mono (he.trans_le (d.level_le hj (Nat.le_succ j) h))).trans
    (s.scheduled d.fit d.small hj).arc.1
  exact d.pulse_specific hs hsafe hcert hP (hr d hl' hw) h hj hi' he hk hband
    (by linarith only [hφ,d.fit.low,s.pos]) (hm.trans d.fit.low) (hd.trans d.fit.low)
    (by linarith only [hn,d.fit.low]) (hM.trans d.fit.low)
    ((Nat.cast_le.mpr hj.le).trans (hlen d.fit)) hA p hγ hD
    (hy d.room.self_of_nhds hi'.le (s.grid.arc_right i) (d.narrow hn hj hℓ))
    hv hX hne hprev hU hE (hu d hl' hw X) hp hK hχ E

end Board
end Gauge
end Critical.Shield.Method.Vary

